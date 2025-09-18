// src/lib.rs
use num_bigint::{BigInt, BigUint, RandBigInt};
use num_traits::{Zero, One};
use std::ops::{Add, Sub, Mul};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fp {
    pub value: BigUint,
    pub prime: BigUint,
}

impl Fp {
    pub fn new(value: BigUint, prime: BigUint) -> Self {
        Fp { value: value % &prime, prime }
    }
    
    pub fn inverse(&self) -> Self {
        let inverse_value = modular_inverse(&self.value, &self.prime);
        Self::new(inverse_value, self.prime.clone())
    }
}

impl Add for Fp {
    type Output = Self;

    fn add(self, rhs: Self) -> Self::Output {
        assert_eq!(self.prime, rhs.prime, "Não é possível somar elementos de campos finitos diferentes");
        let value = (self.value + rhs.value) % &self.prime;
        Self::new(value, self.prime.clone())
    }
}

impl Sub for Fp {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self::Output {
        assert_eq!(self.prime, rhs.prime, "Não é possível subtrair elementos de campos finitos diferentes");
        let value = if self.value >= rhs.value {
            self.value - rhs.value
        } else {
            self.prime.clone() - (rhs.value - self.value)
        };
        Self::new(value, self.prime.clone())
    }
}

impl Mul for Fp {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        assert_eq!(self.prime, rhs.prime);
        Self::new(self.value * rhs.value, self.prime)
    }
}

fn modular_inverse(a: &BigUint, p: &BigUint) -> BigUint{
    let p_bigint = BigInt::from(p.clone());

    let (mut old_r, mut r) = (BigInt::from(p.clone()), BigInt::from(a.clone()));

    let (mut old_s,mut s) = (BigInt::zero(), BigInt::one());

    while !r.is_zero(){

        let quotient = &old_r / &r;

        let temp_r = r.clone();

        r = &old_r - &quotient * &r;

        old_r = temp_r;

        let temp_s = s.clone();

        s = &old_s - &quotient * &s;

        old_s = temp_s;
    }

    if old_s < BigInt::zero(){
        old_s += &p_bigint;
    }

old_s.try_into().unwrap()

}


#[derive(Debug)]
pub struct PrivateKey {
    scalar: BigUint,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicKey {
    point: Point,
}

pub struct EllipticCurve {
    pub a: Fp,
    pub b: Fp,
    generator: Point,
    order: BigUint,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Point {
    Infinity,
    Coordinate { x: Fp, y: Fp },
}




impl EllipticCurve {
    pub fn new_point(&self, x: Fp, y: Fp) -> Result<Point, &'static str> {
        let y2 = y.clone() * y.clone();
        let x_clone = x.clone();
        let x3 = x_clone.clone() * x_clone.clone() * x_clone;
        let ax = self.a.clone() * x.clone();
        let x3_ax_b = x3 + ax + self.b.clone();
        if y2 == x3_ax_b { Ok(Point::Coordinate { x, y }) } else { Err("O ponto não está na curva.") }
    }

    pub fn add(&self, p1: &Point, p2: &Point) -> Point {
        match (p1, p2) {
            (_, Point::Infinity) => p1.clone(),
            (Point::Infinity, _) => p2.clone(),
            (Point::Coordinate { x: x1, y: y1 }, Point::Coordinate { x: x2, y: y2 }) => {
                if x1 == x2 && y1.clone() + y2.clone() == Fp::new(BigUint::zero(), self.a.prime.clone()) {
                    return Point::Infinity;
                }
                
                let m = if x1 == x2 {
                    let three = Fp::new(BigUint::from(3u32), self.a.prime.clone());
                    let two = Fp::new(BigUint::from(2u32), self.a.prime.clone());
                    let x1_2 = x1.clone() * x1.clone();
                    let num = three * x1_2 + self.a.clone();
                    let den = two * y1.clone();
                    num * den.inverse()
                } else {
                    let num = y2.clone() - y1.clone();
                    let den = x2.clone() - x1.clone();
                    num * den.inverse()
                };
                
                let x3 = m.clone() * m.clone() - x1.clone() - x2.clone();
                let y3 = m * (x1.clone() - x3.clone()) - y1.clone();
                Point::Coordinate { x: x3, y: y3 }
            }
        }
    }   
    pub fn scalar_mult(&self, k: &BigUint, p: &Point) -> Point {
        let mut r0 = Point::Infinity;
        let mut r1 = p.clone();

        let num_bits = k.bits();

        if num_bits == 0 {
            return Point::Infinity;
        }

        for i in (0..num_bits).rev() {
            let bit = k.bit(i);
            if bit {
                r0 = self.add(&r0, &r1);
                r1 = self.add(&r1, &r1);
            } else {
                r1 = self.add(&r0, &r1);
                r0 = self.add(&r0, &r0);
            }
        }
        r0
        }
        pub fn generate_keypair(&self) -> (PrivateKey, PublicKey) {
                let mut rng = rand::thread_rng();
                let one = BigUint::one();
                let private_key_scalar = rng.gen_biguint_range(&one, &self.order);
                let private_key = PrivateKey { scalar: private_key_scalar };
                let public_key_point = self.scalar_mult(&private_key.scalar, &self.generator);
                let public_key = PublicKey { point: public_key_point };
                (private_key, public_key)
            }

            pub fn shared_secret(&self, private_key: &PrivateKey, public_key: &PublicKey) -> Point {
                if public_key.point == Point::Infinity {
                    panic!("A chave pública não pode ser o Ponto no Infinito");
                }
                self.scalar_mult(&private_key.scalar, &public_key.point)
            }
}


#[cfg(test)]
mod tests {
    use super::*;

    // --- Testes de Campo Finito ---
    #[test]
    fn test_fp_ops() {
        let p = BigUint::from(13u32);
        let a = Fp::new(BigUint::from(8u32), p.clone());
        let b = Fp::new(BigUint::from(7u32), p.clone());
        assert_eq!((a + b).value, BigUint::from(2u32));
    }
    
    
    fn setup_test_curve() -> EllipticCurve {
        let p = BigUint::from(23u32);
        let a = Fp::new(BigUint::from(1u32), p.clone());
        let b = Fp::new(BigUint::from(1u32), p.clone());
        let g_x = Fp::new(BigUint::from(1u32), p.clone());
        let g_y = Fp::new(BigUint::from(7u32), p.clone());
        let generator = Point::Coordinate { x: g_x, y: g_y };
        let order = BigUint::from(28u32);
        
        EllipticCurve { a, b, generator, order }
    }

    #[test]
    fn test_scalar_mult() {
        let curve = setup_test_curve();
        let p = curve.generator.clone();
        let k = BigUint::from(4u32);

        let expected_x = Fp::new(BigUint::from(17u32), curve.a.prime.clone());
        let expected_y = Fp::new(BigUint::from(20u32), curve.a.prime.clone());
        let expected_point = Point::Coordinate { x: expected_x, y: expected_y };

        let result = curve.scalar_mult(&k, &p);
        assert_eq!(result, expected_point);
    }
    
    #[test]
    fn test_ecdh_dance() {
        let curve = setup_test_curve();
        let (alice_private, alice_public) = curve.generate_keypair();
        let (bob_private, bob_public) = curve.generate_keypair();
        let alice_secret = curve.shared_secret(&alice_private, &bob_public);
        let bob_secret = curve.shared_secret(&bob_private, &alice_public);

        assert_ne!(alice_secret, Point::Infinity);
        assert_eq!(alice_secret, bob_secret);
        
        println!("\nTeste de Integração ECDH Concluído com Sucesso!");
        println!("Segredo de Alice: {:?}", alice_secret);
        println!("Segredo de Bob:   {:?}", bob_secret);
    }
}