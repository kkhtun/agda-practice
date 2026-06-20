module Test where


data Bool : Set where
  false : Bool
  true : Bool

resnica : Bool
resnica = true

and : Bool → Bool → Bool
and false false = false
and false true = false
and true false = false
and true true = true

and' : Bool → Bool → Bool
and' false q = false
and' true q = q

and'' : Bool → Bool → Bool
and'' false _ = false
and'' true q = q

not : Bool -> Bool
not false = true
not true = false

¬ : Bool -> Bool
¬ false = true
¬ true = false


infixl 10 _∧_
_∧_ : Bool → Bool → Bool
false ∧ _ = false
true ∧ q = q

infix 5 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if false then x else y = x
if true then x else y = y


data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

one : ℕ
one = suc zero

{-# BUILTIN NATURAL ℕ #-}

fortytwo : ℕ
fortytwo = 42

trillion : ℕ
trillion = 1000000000000


-- Recursive functions

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))


infixl 6 _+_
_+_ : ℕ → ℕ → ℕ
zero + n = n
suc n + m = suc (n + m)

infixl 7 _*_
_*_ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = (m * n) + n

{-# BUILTIN NATPLUS _+_ #-}
{-# BUILTIN NATTIMES _*_ #-}


data even : ℕ → Set where
  even-z : even zero
  even-ss : {n : ℕ} → even n → even (suc (suc n))

four-is-even : even (suc (suc (suc (suc zero))))
four-is-even = even-ss (even-ss even-z)

evenᴮ : ℕ → Bool
oddᴮ : ℕ → Bool

evenᴮ 0 = true
evenᴮ (suc n) = oddᴮ n

oddᴮ 0 = false
oddᴮ (suc n) = evenᴮ n

data _≠0 : ℕ → Set where
  suc≠0 : {n : ℕ} → suc n ≠0

42≠0 : 42 ≠0 -- an example type indexed by a number 42, _≠0 is a family of types (dependent) 
42≠0 = suc≠0

non-zero : ℕ → Bool
non-zero zero = false
non-zero (suc n) = true


infix 4 _≡ᴺ_
data _≡ᴺ_ : ℕ → ℕ → Set where
  z≡ᴺz : zero ≡ᴺ zero
  s≡ᴺs : {m n : ℕ} → m ≡ᴺ n → suc m ≡ᴺ suc n

2+2≡ᴺ1+3 : 2 + 2 ≡ᴺ 1 + 3
2+2≡ᴺ1+3 = s≡ᴺs (s≡ᴺs (s≡ᴺs (s≡ᴺs z≡ᴺz)))

≡ᴺ-refl : {n : ℕ} → n ≡ᴺ n
≡ᴺ-refl {zero} = z≡ᴺz
≡ᴺ-refl {suc n} = s≡ᴺs ≡ᴺ-refl

-- Study for transitive and symmetric cases

≡ᴺ-trans : {k m n : ℕ} → k ≡ᴺ m → m ≡ᴺ n → k ≡ᴺ n
≡ᴺ-trans z≡ᴺz z≡ᴺz = z≡ᴺz
≡ᴺ-trans (s≡ᴺs p) (s≡ᴺs q) = s≡ᴺs (≡ᴺ-trans p q)

≡ᴺ-sym : {m n : ℕ} → m ≡ᴺ n → n ≡ᴺ m
≡ᴺ-sym z≡ᴺz = z≡ᴺz
≡ᴺ-sym (s≡ᴺs p) = s≡ᴺs (≡ᴺ-sym p)


infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : {n : ℕ} → zero ≤ n
  s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

5≤42 : 5 ≤ 42
5≤42 = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))
