import Mathlib

def wishpool_target_prop : Prop :=
  let zeta := fun (A : Type) [CommRing A] (k : ℕ) =>
    (Nat.card {I : Fin k → Ideal A // Finset.univ.prod I = ⊥} : ℚ) /
      (Nat.card (Ideal A) : ℚ) ^ k
  let hasLoewyLength := fun (A : Type) [CommRing A] (n : ℕ) =>
    (∀ I J : Ideal A, I ≤ J ∨ J ≤ I) ∧
      ∃ M : Ideal A,
        M.IsMaximal ∧
        (∀ N : Ideal A, N.IsMaximal → N = M) ∧
        0 < n ∧ M ^ n = ⊥ ∧
        (∀ t : ℕ, 0 < t → t < n → M ^ t ≠ ⊥)
  ∀ (R S : Type) [CommRing R] [CommRing S] [Finite R] [Finite S]
    (m ell : ℕ) (A : Fin m → Type) (B : Fin ell → Type)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)]
    [∀ i, Finite (A i)] [∀ j, Finite (B j)]
    (a : Fin m → ℕ) (b : Fin ell → ℕ),
    (∀ I : Ideal R, ∃ r : R, I = Ideal.span ({r} : Set R)) →
    (∀ J : Ideal S, ∃ s : S, J = Ideal.span ({s} : Set S)) →
    Nonempty (R ≃+* (∀ i : Fin m, A i)) →
    Nonempty (S ≃+* (∀ j : Fin ell, B j)) →
    (∀ i, hasLoewyLength (A i) (a i)) →
    (∀ j, hasLoewyLength (B j) (b j)) →
    (∀ k : ℕ, 2 ≤ k → zeta R k = zeta S k) →
    m = ell ∧ ∃ e : Fin m ≃ Fin ell, ∀ i, a i = b (e i)
