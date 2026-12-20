import Mathlib
import Target

-- The least index with positive multiplicity controls the scaled defect of a sorted list.
open Filter Topology

noncomputable def Loewy.profile (w : ℕ → ℕ → ℝ) (xs : List ℕ) (n : ℕ) : ℝ :=
  (xs.map (fun j => 1 - w j n)).prod

theorem Loewy.scaled_defect
    (w : ℕ → ℕ → ℝ)
    (vanishes : ∀ j, Tendsto (w j) atTop (𝓝 0))
    (eventually_nonzero : ∀ j, ∀ᶠ n in atTop, w j n ≠ 0)
    (ratio : ∀ d j, d < j → Tendsto (fun n => w j n / w d n) atTop (𝓝 0))
    (d : ℕ) (xs : List ℕ) (lower : ∀ j ∈ xs, d ≤ j) :
    Tendsto (fun n => (1 - Loewy.profile w xs n) / w d n)
      atTop (𝓝 (xs.count d : ℝ)) := by
  induction xs with
  | nil =>
    simp [Loewy.profile]
  | cons j js ih =>
    have hdj := lower j (List.mem_cons_self ..)
    have htail := ih (fun k hk => lower k (List.mem_cons_of_mem _ hk))
    have hvan : Tendsto (fun n => 1 - w j n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (vanishes j)
    have hident : (fun n => (1 - Loewy.profile w (j :: js) n) / w d n) =
        (fun n => w j n / w d n +
          (1 - w j n) * ((1 - Loewy.profile w js n) / w d n)) := by
      funext n
      simp only [Loewy.profile, List.map_cons, List.prod_cons]
      ring
    rw [hident]
    rcases eq_or_lt_of_le hdj with rfl | hlt
    · have hone : Tendsto (fun n => w d n / w d n) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_nonzero d] with n hn
          exact (div_self hn).symm)
      simpa [List.count_cons, add_comm] using hone.add (hvan.mul htail)
    · have hne : j ≠ d := ne_of_gt hlt
      simpa [List.count_cons, hne, Ne.symm hne] using (ratio d j hlt).add (hvan.mul htail)

theorem Loewy.sorted_profiles_identify
    (w : ℕ → ℕ → ℝ)
    (vanishes : ∀ j, Tendsto (w j) atTop (𝓝 0))
    (eventually_nonzero : ∀ j, ∀ᶠ n in atTop, w j n ≠ 0)
    (ratio : ∀ d j, d < j → Tendsto (fun n => w j n / w d n) atTop (𝓝 0))
    (xs ys : List ℕ) (sx : xs.Pairwise (· ≤ ·)) (sy : ys.Pairwise (· ≤ ·))
    (eq_profiles : ∀ᶠ n in atTop, Loewy.profile w xs n = Loewy.profile w ys n) :
    xs = ys := by
  have compare (d : ℕ) (a b : List ℕ)
      (ha : ∀ j ∈ a, d ≤ j) (hb : ∀ j ∈ b, d ≤ j)
      (hp : ∀ᶠ n in atTop, Loewy.profile w a n = Loewy.profile w b n) :
      a.count d = b.count d := by
    have ha' := Loewy.scaled_defect w vanishes eventually_nonzero ratio d a ha
    have hb' := Loewy.scaled_defect w vanishes eventually_nonzero ratio d b hb
    have same : (fun n => (1 - Loewy.profile w a n) / w d n) =ᶠ[atTop]
        (fun n => (1 - Loewy.profile w b n) / w d n) :=
      hp.mono (fun n h => by simpa only using congrArg (fun p : ℝ => (1 - p) / w d n) h)
    exact_mod_cast tendsto_nhds_unique (ha'.congr' same) hb'
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hl : ∀ j ∈ y :: ys, y ≤ j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact (List.pairwise_cons.mp sy).1 j hj
      have hc := compare y [] (y :: ys) (by simp) hl eq_profiles
      simp at hc
  | cons x xs ih =>
    have hx : ∀ j ∈ x :: xs, x ≤ j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · exact (List.pairwise_cons.mp sx).1 j hj
    cases ys with
    | nil =>
      have hc := compare x (x :: xs) [] hx (by simp) eq_profiles
      simp at hc
    | cons y ys =>
      have hy : ∀ j ∈ y :: ys, y ≤ j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact (List.pairwise_cons.mp sy).1 j hj
      have hyx : y ≤ x := by
        by_contra! h
        have hc := compare x (x :: xs) (y :: ys) hx
          (fun j hj => (le_of_lt h).trans (hy j hj)) eq_profiles
        have hn : x ∉ y :: ys := fun hm => (not_le_of_gt h) (hy x hm)
        rw [List.count_eq_zero_of_not_mem hn] at hc
        simp at hc
      have hxy : x ≤ y := by
        by_contra! h
        have hc := compare y (x :: xs) (y :: ys)
          (fun j hj => (le_of_lt h).trans (hx j hj)) hy eq_profiles
        have hn : y ∉ x :: xs := fun hm => (not_le_of_gt h) (hx y hm)
        rw [List.count_eq_zero_of_not_mem hn] at hc
        simp at hc
      have hxy_eq : x = y := le_antisymm hxy hyx
      subst y
      have hfactor : ∀ᶠ n in atTop, w x n < 1 :=
        (vanishes x).eventually (Iio_mem_nhds zero_lt_one)
      have hp : ∀ᶠ n in atTop, Loewy.profile w xs n = Loewy.profile w ys n := by
        filter_upwards [eq_profiles, hfactor] with n h hn
        simp only [Loewy.profile, List.map_cons, List.prod_cons] at h
        exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hn)) h
      exact congrArg (List.cons x)
        (ih ys (List.pairwise_cons.mp sx).2 (List.pairwise_cons.mp sy).2 hp)

noncomputable def Loewy.nonzeroProb (d n : ℕ) : ℝ :=
  ((n + d).choose d : ℝ) * (1 / ((d : ℝ) + 2)) ^ n

theorem Loewy.choose_bound (d n : ℕ) (hn : 1 ≤ n) :
    ((n + d).choose d : ℝ) ≤ ((d : ℝ) + 1) ^ d * (n : ℝ) ^ d := by
  have hnat : n + d ≤ (d + 1) * n := by
    calc
      n + d ≤ n + d * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right d hn) n
      _ = (d + 1) * n := by ring
  calc
    ((n + d).choose d : ℝ) ≤ ((n + d : ℕ) : ℝ) ^ d := by
      exact_mod_cast Nat.choose_le_pow (n + d) d
    _ ≤ (((d + 1) * n : ℕ) : ℝ) ^ d := by
      gcongr
    _ = ((d : ℝ) + 1) ^ d * (n : ℝ) ^ d := by push_cast; rw [mul_pow]

theorem Loewy.nonzeroProb_pos (d n : ℕ) : 0 < Loewy.nonzeroProb d n := by
  have hc : (0 : ℝ) < ((n + d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ n + d by omega)
  unfold Loewy.nonzeroProb
  positivity

theorem Loewy.nonzeroProb_vanishes (d : ℕ) :
    Tendsto (Loewy.nonzeroProb d) atTop (𝓝 0) := by
  let a : ℝ := 1 / ((d : ℝ) + 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity), one_mul]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have upper : Tendsto (fun n : ℕ => ((d : ℝ) + 1) ^ d * ((n : ℝ) ^ d * a ^ n))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one d ha ha').const_mul (((d : ℝ) + 1) ^ d)
  apply squeeze_zero' _ _ upper
  · exact Filter.Eventually.of_forall fun n => (Loewy.nonzeroProb_pos d n).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    unfold Loewy.nonzeroProb
    change ((n + d).choose d : ℝ) * a ^ n ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Loewy.choose_bound d n hn) (pow_nonneg ha n)

theorem Loewy.nonzeroProb_ratio (d j : ℕ) (hdj : d < j) :
    Tendsto (fun n => Loewy.nonzeroProb j n / Loewy.nonzeroProb d n) atTop (𝓝 0) := by
  let a : ℝ := ((d : ℝ) + 2) / ((j : ℝ) + 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity), one_mul]
    have hreal : (d : ℝ) < (j : ℝ) := by exact_mod_cast hdj
    linarith
  have upper : Tendsto (fun n : ℕ => ((j : ℝ) + 1) ^ j * ((n : ℝ) ^ j * a ^ n))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one j ha ha').const_mul (((j : ℝ) + 1) ^ j)
  apply squeeze_zero' _ _ upper
  · exact Filter.Eventually.of_forall fun n =>
      div_nonneg (Loewy.nonzeroProb_pos j n).le (Loewy.nonzeroProb_pos d n).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hchoose : 1 ≤ ((n + d).choose d : ℝ) := by
      exact_mod_cast Nat.choose_pos (show d ≤ n + d by omega)
    have ha_eq : (1 / ((j : ℝ) + 2)) / (1 / ((d : ℝ) + 2)) = a := by
      dsimp [a]
      field_simp
    unfold Loewy.nonzeroProb
    rw [mul_div_mul_comm, ← div_pow, ha_eq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha n)
    exact (div_le_self (by positivity) hchoose).trans (Loewy.choose_bound j n hn)

theorem Loewy.binomial_profiles_identify
    (xs ys : List ℕ) (sx : xs.Pairwise (· ≤ ·)) (sy : ys.Pairwise (· ≤ ·))
    (same : ∀ᶠ n in atTop, Loewy.profile Loewy.nonzeroProb xs n =
      Loewy.profile Loewy.nonzeroProb ys n) : xs = ys :=
  Loewy.sorted_profiles_identify Loewy.nonzeroProb Loewy.nonzeroProb_vanishes
    (fun j => Filter.Eventually.of_forall fun n => (Loewy.nonzeroProb_pos j n).ne')
    Loewy.nonzeroProb_ratio xs ys sx sy same

-- A principal local ring of finite Loewy length has exactly the powers of its maximal ideal.
theorem Loewy.ideal_principal_of_surj {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (surj : Function.Surjective f)
    (principal : ∀ I : Ideal R, ∃ r : R, I = Ideal.span {r}) :
    ∀ I : Ideal S, ∃ r : S, I = Ideal.span {r} := by
  intro I
  obtain ⟨r, hr⟩ := principal (Ideal.comap f I)
  refine ⟨f r, ?_⟩
  have h := congrArg (Ideal.map f) hr
  simpa [Ideal.map_comap_of_surjective f surj, Ideal.map_span] using h

theorem Loewy.powers_surjective {A : Type} [CommRing A]
    (principal : ∀ I : Ideal A, ∃ r : A, I = Ideal.span {r})
    (M : Ideal A) (unique : ∀ I : Ideal A, I.IsMaximal → I = M)
    (l : ℕ) (last : M ^ l = ⊥) :
    Function.Surjective (fun v : Fin (l + 1) => M ^ v.val) := by
  classical
  intro I
  obtain ⟨r, rfl⟩ := principal I
  by_cases hr : r = 0
  · subst r
    exact ⟨⟨l, by omega⟩, by simpa using last⟩
  obtain ⟨pi, hpi⟩ := principal M
  have hx : ∃ a : ℕ, r ∉ M ^ a := ⟨l, by simpa [last] using hr⟩
  let b := Nat.find hx
  have hb : b ≤ l := Nat.find_min' hx (by simpa [last] using hr)
  have hfail : r ∉ M ^ b := Nat.find_spec hx
  have hbpos : 0 < b := by
    by_contra! hh
    have hbzero : b = 0 := by omega
    simp [hbzero, Ideal.one_eq_top] at hfail
  let v := b - 1
  have hsucc : v + 1 = b := by dsimp [v]; omega
  have hmem : r ∈ M ^ v := by
    by_contra h
    have hh := Nat.find_min' hx h
    change b ≤ v at hh
    omega
  have hp (k : ℕ) : M ^ k = Ideal.span {pi ^ k} := by
    rw [hpi, Ideal.span_singleton_pow]
  rw [hp] at hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have hau : IsUnit a := by
    by_contra hn
    obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hn)
    rw [unique N hN] at hle
    have ham : a ∈ M := hle (Ideal.mem_span_singleton_self _)
    apply hfail
    rw [← hsucc, pow_succ, ← ha]
    have hpow : pi ^ v ∈ M ^ v := by rw [hp]; exact Ideal.mem_span_singleton_self _
    simpa only [mul_comm] using Ideal.mul_mem_mul hpow ham
  refine ⟨⟨v, by omega⟩, ?_⟩
  change M ^ v = Ideal.span {r}
  rw [hp, ← ha, Ideal.span_singleton_mul_left_unit hau]

theorem Loewy.power_eq_bot_iff {A : Type} [CommRing A]
    (M : Ideal A) (maximal : M.IsMaximal) (l : ℕ)
    (last : M ^ l = ⊥) (minimal : ∀ t : ℕ, 0 < t → t < l → M ^ t ≠ ⊥) (t : ℕ) :
    M ^ t = ⊥ ↔ l ≤ t := by
  constructor
  · intro h
    by_contra! ht
    by_cases ht0 : t = 0
    · subst t
      have hh : (⊤ : Ideal A) = ⊥ := by simpa [Ideal.one_eq_top] using h
      exact maximal.ne_top (le_antisymm le_top (by rw [hh]; exact bot_le))
    · exact minimal t (Nat.pos_of_ne_zero ht0) ht h
  · intro h
    exact le_antisymm (last ▸ Ideal.pow_le_pow_right h) bot_le

theorem Loewy.powers_injective {A : Type} [CommRing A]
    (M : Ideal A) (maximal : M.IsMaximal) (l : ℕ)
    (last : M ^ l = ⊥) (minimal : ∀ t : ℕ, 0 < t → t < l → M ^ t ≠ ⊥) :
    Function.Injective (fun v : Fin (l + 1) => M ^ v.val) := by
  have horder (a b : Fin (l + 1)) (hab : a.val < b.val)
      (heq : M ^ a.val = M ^ b.val) : False := by
    have step : M ^ (a.val + 1) = M ^ a.val :=
      le_antisymm (Ideal.pow_le_pow_right (Nat.le_succ _))
        (heq ▸ Ideal.pow_le_pow_right (by omega))
    have stable (k : ℕ) : M ^ (a.val + k) = M ^ a.val := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, step]
    have ha : M ^ a.val = ⊥ := by
      have h := stable (l - a.val)
      have he : a.val + (l - a.val) = l := by omega
      simpa [he, last] using h.symm
    have hnot := (Loewy.power_eq_bot_iff M maximal l last minimal a.val).mp ha
    omega
  intro a b hab
  apply Fin.ext
  exact le_antisymm (by by_contra! h; exact horder b a h hab.symm)
    (by by_contra! h; exact horder a b h hab)

-- Adding one slack coordinate converts the exponent tuples to a symmetric power.
open scoped BigOperators

noncomputable def Loewy.boundedSumEquiv (k d : ℕ) :
    {v : Fin k → Fin (d + 2) // ∑ i, (v i).val ≤ d} ≃
      {v : Fin (k + 1) → ℕ // ∑ i, v i = d} where
  toFun v := ⟨Fin.cons (d - ∑ i, (v.val i).val) (fun i => (v.val i).val), by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega⟩
  invFun v := ⟨fun i => ⟨v.val i.succ, by
    have h : v.val i.succ ≤ ∑ j, v.val j :=
      Finset.single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)
    rw [v.property] at h
    omega⟩, by
    change ∑ i : Fin k, v.val i.succ ≤ d
    have h := v.property
    rw [Fin.sum_univ_succ] at h
    omega⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.cons (α := fun _ : Fin (k + 1) => ℕ) (d - ∑ j : Fin k, v.val j.succ) (fun j => v.val j.succ) 0 = v.val 0
      rw [Fin.cons_zero]
      have h := v.property
      rw [Fin.sum_univ_succ] at h
      omega
    · simp

theorem Loewy.boundedSumCard (k d : ℕ) :
    Nat.card {v : Fin k → Fin (d + 2) // ∑ i, (v i).val ≤ d} = (k + d).choose d := by
  classical
  rw [Nat.card_congr ((Loewy.boundedSumEquiv k d).trans (Sym.equivNatSumOfFintype _ _).symm)]
  rw [Sym.natCard_sym_eq_choose, Nat.card_fin]
  congr 2
  omega

-- The zero-product event in a finite product requires zero product in every coordinate.
open scoped BigOperators

noncomputable def Loewy.zeroProbability (R : Type) [CommRing R] (k : ℕ) : ℚ :=
  (Nat.card {I : Fin k → Ideal R // Finset.univ.prod I = ⊥} : ℚ) /
    (Nat.card (Ideal R) : ℚ) ^ k

noncomputable def Loewy.nonzeroProbability (R : Type) [CommRing R] (k : ℕ) : ℚ :=
  (Nat.card {I : Fin k → Ideal R // Finset.univ.prod I ≠ ⊥} : ℚ) /
    (Nat.card (Ideal R) : ℚ) ^ k

theorem Loewy.nonzero_eq_complement (R : Type) [CommRing R] [Finite (Ideal R)] (k : ℕ) :
    Loewy.nonzeroProbability R k = 1 - Loewy.zeroProbability R k := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl
    (fun I : Fin k → Ideal R => Finset.univ.prod I = ⊥))
  rw [Nat.card_sum, Nat.card_fun, Nat.card_fin] at h
  have hq := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast at hq
  unfold Loewy.nonzeroProbability Loewy.zeroProbability
  have hcard : 0 < Nat.card (Ideal R) := Nat.card_pos
  field_simp
  linarith

theorem Loewy.zeroProbability_pi (ι : Type) [Fintype ι]
    (A : ι → Type) [∀ i, CommRing (A i)] (k : ℕ) :
    Loewy.zeroProbability (∀ i, A i) k =
      ∏ i, Loewy.zeroProbability (A i) k := by
  classical
  let iso : Ideal (∀ i, A i) ≃ (∀ i, Ideal (A i)) := Ideal.piOrderIso.toEquiv
  let e : (Fin k → Ideal (∀ i, A i)) ≃ (∀ i, Fin k → Ideal (A i)) :=
    (Equiv.piCongrRight (fun _ => iso)).trans (Equiv.piComm (fun _ i => Ideal (A i)))
  have hnonzero :
      ∀ x : Fin k → Ideal (∀ i, A i),
        Finset.univ.prod x ≠ ⊥ ↔ ∃ i, Finset.univ.prod (e x i) ≠ ⊥ := by
    intro x
    have heq :
        ∀ i, iso (Finset.univ.prod x) i = Finset.univ.prod (e x i) := by
      intro i
      change (Finset.univ.prod x).map (Pi.evalRingHom A i) =
        ∏ j, (x j).map (Pi.evalRingHom A i)
      exact map_prod (Ideal.mapHom (Pi.evalRingHom A i)) _ _
    have hbot : ∀ i, iso (⊥ : Ideal (∀ i, A i)) i = ⊥ := fun _ => Ideal.map_bot
    constructor
    · intro hx
      by_contra! h
      apply hx
      apply iso.injective
      funext i
      rw [heq i, hbot i, h i]
    · rintro ⟨i, hi⟩ h
      apply hi
      rw [← heq i, h, hbot i]
  have hzero :
      ∀ x : Fin k → Ideal (∀ i, A i),
        Finset.univ.prod x = ⊥ ↔ ∀ i, Finset.univ.prod (e x i) = ⊥ := by
    intro x
    simpa only [not_exists, not_not] using not_congr (hnonzero x)
  have total := Nat.card_congr iso
  rw [Nat.card_pi] at total
  have good := Nat.card_congr ((e.subtypeEquiv
    (p := fun x => Finset.univ.prod x = ⊥)
    (q := fun x => ∀ i, Finset.univ.prod (x i) = ⊥) hzero).trans
      (Equiv.subtypePiEquivPi (p := fun (i : ι) (v : Fin k → Ideal (A i)) =>
        Finset.univ.prod v = ⊥)))
  rw [Nat.card_pi] at good
  unfold Loewy.zeroProbability
  rw [total, good]
  push_cast
  rw [← Finset.prod_pow, Finset.prod_div_distrib]

theorem Loewy.zeroProductIso {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (k : ℕ) :
    Loewy.zeroProbability R k = Loewy.zeroProbability S k := by
  classical
  let idealIso := e.idealComapOrderIso.symm.toEquiv
  let tupleIso : (Fin k → Ideal R) ≃ (Fin k → Ideal S) :=
    Equiv.piCongrRight fun _ => idealIso
  have h (x : Fin k → Ideal R) :
      Finset.univ.prod x = ⊥ ↔ Finset.univ.prod (tupleIso x) = ⊥ := by
    have hp : idealIso (Finset.univ.prod x) = Finset.univ.prod (tupleIso x) :=
      map_prod (Ideal.mapHom e) _ _
    have hb : idealIso (⊥ : Ideal R) = ⊥ := Ideal.map_bot
    rw [← hp, ← hb, idealIso.apply_eq_iff_eq]
  unfold Loewy.zeroProbability
  rw [Nat.card_congr (tupleIso.subtypeEquiv (q := fun x => Finset.univ.prod x = ⊥) h), Nat.card_congr idealIso]

-- Counting the nonzero products gives the binomial factor for a single chain ring.
theorem Loewy.chain_probability {A : Type} [CommRing A]
    (principal : ∀ I : Ideal A, ∃ r : A, I = Ideal.span {r})
    (M : Ideal A) (maximal : M.IsMaximal)
    (unique : ∀ I : Ideal A, I.IsMaximal → I = M)
    (l : ℕ) (positive : 0 < l) (last : M ^ l = ⊥)
    (minimal : ∀ t : ℕ, 0 < t → t < l → M ^ t ≠ ⊥) (k : ℕ) :
    (Loewy.nonzeroProbability A k : ℝ) = Loewy.nonzeroProb (l - 1) k := by
  classical
  let x : Fin (l + 1) ≃ Ideal A := Equiv.ofBijective (fun v => M ^ v.val)
    ⟨Loewy.powers_injective M maximal l last minimal,
     Loewy.powers_surjective principal M unique l last⟩
  let et : (Fin k → Fin (l + 1)) ≃ (Fin k → Ideal A) :=
    Equiv.piCongrRight fun _ => x
  have prod_eq (v : Fin k → Fin (l + 1)) :
      Finset.univ.prod (et v) = M ^ (∑ i, (v i).val) := by
    change (∏ i : Fin k, M ^ (v i).val) = M ^ (∑ i, (v i).val)
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (v i).val) M
  have cond (v : Fin k → Fin (l + 1)) :
      (∑ i, (v i).val ≤ l - 1) ↔ Finset.univ.prod (et v) ≠ ⊥ := by
    simp only [prod_eq, Ne, Loewy.power_eq_bot_iff M maximal l last minimal]
    omega
  have good := Nat.card_congr (et.subtypeEquiv
    (p := fun v => ∑ i, (v i).val ≤ l - 1)
    (q := fun v => Finset.univ.prod v ≠ ⊥)
    cond)
  have size := Nat.card_congr x
  rw [Nat.card_fin] at size
  have hd : l - 1 + 2 = l + 1 := by omega
  have hnum := Loewy.boundedSumCard k (l - 1)
  rw [hd] at hnum
  unfold Loewy.nonzeroProbability Loewy.nonzeroProb
  rw [← good, ← size, hnum]
  push_cast
  have hreal : ((l - 1 : ℕ) : ℝ) + 2 = (l : ℝ) + 1 := by
    have hnat : l - 1 + 1 = l := by omega
    exact_mod_cast (show l - 1 + 2 = l + 1 from hd)
  rw [hreal]
  simp [div_eq_mul_inv, inv_pow]

-- Transport the sorted list equality back to the original component indices.
theorem Loewy.fiber_card {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    Fintype.card {i // f i = a} = (List.ofFn f).count a := by
  rw [Fintype.card_subtype]
  simpa using (Fin.card_filter_univ_eq_vector_get_eq_count a (List.Vector.ofFn f))

theorem Loewy.ofFn_perm_match {m l : ℕ} (a : Fin m → ℕ) (b : Fin l → ℕ)
    (h : (List.ofFn a).Perm (List.ofFn b)) :
    m = l ∧ ∃ e : Fin m ≃ Fin l, ∀ i, a i = b (e i) := by
  have hm : m = l := by simpa using h.length_eq
  have fibers (v : ℕ) : {i // a i = v} ≃ {j // b j = v} := by
    refine Fintype.equivOfCardEq ?_
    rw [Loewy.fiber_card, Loewy.fiber_card]
    exact h.count_eq v
  let e := (Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv b))
  exact ⟨hm, e, fun i => ((fibers (a i)) ⟨i, rfl⟩).property.symm⟩

theorem Loewy.profiles_match {m l : ℕ} (a : Fin m → ℕ) (b : Fin l → ℕ)
    (hp : ∀ᶠ k in atTop,
      (∏ i : Fin m, (1 - Loewy.nonzeroProb (a i) k)) =
        (∏ j : Fin l, (1 - Loewy.nonzeroProb (b j) k))) :
    m = l ∧ ∃ e : Fin m ≃ Fin l, ∀ i, a i = b (e i) := by
  let order : ℕ → ℕ → Bool := fun x y => decide (x ≤ y)
  let xs := (List.ofFn a).mergeSort order
  let ys := (List.ofFn b).mergeSort order
  have sorted (list : List ℕ) : (list.mergeSort order).Pairwise (· ≤ ·) := by
    apply List.Pairwise.imp (fun {x y} h => of_decide_eq_true h)
    exact List.pairwise_mergeSort (le := order)
      (fun x y z hxy hyz => decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
      (fun x y => by simp [order, le_total]) list
  have hx : xs.Perm (List.ofFn a) := List.mergeSort_perm _ _
  have hy : ys.Perm (List.ofFn b) := List.mergeSort_perm _ _
  have as_product {count : ℕ} (f : Fin count → ℕ) (k : ℕ) :
      Loewy.profile Loewy.nonzeroProb (List.ofFn f) k = ∏ i, (1 - Loewy.nonzeroProb (f i) k) := by
    simp only [Loewy.profile, List.map_ofFn, Fin.prod_ofFn, Function.comp_apply]
  have hs : ∀ᶠ k in atTop,
      Loewy.profile Loewy.nonzeroProb xs k = Loewy.profile Loewy.nonzeroProb ys k := by
    filter_upwards [hp] with k hk
    have hp₁ : Loewy.profile Loewy.nonzeroProb xs k =
        Loewy.profile Loewy.nonzeroProb (List.ofFn a) k :=
      (hx.map (fun d => 1 - Loewy.nonzeroProb d k)).prod_eq
    have hp₂ : Loewy.profile Loewy.nonzeroProb ys k =
        Loewy.profile Loewy.nonzeroProb (List.ofFn b) k :=
      (hy.map (fun d => 1 - Loewy.nonzeroProb d k)).prod_eq
    rw [hp₁, hp₂, as_product, as_product, hk]
  have hxy : xs = ys :=
    Loewy.binomial_profiles_identify xs ys (sorted _) (sorted _) hs
  exact Loewy.ofFn_perm_match a b (hx.symm.trans (hxy ▸ hy))

theorem Loewy.zeroProbability_decomposition
    {R : Type} [CommRing R] {m : ℕ} (A : Fin m → Type) [∀ i, CommRing (A i)]
    [∀ i, Finite (A i)]
    (a : Fin m → ℕ)
    (p : ∀ I : Ideal R, ∃ r : R, I = Ideal.span {r})
    (e : R ≃+* (∀ i, A i))
    (h : ∀ i, ∃ M : Ideal (A i), M.IsMaximal ∧
      (∀ N : Ideal (A i), N.IsMaximal → N = M) ∧
      0 < a i ∧ M ^ (a i) = ⊥ ∧
      (∀ t : ℕ, 0 < t → t < a i → M ^ t ≠ ⊥))
    (k : ℕ) :
    (Loewy.zeroProbability R k : ℝ) =
      (∏ i : Fin m, (1 - Loewy.nonzeroProb (a i - 1) k)) := by
  have hlocal (i : Fin m) :
      (Loewy.zeroProbability (A i) k : ℝ) = 1 - Loewy.nonzeroProb (a i - 1) k := by
    obtain ⟨M, hm, hu, hp, hl, hmin⟩ := h i
    let _ : Finite (Ideal (A i)) :=
      Finite.of_injective (fun I : Ideal (A i) => (I : Set (A i))) SetLike.coe_injective
    let f : R →+* A i := (Pi.evalRingHom A i).comp (e : R →+* (∀ j, A j))
    have surj : Function.Surjective f := (Function.surjective_eval i).comp e.surjective
    have hprincipal := Loewy.ideal_principal_of_surj f surj p
    have probability := Loewy.chain_probability hprincipal M hm hu (a i) hp hl hmin k
    rw [Loewy.nonzero_eq_complement] at probability
    push_cast at probability
    linarith
  rw [Loewy.zeroProductIso e, Loewy.zeroProbability_pi]
  push_cast
  exact Finset.prod_congr rfl fun i _ => hlocal i

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro R S _ _ _ _ m l A B _ _ _ _ a b pR pS eR eS ha hb same
  obtain ⟨eR⟩ := eR
  obtain ⟨eS⟩ := eS
  have ha' (i : Fin m) : 0 < a i := by
    obtain ⟨_, M, _, _, h, _, _⟩ := ha i
    exact h
  have hb' (i : Fin l) : 0 < b i := by
    obtain ⟨_, M, _, _, h, _, _⟩ := hb i
    exact h
  have event : ∀ᶠ k in atTop,
      ((∏ i : Fin m, (1 - Loewy.nonzeroProb (a i - 1) k))) =
        (∏ j : Fin l, (1 - Loewy.nonzeroProb (b j - 1) k)) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [← Loewy.zeroProbability_decomposition A a pR eR (fun i => (ha i).2),
        ← Loewy.zeroProbability_decomposition B b pS eS (fun i => (hb i).2)]
    exact congrArg (fun x : ℚ => (x : ℝ)) (same k hk)
  obtain ⟨he, e, h⟩ := Loewy.profiles_match (fun i => a i - 1) (fun j => b j - 1) event
  refine ⟨he, e, fun i => ?_⟩
  have h₁ := ha' i
  have h₂ := hb' (e i)
  have hi := h i
  omega
