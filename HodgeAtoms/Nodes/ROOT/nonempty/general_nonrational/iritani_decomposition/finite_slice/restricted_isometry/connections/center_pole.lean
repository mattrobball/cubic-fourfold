module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.piece.api

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Unit translations preserve the product when its left input is held fixed. -/
theorem finiteSlice_pole_translation
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (f : L → ℂ) :
    let τ' (l : L) (m : J →₀ ℕ) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      τ l m + if m = 0 then f l • 1 else 0
    ∀ (t : ℤ)
      (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (l' : L) (m' : J →₀ ℕ),
      bulkStarFamily Y theta exponent character b deg B cor τ' t ζ v' l' m' =
      bulkStarFamily Y theta exponent character b deg B cor τ t ζ v' l' m' := by
  classical
  intro τ'
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    HodgeAtoms.smoothOfRelativeDimension_dim (Y := Y)
  -- A basis vector whose coordinate in `1` is nonzero is a scalar multiple of `1`.
  have hdeg_of_repr_one : ∀ j : Fin N,
      (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) j ≠ 0 → deg j = 0 := by
    intro j hcj
    by_contra hne
    refine hcj ?_
    exact HodgeAtoms.basis_coord_eq_zero_of_deg_ne b deg hb
      (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) 0
      ⟨TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over)),
        HodgeAtoms.one_ordinaryCohomologyRing (ComplexPoint Y.over)⟩ j hne
  have hbj_smul_one : ∀ j : Fin N,
      (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) j ≠ 0 →
        ∃ c : ℂ, b j = c • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
    intro j hcj
    have hdeg := hdeg_of_repr_one j hcj
    obtain ⟨x, hx⟩ := hb j
    haveI : PathConnectedSpace (ComplexPoint Y.over) :=
      BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral (Y := Y.over)
    let x₀ : ComplexPoint Y.over :=
      Classical.choice (inferInstance : Nonempty (ComplexPoint Y.over))
    have hcast : DirectSum.of (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg j) x =
        DirectSum.of (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 0
          (hdeg ▸ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0)) := by
      refine Stacks.DirectSum.of_eq_of_heq (V := fun n : ℕ =>
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n)) hdeg ?_
      simpa using (eqRec_heq hdeg x).symm
    let y : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) := hdeg ▸ x
    let c : ℂ := (TauCeti.singularCohomologyZeroEval (k := ℂ)
      (X := TopCat.of (ComplexPoint Y.over)) x₀) y
    refine ⟨c, ?_⟩
    have hx0 : b j = DirectSum.of _ (0 : ℕ) y := by
      rw [hx, hcast]
    have hx' : y = c • TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (ComplexPoint Y.over)) := by
      simpa [c] using
        TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := ℂ)
          (X := TopCat.of (ComplexPoint Y.over)) x₀ y
    rw [hx0, hx', DirectSum.of_smul]
    rw [← HodgeAtoms.one_ordinaryCohomologyRing (ComplexPoint Y.over)]
  -- Moving an even basis insertion to the front of a list of basis insertions.
  have hperm_j : ∀ (l₁ l₂ : List (Fin N))
      (dd : effectiveNumericalCurveClasses Y.structureMap) (j : Fin N),
      (fun t : Fin N => decide (deg t % 2 = 1)) j = false →
      cor dd 0 ((l₁ ++ j :: l₂).map b) = cor dd 0 ((j :: (l₁ ++ l₂)).map b) := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil =>
      intro l₂ dd j hj
      simp
    | append_singleton l₁' x ih =>
      intro l₂ dd j hj
      have hstep := ordinaryCor_adjacent_swap (Y := Y) (b := b) (deg := deg)
        (odd := fun t : Fin N => decide (deg t % 2 = 1)) (hodd := fun t => rfl)
        (hb := hb) (B := B) (cor := cor) (hIn := hIn) dd l₁' x j l₂
      have hsign : ((-1 : ℂ) ^ (if (fun t : Fin N => decide (deg t % 2 = 1)) x = true ∧
          (fun t : Fin N => decide (deg t % 2 = 1)) j = true then 1 else 0)) = 1 := by
        rw [if_neg (by simp [hj])]
        norm_num
      rw [hsign, one_smul] at hstep
      have ih' := ih (x :: l₂) dd j hj
      simpa only [List.append_assoc, List.singleton_append] using hstep.trans ih'
  -- A basis list of length at least three containing a nonzero unit coordinate has zero correlator.
  have hcor_basis_unit_zero : ∀ (l₁ l₂ : List (Fin N))
      (dd : effectiveNumericalCurveClasses Y.structureMap) (j : Fin N),
      2 ≤ l₁.length + l₂.length →
      (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) j ≠ 0 →
      cor dd 0 ((l₁ ++ j :: l₂).map b) = 0 := by
    intro l₁ l₂ dd j hlen hcj
    obtain ⟨c, hc⟩ := hbj_smul_one j hcj
    have hdeg := hdeg_of_repr_one j hcj
    have hoddj : (fun t : Fin N => decide (deg t % 2 = 1)) j = false := by
      simp [hdeg]
    have h1 := hperm_j l₁ l₂ dd j hoddj
    have h2 : cor dd 0 ((j :: (l₁ ++ l₂)).map b) =
        c • cor dd 0 ((1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
          (l₁ ++ l₂).map b) := by
      rw [List.map_cons, hc]
      simpa using ordinaryCor_smul_insert Y B cor hIn dd 0 []
        ((l₁ ++ l₂).map b) c (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    have hzero : cor dd 0 ((1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
        (l₁ ++ l₂).map b) = 0 := by
      have hst : dd ≠ 0 ∨ 2 ≤ ((l₁ ++ l₂).map b).length :=
        Or.inr (by simpa using hlen)
      exact (ordinaryCor_string Y B cor hIn dd 0 ((l₁ ++ l₂).map b) hst).2
    rw [h1, h2, hzero, smul_zero]
  -- Multilinearity of the correlator in one insertion, expanded in the basis.
  have hsum_cor : ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
      (z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (L1 L2 : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      cor dd 0 (L1 ++ z :: L2) =
        ∑ o : Fin N, b.repr z o • cor dd 0 (L1 ++ b o :: L2) := by
    intro dd z L1 L2
    have hgeneral : ∀ (s : Finset (Fin N)) (c : Fin N → ℂ),
        cor dd 0 (L1 ++ (∑ o ∈ s, c o • b o) :: L2) =
          ∑ o ∈ s, c o • cor dd 0 (L1 ++ b o :: L2) := by
      intro s c
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        simpa using ordinaryCor_smul_insert Y B cor hIn dd 0 L1 L2 (0 : ℂ)
          (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [ordinaryCor_add_insert Y B cor hIn dd 0 L1 L2 (c a • b a)
          (∑ o ∈ s, c o • b o)]
        rw [ordinaryCor_smul_insert Y B cor hIn dd 0 L1 L2 (c a) (b a), ih]
    calc
      cor dd 0 (L1 ++ z :: L2)
          = cor dd 0 (L1 ++ (∑ o : Fin N, b.repr z o • b o) :: L2) := by
              exact congrArg (fun w => cor dd 0 (L1 ++ w :: L2)) (b.sum_repr z).symm
      _ = ∑ o : Fin N, b.repr z o • cor dd 0 (L1 ++ b o :: L2) := by
              simpa using hgeneral Finset.univ (fun o => b.repr z o)
  -- `bulkProdOrd` vanishes when the bulk monomial contains a nonzero unit coordinate.
  have hbulkProdOrd_zero : ∀ (dd : effectiveNumericalCurveClasses Y.structureMap) (i : Fin N)
      (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (P : Fin N →₀ ℕ) (j : Fin N),
      0 < P j → (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) j ≠ 0 →
      bulkProdOrd Y b (fun t : Fin N => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) y dd P = 0 := by
    intro dd i y P j hPj hcj
    rw [bulkProdOrd_def]
    have hdesc : descendantBulkCoefficient (fun t : Fin N => decide (deg t % 2 = 1)) P
        (fun word => cor dd 0 ((b i : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
          (gradedSign
            (fun k => Odd k ∧ Odd (TauCeti.oddDegree
              (fun t : Fin N => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) P))
            y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))) = 0 := by
      apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
      intro word hw
      have hperm : word.Perm P.toMultiset.toList := by
        have hmem : word ∈ P.toMultiset.toList.permutations := by
          simpa using hw
        exact List.mem_permutations.mp hmem
      have hj_mult : j ∈ P.toMultiset := by
        rw [Finsupp.mem_toMultiset]
        exact Finsupp.mem_support_iff.mpr (ne_of_gt hPj)
      have hj_list : j ∈ P.toMultiset.toList := by
        rwa [Multiset.mem_toList]
      have hj_word : j ∈ word := hperm.mem_iff.mpr hj_list
      obtain ⟨w₁, w₂, rfl⟩ := List.mem_iff_append.mp hj_word
      change cor dd 0 ([b i] ++ (gradedSign
        (fun k => Odd k ∧ Odd (TauCeti.oddDegree
          (fun t : Fin N => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) P))
        y) :: (w₁ ++ j :: w₂).map b) = 0
      rw [hsum_cor dd (gradedSign
        (fun k => Odd k ∧ Odd (TauCeti.oddDegree
          (fun t : Fin N => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) P))
        y) [b i] ((w₁ ++ j :: w₂).map b)]
      apply Finset.sum_eq_zero
      intro o _
      have hlen : 2 ≤ (([i, o] ++ w₁).length + w₂.length) := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hz := hcor_basis_unit_zero ([i, o] ++ w₁) w₂ dd j hlen hcj
      have hcor0 : cor dd 0 ([b i] ++ b o :: (w₁ ++ j :: w₂).map b) = 0 := by
        have htarget : (([i, o] ++ w₁) ++ j :: w₂).map b =
            [b i] ++ b o :: (w₁ ++ j :: w₂).map b := by
          simp [List.append_assoc]
        rwa [htarget] at hz
      rw [hcor0, smul_zero]
    rw [hdesc, map_zero, smul_zero]
  -- The star product is unchanged when `τ` changes at bulk monomial zero by a unit multiple.
  intro t ζ v' l' m'
  rw [bulkStarFamily_def, bulkStarFamily_def]
  refine finsum_congr fun s => ?_
  rcases s with ⟨dd, ψ, φ, Λ, P, i, k⟩
  by_cases hcond : (exponent dd, (0 : J →₀ ℕ)) + ψ + φ + Λ.sum = (l', m') ∧
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length
  · simp only [if_pos hcond]
    by_cases hbad : ∃ p ∈ Λ.zip (P.toMultiset.sort (· ≤ ·)),
        p.1.2 = 0 ∧ (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) p.2 ≠ 0
    · obtain ⟨p, hp_mem, hp_m, hp_c⟩ := hbad
      have hp2_sorted : p.2 ∈ P.toMultiset.sort (· ≤ ·) := by
        have hmem_snd : ∀ (l₁ : List (L × (J →₀ ℕ))) (l₂ : List (Fin N)) (a : L × (J →₀ ℕ)) (c : Fin N),
            (a, c) ∈ l₁.zip l₂ → c ∈ l₂ := by
          intro l₁ l₂ a c h
          induction l₁ generalizing l₂ with
          | nil => simp at h
          | cons x xs ih =>
            cases l₂ with
            | nil => simp at h
            | cons y ys =>
              simp only [List.zip_cons_cons, List.mem_cons] at h
              rcases h with hh | hh
              · rw [Prod.mk.injEq] at hh
                rcases hh with ⟨-, hc⟩
                rw [hc]
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih ys hh)
        exact hmem_snd Λ (P.toMultiset.sort (· ≤ ·)) p.1 p.2 hp_mem
      have hp2_mult : p.2 ∈ P.toMultiset :=
        (Multiset.mem_sort (s := P.toMultiset) (r := (· ≤ ·))).mp hp2_sorted
      have hp2_supp : p.2 ∈ P.support := (Finsupp.mem_toMultiset P p.2).mp hp2_mult
      have hPpos : 0 < P p.2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp2_supp)
      have hpord := hbulkProdOrd_zero dd i ((v' ψ.1 ψ.2).coeff k) P p.2 hPpos hp_c
      simp [hpord]
    · push_neg at hbad
      have hmap : (Λ.zip (P.toMultiset.sort (· ≤ ·))).map
            (fun p => b.repr (τ' p.1.1 p.1.2) p.2) =
          (Λ.zip (P.toMultiset.sort (· ≤ ·))).map
            (fun p => b.repr (τ p.1.1 p.1.2) p.2) := by
        apply List.map_congr_left
        intro p hp
        by_cases hm0 : p.1.2 = 0
        · rw [hm0]
          have hc0 : (b.repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) p.2 = 0 :=
            hbad p hp hm0
          simp [τ', hc0, map_add, map_smul, smul_eq_mul]
        · simp [τ', hm0]
      rw [hmap]
  · simp only [if_neg hcond]

/-- A single unit letter acts by a translation of the Fourier index. -/
theorem finiteSlice_pole_letter
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (hex : exponent 0 = 0) (hch : character 0 = 1)
    (a : L) (c : ℂ) (l : L) (m : J →₀ ℕ) :
    bulkStarFamily Y theta exponent character b deg B cor τ 0
      (fun p q => if p = a ∧ q = 0 then c • b u else 0) v l m =
      c • v (l - a) m := by
  classical
  have hp (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) :
      bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b u)
        (decide (deg u % 2 = 1)) y d P = if d = 0 ∧ P = 0 then y else 0 := by
    rw [bulkProdOrd_right_sum Y B cor hIn]
    simp only [bulkProdOrd_comm Y b deg hb B cor hIn u (by simp [hdu]),
      bulkProdOrd_unit Y b deg hb B cor hIn u hu hdu]
    split_ifs
    · exact b.sum_repr y
    · simp
  let idx (n : ℕ) : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
      (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ :=
    (0, (l - a,m), (a,0), [], 0, u, n)
  have hi : Function.Injective idx := fun _ _ h => congrArg (fun s => s.2.2.2.2.2.2) h
  have hsign : bulkStarFamilySign theta 0 deg (l-a,m) (a,0) [] 0 = 1 := by
    rw [bulkStarFamilySign_of_even theta 0 (by simp), bulkStarSignIn_def,
      bulkKoszulSign_sorted_aux theta m _ (by simp), Int.cast_one]
  rw [bulkStarFamily_def, finsum_eq_sum_of_support_subset _
    (s := (v (l-a) m).support.image idx) ?_, Finset.sum_image hi.injOn]
  · have he : (exponent 0, (0 : J →₀ ℕ)) + (l-a,m) + (a,0) + 0 = (l,m) := by
      ext <;> simp [hex]
    simp only [idx, List.sum_nil, he, map_zero, Multiset.sort_zero, List.length_nil,
      and_self, ite_true, hch, hsign, List.zip_nil_left, List.map_nil, List.prod_nil,
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      hp, smul_eq_mul, one_mul, mul_one]
    rw [← Finset.smul_sum, ← Polynomial.as_sum_support]
  · rintro ⟨d,ψ,φ,W,P,i,n⟩ hn
    simp only [Function.mem_support] at hn
    split at hn
    · rename_i h
      by_cases hf : φ.1 = a ∧ φ.2 = 0
      · have he : φ = (a,0) := Prod.ext hf.1 hf.2
        subst φ
        by_cases hiu : i = u
        · subst i
          rw [hp] at hn
          by_cases h0 : d = 0 ∧ P = 0
          swap
          · simp [h0] at hn
          rw [if_pos h0] at hn
          obtain ⟨rfl,rfl⟩ := h0
          have hw : W = [] := List.length_eq_zero_iff.mp (by simpa using h.2.symm)
          subst W
          have he : ψ = (l-a,m) := by
            have hh := h.1
            rw [hex, show ((0 : L),(0 : J →₀ ℕ)) = 0 from rfl, zero_add,
              List.sum_nil, add_zero] at hh
            exact Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst hh : ψ.1 + a = l))
              (by simpa using congrArg Prod.snd hh)
          subst ψ
          refine Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr ?_, rfl⟩
          intro hzero
          simp [hzero] at hn
        · simp [Module.Basis.repr_self, Finsupp.single_apply, hiu, Ne.symm hiu] at hn
      · simp [hf] at hn
    · exact (hn rfl).elim
end HodgeAtoms
