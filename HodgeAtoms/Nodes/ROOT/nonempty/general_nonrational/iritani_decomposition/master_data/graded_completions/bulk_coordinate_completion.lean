module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration_public.bulkCoordinateIdealFiltration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products_public.quotient_components_and_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.Algebra.Category.AlgCat.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

/-- The graded completion of the countable bulk-coordinate superalgebra over a commutative ring.

The polynomial superalgebra is the existing `TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))`, with
bidegree `(2 - d_a, d_a mod 2)` on `b_a` and Koszul multiplication. Inside the body we
record that its existing bidegree components form a graded supercommutative algebra in
which the scalars `R` lie in bidegree `(0, 0)` (degree zero, even parity), and that the
generators `b_a = X_a ⊗ 1` (even `d_a`) and `b_a = 1 ⊗ ι(e_a)` (odd `d_a`) are homogeneous.
The ideals `J_n = (b_1^n, …, b_n^n, b_(n+1), …)` are the existing
`bulkCoordinateIdealFiltration`; the index `n : ℕ` below stands for `J_(n+1)`. Forgetting
parity, `G w = ⨆ p, homogeneousComponent d (w, p)` is the integer grading. The quotient
data come from `quotient_components_and_products`, and the result is the existing
`degreewiseBulkCoordinateCompletion`: the direct sum over `w` of the inverse limits of
`G w / (J_(n+1) ∩ G w)`, so every element has finite homogeneous support. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion"]
noncomputable def bulkCoordinateCompletion (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) : AlgCat R := by
  classical
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let B : Module.Basis ((E →₀ ℕ) × Finset O) R (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
    (MvPolynomial.basisMonomials E R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  let H := CountableSuperPolynomialAlgebra.homogeneousComponent R d
  let deg := CountableSuperPolynomialAlgebra.monomialBidegree d
  have hH : ∀ w, H w = Submodule.span R (B '' {m | deg m = w}) := fun _ => rfl
  -- Partitioning the monomial basis by a weight gives an internal direct sum.
  have partition : ∀ {Γ : Type} [DecidableEq Γ] (weight : (E →₀ ℕ) × Finset O → Γ),
      DirectSum.IsInternal (fun w => Submodule.span R (B '' {i | weight i = w})) := by
    intro Γ _ weight
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro w
      have hd : Disjoint {i | weight i = w} {i | weight i ≠ w} :=
        Set.disjoint_left.mpr fun i hi hn => hn hi
      apply (B.linearIndependent.disjoint_span_image hd).mono_right
      refine iSup_le fun v => iSup_le fun hv => ?_
      apply Submodule.span_mono
      apply Set.image_mono
      intro i hi
      change weight i ≠ w
      change weight i = v at hi
      exact hi ▸ hv
    · apply le_antisymm le_top
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (le_iSup (fun w => Submodule.span R (B '' {i | weight i = w}))
        (weight i)) (Submodule.subset_span ⟨i, rfl, rfl⟩)
  have hInt : DirectSum.IsInternal H := partition deg
  -- The empty monomial is the unit.
  have hB1 : B (0, ∅) = 1 := by
    simp [B, MvPolynomial.coe_basisMonomials, ExteriorAlgebra.basis_apply,
      ExteriorAlgebra.ιMulti_family, Algebra.TensorProduct.one_def]
    congr 1
  have hone : (1 : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) ∈ H (0, 0) := by
    rw [← hB1]
    exact Submodule.subset_span ⟨(0, ∅), by simp [CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩
  -- Bidegrees add on monomials with disjoint odd parts.
  have deg_add : ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      deg (m.1 + n.1, m.2 ∪ n.2) = deg m + deg n := by
    intro m n h
    apply Prod.ext
    · simp only [deg, CountableSuperPolynomialAlgebra.monomialBidegree, Prod.fst_add]
      rw [Finsupp.sum_add_index', Finset.sum_union h]
      · abel
      · intro a; simp
      · intro a b c; simp [Nat.cast_add, add_mul]
    · simp [deg, CountableSuperPolynomialAlgebra.monomialBidegree,
        Finset.card_union_of_disjoint h]
  have mul_disjoint : ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      ∃ c : ℤˣ, B m * B n = c • B (m.1 + n.1, m.2 ∪ n.2) := by
    intro m n h
    let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
    let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
    have hd : Disjoint s.val t.val := h
    refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
    simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
      MvPolynomial.coe_basisMonomials]
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [ExteriorAlgebra.basis_mul_of_disjoint (Finsupp.basisSingleOne (R := R)) s t hd]
    rw [TensorProduct.tmul_smul]
    congr 2
    congr 1
    exact Finset.disjUnion_eq_union m.2 n.2 h
  have mul_nondisjoint : ∀ m n : (E →₀ ℕ) × Finset O, ¬Disjoint m.2 n.2 →
      B m * B n = 0 := by
    intro m n h
    let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
    let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
    simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul]
    rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := R)) s t h]
    simp only [TensorProduct.tmul_zero]
  -- Bidegrees add under the actual product.
  have hmul2 : ∀ {i j : ℤ × ZMod 2} {x y : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))},
      x ∈ H i → y ∈ H j → x * y ∈ H (i + j) := by
    intro i j x y hx hy
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b ∈ H (i + j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      by_cases h : Disjoint m.2 n.2
      · obtain ⟨c, hc⟩ := mul_disjoint m n h
        rw [hc]
        apply (H (i + j)).smul_of_tower_mem c
        exact Submodule.subset_span ⟨(m.1 + n.1, m.2 ∪ n.2),
          (deg_add m n h).trans (congrArg₂ (· + ·) hm hn), rfl⟩
      · rw [mul_nondisjoint m n h]
        exact (H (i + j)).zero_mem
    · intro a _; rw [zero_mul]; exact (H (i + j)).zero_mem
    · intro a _; rw [mul_zero]; exact (H (i + j)).zero_mem
    · intro a b c _ _ _ ha hb
      rw [add_mul]; exact (H (i + j)).add_mem ha hb
    · intro a b c _ _ _ hb hc
      rw [mul_add]; exact (H (i + j)).add_mem hb hc
    · intro r a b _ _ h
      rw [smul_mul_assoc]; exact (H (i + j)).smul_mem r h
    · intro r a b _ _ h
      rw [mul_smul_comm]; exact (H (i + j)).smul_mem r h
  letI gr2 : GradedRing H :=
    { hInt.chooseDecomposition with
      one_mem := hone
      mul_mem := fun {_ _} {_ _} hx hy => hmul2 hx hy }
  -- Koszul sign on monomials.
  have mul_comm_basis : ∀ m n : (E →₀ ℕ) × Finset O,
      B m * B n = ((-1 : ℤˣ) ^ (n.2.card * m.2.card)) • (B n * B m) := by
    intro m n
    simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
    rw [TensorProduct.tmul_smul]
    congr 2
    exact mul_comm _ _
  have koszul_sign : ∀ (a : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) (m n : ℕ),
      ((-1 : ℤˣ) ^ (n * m)) • a =
        if (m : ZMod 2) = 1 ∧ (n : ZMod 2) = 1 then -a else a := by
    intro a m n
    simp only [ZMod.natCast_eq_one_iff_odd]
    by_cases hm : Odd m
    · by_cases hn : Odd n
      · rw [ite_eq_left ⟨hm, hn⟩, (hn.mul hm).neg_one_pow]
        simp
      · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hn).mul_right m).neg_one_pow]
        simp
    · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hm).mul_left n).neg_one_pow]
      simp
  have supercomm : ∀ {i j : ℤ × ZMod 2} {x y : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))},
      x ∈ H i → y ∈ H j → x * y = if i.2 = 1 ∧ j.2 = 1 then -(y * x) else y * x := by
    intro i j x y hx hy
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b = if i.2 = 1 ∧ j.2 = 1 then -(b * a) else b * a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      rw [mul_comm_basis, koszul_sign]
      have hi : (m.2.card : ZMod 2) = i.2 := congrArg Prod.snd hm
      have hj : (n.2.card : ZMod 2) = j.2 := congrArg Prod.snd hn
      rw [hi, hj]
    · intro a _; simp
    · intro a _; simp
    · intro a b c _ _ _ ha hb
      split_ifs at ha hb ⊢ <;> simp only [add_mul, mul_add, ha, hb, neg_add]
    · intro a b c _ _ _ hb hc
      split_ifs at hb hc ⊢ <;> simp only [add_mul, mul_add, hb, hc, neg_add]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
  haveI : SupercommutativeAlgebra (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) H :=
    { toSupercommutativeRing := {
        grading := fun i => (H i).toAddSubgroup
        graded := {
          toGradedMonoid := {
            one_mem := by simpa using (SetLike.GradedOne.one_mem (A := H))
            mul_mem := by
              intro i j x y hx hy
              simpa using (SetLike.GradedMul.mul_mem (A := H) hx hy)
          }
          toDecomposition := {
            decompose' := DirectSum.decompose H
            left_inv := (DirectSum.decompose H).left_inv
            right_inv := (DirectSum.decompose H).right_inv
          }
        }
        supercomm := by
          intro i j x y hx hy
          exact supercomm hx hy
      }
      grading_eq_ringGrading := fun i => rfl
      algebraMap_mem_zero := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (H (0, 0)).smul_mem c hone }
  -- Transport the existing integer-weight generator into the raw natural-parity
  -- tensor carrier used by this completion.
  let D : Type := {a : ℕ // 0 < a}
  let EI : Type := {a : D // Even ((d a : ℤ))}
  let OI : Type := {a : D // Odd ((d a : ℤ))}
  let eE : EI ≃ E := (Equiv.refl D).subtypeEquiv (fun a => Int.even_natCast (d a))
  let eO : OI ≃ O := (Equiv.refl D).subtypeEquiv (fun a => Int.odd_natCast (d a))
  let fe : (OI →₀ R) ≃ₗ[R] (O →₀ R) := Finsupp.domLCongr eO
  let pe : MvPolynomial EI R ≃ₐ[R] MvPolynomial E R := MvPolynomial.renameEquiv R eE
  let xe : ExteriorAlgebra R (OI →₀ R) ≃ₐ[R] ExteriorAlgebra R (O →₀ R) :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map fe.toLinearMap)
      (ExteriorAlgebra.map fe.symm.toLinearMap) (by
        ext x
        simp [fe]) (by
        ext x
        simp [fe])
  let transport : TensorProduct R (MvPolynomial EI R) (ExteriorAlgebra R (OI →₀ R)) ≃ₐ[R]
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) :=
    Algebra.TensorProduct.congr pe xe
  -- The bulk coordinates `b_a` are the existing quantum bulkGenerator, transported across parity.
  let b : ℕ+ → TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) := fun a =>
    transport (HodgeAtoms.bulkGenerator R (fun i : D => (d i : ℤ)) (a : D))
  have hb_mem : ∀ a : ℕ+, b a ∈ H (2 - (d a : ℤ), (d a : ZMod 2)) := by
    intro a
    by_cases h : Even (d a)
    · have hw : deg (Finsupp.single ⟨a, h⟩ 1, ∅) = (2 - (d a : ℤ), (d a : ZMod 2)) := by
        simp [deg, CountableSuperPolynomialAlgebra.monomialBidegree, h.natCast_zmod_two]
      have hZ : Even ((d a : ℤ)) := (Int.even_natCast (d a)).2 h
      have hsubE : eE ⟨(a : D), hZ⟩ = (⟨a, h⟩ : E) := by
        apply Subtype.ext
        rfl
      have hB : B (Finsupp.single ⟨a, h⟩ 1, ∅) = b a := by
        calc
          B (Finsupp.single ⟨a, h⟩ 1, ∅) = MvPolynomial.X ⟨a, h⟩ ⊗ₜ[R] 1 := by
            simp [B, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
              ExteriorAlgebra.basis_apply]
            rfl
          _ = b a := by
            simp [b, transport, Algebra.TensorProduct.congr_apply,
              Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator, h,
              pe, MvPolynomial.renameEquiv_apply, hsubE]
      rw [← hB]
      exact Submodule.subset_span ⟨_, hw, rfl⟩
    · have ho : Odd (d a) := Nat.not_even_iff_odd.mp h
      have hw : deg (0, {⟨a, ho⟩}) = (2 - (d a : ℤ), (d a : ZMod 2)) := by
        simp [deg, CountableSuperPolynomialAlgebra.monomialBidegree, ho.natCast_zmod_two]
      have hZ : Odd ((d a : ℤ)) := (Int.odd_natCast (d a)).2 ho
      have hsubO : eO ⟨(a : D), hZ⟩ = (⟨a, ho⟩ : O) := by
        apply Subtype.ext
        rfl
      have hB : B (0, {⟨a, ho⟩}) = b a := by
        calc
          B (0, {⟨a, ho⟩}) = 1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single ⟨a, ho⟩ 1) := by
            simp [B, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
            rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_singleton _)]
            simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
              ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
            congr 1
            have ha : (Set.powersetCard.ofFinEmbEquiv.symm
                (Set.powersetCard.ofCard (Finset.card_singleton (⟨a, ho⟩ : O)))) 0 =
                  (⟨a, ho⟩ : O) := by
              apply Finset.mem_singleton.mp
              exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
                (Set.powersetCard.ofCard (Finset.card_singleton (⟨a, ho⟩ : O))) _).mp ⟨0, rfl⟩
            simp [ha]
          _ = b a := by
            simp [b, transport, Algebra.TensorProduct.congr_apply,
              Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator, h,
              xe, fe, hsubO]
      rw [← hB]
      exact Submodule.subset_span ⟨_, hw, rfl⟩
  let F := bulkCoordinateIdealFiltration H b (fun a => ⟨_, hb_mem a⟩)
  -- Forget parity: the integer grading.
  let G : ℤ → Submodule R (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) := fun w => ⨆ p : ZMod 2, H (w, p)
  have hG : ∀ w, G w = Submodule.span R (B '' {m | (deg m).1 = w}) := by
    intro w
    simp only [G, hH, Submodule.iSup_span]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, m, hm, rfl⟩
      exact ⟨m, congrArg Prod.fst hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(deg m).2, m, Prod.ext hm rfl, rfl⟩
  have hIntG : DirectSum.IsInternal G := by
    have h : G = fun w => Submodule.span R (B '' {m | (deg m).1 = w}) := funext hG
    rw [h]
    exact partition (fun m => (deg m).1)
  have honeG : (1 : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) ∈ G 0 :=
    (le_iSup (fun p => H (0, p)) 0) hone
  have hmulG : ∀ u v (x : G u) (y : G v),
      (x : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) * y ∈ G (u + v) := by
    intro u v x y
    refine Submodule.iSup_induction (fun p => H (u, p))
      (motive := fun a : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) =>
        a * (y : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) ∈ G (u + v)) x.property ?_ ?_ ?_
    · intro p a ha
      refine Submodule.iSup_induction (fun q => H (v, q))
        (motive := fun c : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) => a * c ∈ G (u + v))
        y.property ?_ ?_ ?_
      · intro q c hc
        exact (le_iSup (fun r => H (u + v, r)) (p + q))
          (hmul2 (i := (u, p)) (j := (v, q)) ha hc)
      · rw [mul_zero]; exact (G (u + v)).zero_mem
      · intro c c' hc hc'
        rw [mul_add]; exact (G (u + v)).add_mem hc hc'
    · rw [zero_mul]; exact (G (u + v)).zero_mem
    · intro a a' ha ha'
      rw [add_mul]; exact (G (u + v)).add_mem ha ha'
  letI grG : GradedRing G :=
    { hIntG.chooseDecomposition with
      one_mem := honeG
      mul_mem := fun {u v} {x y} hx hy => hmulG u v ⟨x, hx⟩ ⟨y, hy⟩ }
  -- `J n` is `J_(n+1)` of the existing filtration.
  let J : ℕ → Ideal (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
    fun n => (F.val ⟨n + 1, Nat.zero_lt_succ n⟩).val
  have descending : ∀ n, J (n + 1) ≤ J n := fun n => F.property ⟨n + 1, Nat.zero_lt_succ n⟩
  have twoSided : ∀ n, (J n).IsTwoSided :=
    fun n => (F.val ⟨n + 1, Nat.zero_lt_succ n⟩).property.2
  have hJG : ∀ n, Ideal.IsHomogeneous G (J n) := by
    intro n
    change Ideal.IsHomogeneous G
      (Ideal.span {x | (∃ i : {a : ℕ+ // a ≤ ⟨n + 1, Nat.zero_lt_succ n⟩},
          b i.1 ^ (n + 1) = x) ∨
        ∃ a : {a : ℕ+ // ⟨n + 1, Nat.zero_lt_succ n⟩ < a}, b a.1 = x})
    have hg : ∀ a : ℕ+, SetLike.IsHomogeneousElem G (b a) := fun a =>
      ⟨2 - (d a : ℤ), (le_iSup (fun p => H (2 - (d a : ℤ), p)) (d a : ZMod 2)) (hb_mem a)⟩
    apply Ideal.homogeneous_span
    intro x hx
    rcases hx with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · have hpow : ∀ k : ℕ, SetLike.IsHomogeneousElem G (b i.1 ^ k) := by
        intro k
        induction k with
        | zero => simpa using SetLike.isHomogeneousElem_one G
        | succ k ih => simpa only [pow_succ] using ih.mul (hg i.1)
      exact hpow _
    · exact hg a.1
  have homogeneous : ∀ n (x : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))), x ∈ J n → ∀ w,
      (((DirectSum.component R ℤ (fun w => ↥(G w)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hIntG).symm x) : G w) :
          TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) ∈ J n := by
    intro n x hx w
    have hdecomp : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hIntG).symm x =
        DirectSum.decompose G x := by
      apply hIntG.injective
      exact ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hIntG).apply_symm_apply x).trans
        ((DirectSum.decompose G).symm_apply_apply x).symm
    rw [hdecomp]
    exact (Ideal.IsHomogeneous.mem_iff G (hJG n)).mp hx w
  -- The quotient products from the existing provider, then the degreewise completion.
  have hne : Nonempty (QuotientComponentProductData G
      (fun w n => ((J n).restrictScalars R).comap (G w).subtype) J
      (fun a => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (G 0).smul_mem a honeG) hmulG) := by
    obtain ⟨t, pr, sc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
      quotient_components_and_products G hIntG honeG hmulG J descending twoSided homogeneous
    exact ⟨{ internal := hIntG
             one_mem := honeG
             kernel_iff := fun _ _ _ => Iff.rfl
             descending := descending
             twoSided := twoSided
             homogeneous := hJG
             transition := t
             product := pr
             scalar := sc
             transition_mk := h1
             product_mk := h2
             scalar_mk := h3
             product_assoc := h4
             left_unit := h5
             right_unit := h6
             scalar_mul := h7
             scalar_central := h8
             scalar_action_left := h9
             scalar_action_right := h10
             transition_product := h11
             transition_scalar := h12
             transition_comp := h13 }⟩
  exact degreewiseBulkCoordinateCompletion (Classical.choice hne)

end HodgeAtoms
