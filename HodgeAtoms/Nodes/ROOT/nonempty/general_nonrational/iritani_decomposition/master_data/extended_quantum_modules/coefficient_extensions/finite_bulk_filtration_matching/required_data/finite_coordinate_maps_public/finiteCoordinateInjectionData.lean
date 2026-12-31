module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent

public section


/-!
Generic finite-index algebraic prerequisite for the actual `Y`-coordinate leaf.
The source/target below are the existing raw tensor products.  The generic
finite degree labels and injection do not complete the leaf's actual `Y` basis
or its parent degree identification.
-/

namespace HodgeAtoms
namespace FiniteCoordinateMapPrerequisite

/-- The finite-coordinate map into the existing raw countable superalgebra.
It uses `MvPolynomial.rename`, `ExteriorAlgebra.map`, `Finsupp.lmapDomain`,
and `Algebra.TensorProduct.map` directly. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_injection_data"]
noncomputable def finiteCoordinateInjectionData
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (_hj : Function.Injective j)
    (hdeg : ∀ i, d (j i) = e i) :
    TensorProduct ℂ
      (MvPolynomial ({i : Fin n // Even (e i)}) ℂ)
      (ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ)) →ₐ[ℂ]
    TensorProduct ℂ
      (MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ)
      (ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ)) :=
  Algebra.TensorProduct.map
    (MvPolynomial.rename (fun i : {i : Fin n // Even (e i)} =>
      ⟨j i.1, by rw [hdeg i.1]; exact i.2⟩))
    (ExteriorAlgebra.map
      (Finsupp.lmapDomain ℂ ℂ (fun i : {i : Fin n // Odd (e i)} =>
        ⟨j i.1, by rw [hdeg i.1]; exact i.2⟩)))

/-- The retraction sends selected coordinates to their finite coordinate and
all coordinates outside the image of `j` to zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_retraction_data"]
noncomputable def finiteCoordinateRetractionData
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (_hj : Function.Injective j)
    (hdeg : ∀ i, d (j i) = e i) :
    TensorProduct ℂ
      (MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ)
      (ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
    TensorProduct ℂ
      (MvPolynomial ({i : Fin n // Even (e i)}) ℂ)
      (ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ)) := by
  classical
  exact Algebra.TensorProduct.map
    (MvPolynomial.aeval fun a =>
      if h : ∃ i : {i : Fin n // Even (e i)},
          (⟨j i.1, by rw [hdeg i.1]; exact i.2⟩ :
            {a : {k : ℕ // 0 < k} // Even (d a)}) = a then
        MvPolynomial.X (Classical.choose h)
      else 0)
    (ExteriorAlgebra.map
      (Finsupp.linearCombination ℂ (fun a : {a : {k : ℕ // 0 < k} // Odd (d a)} =>
        if h : ∃ i : {i : Fin n // Odd (e i)},
            (⟨j i.1, by rw [hdeg i.1]; exact i.2⟩ :
              {a : {k : ℕ // 0 < k} // Odd (d a)}) = a then
          Finsupp.single (Classical.choose h) (1 : ℂ)
        else 0)))

/-- The native map constructions are inverse on the finite-coordinate image.
This is only the generic algebraic prerequisite; the actual `Y`-basis degree
labels and the final required-data leaf are supplied by their owning source. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_map_faithful"]
theorem finiteCoordinateInjectionData_faithful
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdeg : ∀ i, d (j i) = e i) :
    Function.Injective (finiteCoordinateInjectionData e d j hj hdeg) ∧
    (finiteCoordinateRetractionData e d j hj hdeg).comp
      (finiteCoordinateInjectionData e d j hj hdeg) = AlgHom.id ℂ _ := by
  let evenMap : {i : Fin n // Even (e i)} → {a : {k : ℕ // 0 < k} // Even (d a)} :=
    fun i => ⟨j i.1, by rw [hdeg i.1]; exact i.2⟩
  let oddMap : {i : Fin n // Odd (e i)} → {a : {k : ℕ // 0 < k} // Odd (d a)} :=
    fun i => ⟨j i.1, by rw [hdeg i.1]; exact i.2⟩
  let evenBack : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ →ₐ[ℂ]
      MvPolynomial ({i : Fin n // Even (e i)}) ℂ :=
    MvPolynomial.aeval fun a =>
      if h : ∃ i : {i : Fin n // Even (e i)}, evenMap i = a then
        MvPolynomial.X (Classical.choose h)
      else 0
  let oddBack : ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ) →ₗ[ℂ]
      ({i : Fin n // Odd (e i)} →₀ ℂ) :=
    Finsupp.linearCombination ℂ (fun a =>
      if h : ∃ i : {i : Fin n // Odd (e i)}, oddMap i = a then
        Finsupp.single (Classical.choose h) (1 : ℂ)
      else 0)
  have heven : (evenBack.comp (MvPolynomial.rename evenMap)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have h : ∃ k : {i : Fin n // Even (e i)}, evenMap k = evenMap i := ⟨i, rfl⟩
    have hc : Classical.choose h = i := by
      apply Subtype.ext
      apply hj
      simpa [evenMap] using congrArg Subtype.val (Classical.choose_spec h)
    change MvPolynomial.aeval _ (MvPolynomial.rename evenMap (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    change (if h : ∃ k : {i : Fin n // Even (e i)}, evenMap k = evenMap i then
      MvPolynomial.X (Classical.choose h) else 0) = MvPolynomial.X i
    rw [dite_eq_left (by simp), hc]
  have hlin : oddBack.comp (Finsupp.lmapDomain ℂ ℂ oddMap) = LinearMap.id := by
      rw [Finsupp.linearCombination_comp_lmapDomain]
      apply LinearMap.ext
      intro l
      apply Finsupp.ext
      intro i
      change Finsupp.linearCombination ℂ
        (fun k : {i : Fin n // Odd (e i)} =>
          if h : ∃ a : {i : Fin n // Odd (e i)}, oddMap a = oddMap k then
            Finsupp.single (Classical.choose h) 1 else 0) l i = l i
      have hvec : ∀ k : {i : Fin n // Odd (e i)},
          (if h : ∃ a : {i : Fin n // Odd (e i)}, oddMap a = oddMap k then
            Finsupp.single (Classical.choose h) (1 : ℂ) else 0) =
              Finsupp.single k (1 : ℂ) := by
        intro k
        have h : ∃ a : {i : Fin n // Odd (e i)}, oddMap a = oddMap k := ⟨k, rfl⟩
        have hc : Classical.choose h = k := by
          apply Subtype.ext
          apply hj
          simpa [oddMap] using congrArg Subtype.val (Classical.choose_spec h)
        simp [h, hc]
      have hid : Finsupp.linearCombination ℂ
          (fun i : {i : Fin n // Odd (e i)} => Finsupp.single i 1) = LinearMap.id := by
        apply LinearMap.ext
        intro l
        apply Finsupp.ext
        intro i
        simp [Finsupp.linearCombination_apply]
      have hfamily : (fun k : {i : Fin n // Odd (e i)} =>
          if h : ∃ a : {i : Fin n // Odd (e i)}, oddMap a = oddMap k then
            Finsupp.single (Classical.choose h) (1 : ℂ) else 0) =
          (fun k => Finsupp.single k (1 : ℂ)) := funext hvec
      calc
        (Finsupp.linearCombination ℂ
          (fun k : {i : Fin n // Odd (e i)} =>
            if h : ∃ a : {i : Fin n // Odd (e i)}, oddMap a = oddMap k then
              Finsupp.single (Classical.choose h) (1 : ℂ) else 0) l) i =
            (Finsupp.linearCombination ℂ (fun k : {i : Fin n // Odd (e i)} =>
              Finsupp.single k (1 : ℂ)) l) i := by
                exact congrArg (fun x : ({i : Fin n // Odd (e i)} →₀ ℂ) => x i)
                  (congrArg (fun f : ({i : Fin n // Odd (e i)} →₀ ℂ) →ₗ[ℂ] _ => f l)
                    (congrArg (Finsupp.linearCombination ℂ) hfamily))
        _ = l i := congrArg (fun x : ({i : Fin n // Odd (e i)} →₀ ℂ) => x i)
          (congrArg (fun f : ({i : Fin n // Odd (e i)} →₀ ℂ) →ₗ[ℂ] _ => f l) hid)
  have hodd : (ExteriorAlgebra.map oddBack).comp
      (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ oddMap)) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change ExteriorAlgebra.map oddBack
      (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ oddMap) (ExteriorAlgebra.ι ℂ x)) =
      ExteriorAlgebra.ι ℂ x
    rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι ℂ) <| by
      simpa using congrArg (fun f : _ →ₗ[ℂ] _ => f x) hlin
  have hcomp : (finiteCoordinateRetractionData e d j hj hdeg).comp
      (finiteCoordinateInjectionData e d j hj hdeg) = AlgHom.id ℂ _ := by
    change (Algebra.TensorProduct.map evenBack (ExteriorAlgebra.map oddBack)).comp
      (Algebra.TensorProduct.map (MvPolynomial.rename evenMap)
        (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ oddMap))) = _
    rw [← Algebra.TensorProduct.map_comp, heven, hodd, Algebra.TensorProduct.map_id]
  constructor
  · intro x y hxy
    have hx : (finiteCoordinateRetractionData e d j hj hdeg)
        (finiteCoordinateInjectionData e d j hj hdeg x) = x := by
      simpa [AlgHom.comp_apply] using congrArg (fun f : _ →ₐ[ℂ] _ => f x) hcomp
    have hy : (finiteCoordinateRetractionData e d j hj hdeg)
        (finiteCoordinateInjectionData e d j hj hdeg y) = y := by
      simpa [AlgHom.comp_apply] using congrArg (fun f : _ →ₐ[ℂ] _ => f y) hcomp
    calc
      x = finiteCoordinateRetractionData e d j hj hdeg
          (finiteCoordinateInjectionData e d j hj hdeg x) := hx.symm
      _ = finiteCoordinateRetractionData e d j hj hdeg
          (finiteCoordinateInjectionData e d j hj hdeg y) := congrArg _ hxy
      _ = y := hy
  · exact hcomp


/-- The native finite-index and countable homogeneous-component submodules use
the same existing `monomialBidegree` / `homogeneousComponent` declarations.
The injection carries every element of a full `(ℤ, ZMod 2)` component into
the component with the same integer degree and parity. -/
private theorem polynomial_monomial_image
    {E F : Type*} (u : E → ℤ) (v : F → ℤ)
    (φ : MvPolynomial E ℂ →ₐ[ℂ] MvPolynomial F ℂ)
    (hφ : ∀ a, φ (MvPolynomial.X a) = 0 ∨
      ∃ b, φ (MvPolynomial.X a) = MvPolynomial.X b ∧ v b = u a)
    (p : E →₀ ℕ) :
    φ (MvPolynomial.monomial p 1) = 0 ∨
      ∃ q, φ (MvPolynomial.monomial p 1) = MvPolynomial.monomial q 1 ∧
        q.sum (fun a k => (k : ℤ) * v a) = p.sum (fun a k => (k : ℤ) * u a) := by
  classical
  induction p using Finsupp.induction with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | @single_add a k p ha hk ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
    rcases hφ a with hzero | ⟨b, hb, hweight⟩
    · exact Or.inl (by simp [hzero, hk])
    · rw [hb]
      rcases ih with hzero | ⟨q, hq, hsum⟩
      · exact Or.inl (by simp [hzero])
      · refine Or.inr ⟨Finsupp.single b k + q, ?_, ?_⟩
        · rw [hq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            one_mul]
        · rw [Finsupp.sum_add_index' (fun a => by simp)
            (fun a m n => by simp [Nat.cast_add, add_mul]),
            Finsupp.sum_add_index' (fun a => by simp)
              (fun a m n => by simp [Nat.cast_add, add_mul])]
          simp [hweight, hsum]

private theorem wedge_image
    {O : Type*} [LinearOrder O] (v : O → ℤ) {k : ℕ}
    (z : Fin k → (O →₀ ℂ)) (u : Fin k → ℤ)
    (hz : ∀ i, z i = 0 ∨ ∃ a, z i = Finsupp.single a 1 ∧ v a = u i) :
    ExteriorAlgebra.ιMulti ℂ k z = 0 ∨
      ∃ (t : Finset O) (c : ℂ),
        ExteriorAlgebra.ιMulti ℂ k z = c •
          (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra t ∧
        t.sum v = ∑ i, u i ∧ t.card = k := by
  classical
  by_cases hzero : ∃ i, z i = 0
  · obtain ⟨i, hi⟩ := hzero
    exact Or.inl ((ExteriorAlgebra.ιMulti ℂ k).map_coord_zero i hi)
  have hchoose : ∀ i, ∃ a, z i = Finsupp.single a 1 ∧ v a = u i := by
    intro i
    exact (hz i).resolve_left (fun h => hzero ⟨i, h⟩)
  choose α hα hw using hchoose
  have hzα : z = (fun a => Finsupp.single a (1 : ℂ)) ∘ α := funext hα
  rw [hzα]
  by_cases hinj : Function.Injective α
  swap
  · exact Or.inl ((ExteriorAlgebra.ιMulti ℂ k).map_eq_zero_of_not_injective _
      (fun h => hinj (Function.Injective.of_comp h)))
  let t := Finset.image α Finset.univ
  have ht : t.card = k := (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin k)
  let σ : Equiv.Perm (Fin k) := (Finset.orderIsoOfFin t ht).toEquiv.trans
    ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective α hinj).symm)
  have hsorted : ExteriorAlgebra.ιMulti ℂ k
      (((fun a => Finsupp.single a (1 : ℂ)) ∘ α) ∘ σ) =
      (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra t := by
    rw [ExteriorAlgebra.basis_apply_ofCard _ ht, ExteriorAlgebra.ιMulti_family,
      Function.comp_assoc]
    congr 1
    ext i
    simp [σ, Equiv.apply_ofInjective_symm]
    rfl
  refine Or.inr ⟨t, ((σ.sign : ℤ) : ℂ), ?_, ?_, ht⟩
  · have h := (ExteriorAlgebra.ιMulti ℂ k).map_congr_perm σ
      (v := (fun a => Finsupp.single a (1 : ℂ)) ∘ α)
    rw [hsorted] at h
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using h
  · dsimp [t]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl (fun i _ => hw i)

private theorem tensor_components_preserved
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (e : I → ℕ) (d : J → ℕ)
    (φ : MvPolynomial {a : I // Even (e a)} ℂ →ₐ[ℂ]
      MvPolynomial {a : J // Even (d a)} ℂ)
    (ψ : ({a : I // Odd (e a)} →₀ ℂ) →ₗ[ℂ] ({a : J // Odd (d a)} →₀ ℂ))
    (hφ : ∀ a, φ (MvPolynomial.X a) = 0 ∨ ∃ b,
      φ (MvPolynomial.X a) = MvPolynomial.X b ∧
        (2 - (d b.1 : ℤ)) = (2 - (e a.1 : ℤ)))
    (hψ : ∀ a, ψ (Finsupp.single a 1) = 0 ∨ ∃ b,
      ψ (Finsupp.single a 1) = Finsupp.single b 1 ∧
        (2 - (d b.1 : ℤ)) = (2 - (e a.1 : ℤ)))
    (w : ℤ × ZMod 2) (x)
    (hx : x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ e w) :
    Algebra.TensorProduct.map φ (ExteriorAlgebra.map ψ) x ∈
      CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w := by
  classical
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨p, s⟩, hdegree, rfl⟩ := hy
    simp only [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
      Algebra.TensorProduct.map_tmul]
    rcases polynomial_monomial_image
        (fun a => 2 - (e a.1 : ℤ)) (fun b => 2 - (d b.1 : ℤ)) φ hφ p with
      hzero | ⟨q, hq, hqweight⟩
    · simp only [hzero, TensorProduct.zero_tmul, Submodule.zero_mem]
    · rw [hq, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
        ExteriorAlgebra.map_apply_ιMulti]
      let α := Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (s := s) rfl)
      have hz : ∀ i : Fin s.card,
          (ψ ∘ ((Finsupp.basisSingleOne (R := ℂ) (ι := {a : I // Odd (e a)})) ∘ α)) i = 0 ∨
          ∃ b, (ψ ∘ ((Finsupp.basisSingleOne (R := ℂ) (ι := {a : I // Odd (e a)})) ∘ α)) i =
            Finsupp.single b 1 ∧ (2 - (d b.1 : ℤ)) = (2 - (e (α i).1 : ℤ)) := by
        intro i
        exact hψ (α i)
      rcases wedge_image (fun b : {a : J // Odd (d a)} => 2 - (d b.1 : ℤ)) _
          (fun i : Fin s.card => 2 - (e (α i).1 : ℤ)) hz with
        hzero | ⟨t, c, ht, htweight, htcard⟩
      · change TensorProduct.tmul ℂ (MvPolynomial.monomial q 1)
          (ExteriorAlgebra.ιMulti ℂ s.card
            (ψ ∘ ((Finsupp.basisSingleOne (R := ℂ) (ι := {a : I // Odd (e a)})) ∘ α))) ∈ _
        rw [hzero, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · rw [ht, TensorProduct.tmul_smul]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨(q, t), ?_, ?_⟩
        · have hsum : (∑ i : Fin s.card, (2 - (e (α i).1 : ℤ))) =
              s.sum (fun a => 2 - (e a.1 : ℤ)) := by
            apply Finset.sum_bij (fun i _ => α i)
            · intro i hi
              exact s.orderEmbOfFin_mem rfl i
            · intro a ha b hb hab
              exact α.injective hab
            · intro a ha
              obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
                (Set.powersetCard.ofCard (s := s) rfl) a).mpr ha
              exact ⟨i, Finset.mem_univ i, hi⟩
            · intro i hi
              rfl
          change CountableSuperPolynomialAlgebra.monomialBidegree d (q, t) = w
          change CountableSuperPolynomialAlgebra.monomialBidegree e (p, s) = w at hdegree
          rw [CountableSuperPolynomialAlgebra.monomialBidegree, hqweight,
            htweight, hsum, htcard]
          exact hdegree
        · simp only [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
  | zero => simpa only [map_zero] using
      (CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w).zero_mem
  | add y z hy hz ihy ihz =>
    simpa only [map_add] using
      (CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w).add_mem ihy ihz
  | smul c y hy ih =>
    simpa only [map_smul] using
      (CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w).smul_mem c ih


@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_injection_homogeneous_component_preservation"]
theorem finiteCoordinateInjectionData_homogeneousComponent_preservation
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (_hj : Function.Injective j)
    (hdeg : ∀ i, d (j i) = e i) :
    ∀ w : ℤ × ZMod 2, ∀ x,
      x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ e w →
      finiteCoordinateInjectionData e d j _hj hdeg x ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w := by
  intro w x hx
  unfold finiteCoordinateInjectionData
  apply tensor_components_preserved e d _ _ ?_ ?_ w x hx
  · intro a
    refine Or.inr ⟨⟨j a.1, by rw [hdeg a.1]; exact a.2⟩, ?_, ?_⟩
    · exact MvPolynomial.rename_X _ _
    · simp [hdeg]
  · intro a
    refine Or.inr ⟨⟨j a.1, by rw [hdeg a.1]; exact a.2⟩, ?_, ?_⟩
    · simp [Finsupp.lmapDomain_apply]
    · simp [hdeg]

/-- The zero-extension retraction preserves the same integer degree and
superparity components on arbitrary homogeneous elements. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_retraction_homogeneous_component_preservation"]
theorem finiteCoordinateRetractionData_homogeneousComponent_preservation
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (_hj : Function.Injective j)
    (hdeg : ∀ i, d (j i) = e i) :
    ∀ w : ℤ × ZMod 2, ∀ x,
      x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w →
      finiteCoordinateRetractionData e d j _hj hdeg x ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ e w := by
  classical
  intro w x hx
  unfold finiteCoordinateRetractionData
  apply tensor_components_preserved d e _ _ ?_ ?_ w x hx
  · intro a
    rw [MvPolynomial.aeval_X]
    split_ifs with ha
    · refine Or.inr ⟨Classical.choose ha, rfl, ?_⟩
      have hc := congrArg (fun a => d a.1) (Classical.choose_spec ha)
      simpa only [hdeg] using congrArg (fun k : ℕ => (2 : ℤ) - k) hc
    · exact Or.inl rfl
  · intro a
    rw [Finsupp.linearCombination_single, one_smul]
    split_ifs with ha
    · refine Or.inr ⟨Classical.choose ha, rfl, ?_⟩
      have hc := congrArg (fun a => d a.1) (Classical.choose_spec ha)
      simpa only [hdeg] using congrArg (fun k : ℕ => (2 : ℤ) - k) hc
    · exact Or.inl rfl

end FiniteCoordinateMapPrerequisite
end HodgeAtoms


namespace HodgeAtoms
namespace FiniteCoordinateMapPrerequisite
/--
The native polynomial generator is sent to its selected degree-matched coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.finite_coordinate_injection_even_generator_image"]
theorem finiteCoordinateInjectionData_even_generator_image
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (i : {i : Fin n // Even (e i)}) :
    finiteCoordinateInjectionData e d j hj hdegree
      ((MvPolynomial.X i) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ))) =
      (MvPolynomial.X
        (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
          {a : {k : ℕ // 0 < k} // Even (d a)})) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ)) := by
  simp [finiteCoordinateInjectionData, Algebra.TensorProduct.map_tmul,
    MvPolynomial.rename_X]

/--
The native exterior generator is sent to its selected degree-matched coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.finite_coordinate_injection_odd_generator_image"]
theorem finiteCoordinateInjectionData_odd_generator_image
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (i : {i : Fin n // Odd (e i)}) :
    finiteCoordinateInjectionData e d j hj hdegree
      ((1 : MvPolynomial ({i : Fin n // Even (e i)}) ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ))) =
      (1 : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single
          (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
            {a : {k : ℕ // 0 < k} // Odd (d a)}) (1 : ℂ)) := by
  simp [finiteCoordinateInjectionData, Algebra.TensorProduct.map_tmul,
    ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply]

/--
The retraction returns selected polynomial coordinates and kills coordinates
outside the image of the degree-matched injection. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.finite_coordinate_retraction_even_generator_image"]
theorem finiteCoordinateRetractionData_even_generator_image
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i) :
    (∀ i : {i : Fin n // Even (e i)},
      finiteCoordinateRetractionData e d j hj hdegree
        ((MvPolynomial.X
          (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
            {a : {k : ℕ // 0 < k} // Even (d a)})) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ))) =
      (MvPolynomial.X i) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ))) ∧
    (∀ a : {a : {k : ℕ // 0 < k} // Even (d a)},
      (∀ i : {i : Fin n // Even (e i)},
        (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
          {a : {k : ℕ // 0 < k} // Even (d a)}) ≠ a) →
      finiteCoordinateRetractionData e d j hj hdegree
        ((MvPolynomial.X a) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ))) = 0) := by
  classical
  constructor
  · intro i
    let x : TensorProduct ℂ
        (MvPolynomial ({i : Fin n // Even (e i)}) ℂ)
        (ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ)) :=
      (MvPolynomial.X i) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ))
    have hleft := (finiteCoordinateInjectionData_faithful e d j hj hdegree).2
    have hqx : finiteCoordinateRetractionData e d j hj hdegree
        (finiteCoordinateInjectionData e d j hj hdegree x) = x := by
      simpa [AlgHom.comp_apply] using
        congrArg (fun f : _ →ₐ[ℂ] _ => f x) hleft
    have hinj : finiteCoordinateInjectionData e d j hj hdegree x =
        (MvPolynomial.X
          (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
            {a : {k : ℕ // 0 < k} // Even (d a)})) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ)) := by
      simpa only [x] using finiteCoordinateInjectionData_even_generator_image
        e d j hj hdegree i
    rw [← hinj]
    exact hqx
  · intro a hout
    change Algebra.TensorProduct.map
        (MvPolynomial.aeval fun a =>
          if h : ∃ i : {i : Fin n // Even (e i)},
              (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
                {a : {k : ℕ // 0 < k} // Even (d a)}) = a then
            MvPolynomial.X (Classical.choose h) else 0)
        (ExteriorAlgebra.map
          (Finsupp.linearCombination ℂ (fun a : {a : {k : ℕ // 0 < k} // Odd (d a)} =>
            if h : ∃ i : {i : Fin n // Odd (e i)},
                (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
                  {a : {k : ℕ // 0 < k} // Odd (d a)}) = a then
              Finsupp.single (Classical.choose h) (1 : ℂ) else 0)))
        ((MvPolynomial.X a) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ))) = 0
    simp only [Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact False.elim (hout i hi)
    · simp

/--
The retraction returns selected exterior coordinates and kills coordinates
outside the image of the degree-matched injection. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.finite_coordinate_retraction_odd_generator_image"]
theorem finiteCoordinateRetractionData_odd_generator_image
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i) :
    (∀ i : {i : Fin n // Odd (e i)},
      finiteCoordinateRetractionData e d j hj hdegree
        ((1 : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single
            (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
              {a : {k : ℕ // 0 < k} // Odd (d a)}) (1 : ℂ))) =
      (1 : MvPolynomial ({i : Fin n // Even (e i)}) ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ))) ∧
    (∀ a : {a : {k : ℕ // 0 < k} // Odd (d a)},
      (∀ i : {i : Fin n // Odd (e i)},
        (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
          {a : {k : ℕ // 0 < k} // Odd (d a)}) ≠ a) →
      finiteCoordinateRetractionData e d j hj hdegree
        ((1 : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ))) = 0) := by
  classical
  constructor
  · intro i
    let x : TensorProduct ℂ
        (MvPolynomial ({i : Fin n // Even (e i)}) ℂ)
        (ExteriorAlgebra ℂ ({i : Fin n // Odd (e i)} →₀ ℂ)) :=
      (1 : MvPolynomial ({i : Fin n // Even (e i)}) ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ))
    have hleft := (finiteCoordinateInjectionData_faithful e d j hj hdegree).2
    have hqx : finiteCoordinateRetractionData e d j hj hdegree
        (finiteCoordinateInjectionData e d j hj hdegree x) = x := by
      simpa [AlgHom.comp_apply] using
        congrArg (fun f : _ →ₐ[ℂ] _ => f x) hleft
    have hinj : finiteCoordinateInjectionData e d j hj hdegree x =
        (1 : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single
            (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
              {a : {k : ℕ // 0 < k} // Odd (d a)}) (1 : ℂ)) := by
      simpa only [x] using finiteCoordinateInjectionData_odd_generator_image
        e d j hj hdegree i
    rw [← hinj]
    exact hqx
  · intro a hout
    change Algebra.TensorProduct.map
        (MvPolynomial.aeval fun a =>
          if h : ∃ i : {i : Fin n // Even (e i)},
              (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
                {a : {k : ℕ // 0 < k} // Even (d a)}) = a then
            MvPolynomial.X (Classical.choose h) else 0)
        (ExteriorAlgebra.map
          (Finsupp.linearCombination ℂ (fun a : {a : {k : ℕ // 0 < k} // Odd (d a)} =>
            if h : ∃ i : {i : Fin n // Odd (e i)},
                (⟨j i.1, by rw [hdegree i.1]; exact i.2⟩ :
                  {a : {k : ℕ // 0 < k} // Odd (d a)}) = a then
              Finsupp.single (Classical.choose h) (1 : ℂ) else 0)))
        ((1 : MvPolynomial ({a : {k : ℕ // 0 < k} // Even (d a)}) ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ))) = 0
    simp only [Algebra.TensorProduct.map_tmul, ExteriorAlgebra.map_apply_ι]
    rw [Finsupp.linearCombination_single, one_smul]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact False.elim (hout i hi)
    · simp


end FiniteCoordinateMapPrerequisite
end HodgeAtoms
