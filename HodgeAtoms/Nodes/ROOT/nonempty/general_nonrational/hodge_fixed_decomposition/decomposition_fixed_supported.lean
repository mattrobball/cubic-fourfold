module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsDecompositionIntertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents.api
public import Mathlib.Order.CompletePartialOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_total_preserves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import TauCeti.LinearAlgebra.Projection

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- If a complex-linear map sends each summand `S₁ pq` into `T pq`, maps `f₂ j` send each summand
`S₂ q` into `T (q + shift j)` with both coordinates shifted, the families `S₁`, `S₂`, `T` are
internal direct sums with `S₁` and `S₂` finitely supported, and the combined map
`(a, b) ↦ f₁ a + Σⱼ f₂ j (b j)` is injective, then an element of the diagonal sum of `T` whose
preimage is `(a, b)` has `a` in the diagonal sum of `S₁` and each `b j` in the diagonal sum of
`S₂`. -/
private theorem memDiagonalOfPreservingInjective {E₁ E₂ F : Type*} [AddCommGroup E₁]
    [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup F] [Module ℂ F]
    {S₁ : ℤ × ℤ → Submodule ℂ E₁} {S₂ : ℤ × ℤ → Submodule ℂ E₂} {T : ℤ × ℤ → Submodule ℂ F}
    (hS₁ : DirectSum.IsInternal S₁) (hS₂ : DirectSum.IsInternal S₂) (hT : DirectSum.IsInternal T)
    (hfin₁ : {pq | S₁ pq ≠ ⊥}.Finite) (hfin₂ : {pq | S₂ pq ≠ ⊥}.Finite)
    {m : ℕ} (shift : Fin m → ℤ)
    (f₁ : E₁ →ₗ[ℂ] F) (f₂ : Fin m → E₂ →ₗ[ℂ] F)
    (hf₁ : ∀ pq (t : E₁), t ∈ S₁ pq → f₁ t ∈ T pq)
    (hf₂ : ∀ j q (t : E₂), t ∈ S₂ q → f₂ j t ∈ T (q.1 + shift j, q.2 + shift j))
    (hinj : ∀ (a : E₁) (b : Fin m → E₂), f₁ a + ∑ j, f₂ j (b j) = 0 → a = 0 ∧ ∀ j, b j = 0)
    {a : E₁} {b : Fin m → E₂} {x : F}
    (hdecomp_x : f₁ a + ∑ j, f₂ j (b j) = x)
    (hx : x ∈ ⨆ p : ℤ, T (p, p)) :
    a ∈ ⨆ p : ℤ, S₁ (p, p) ∧ ∀ j, b j ∈ ⨆ p : ℤ, S₂ (p, p) := by
  have sum1 : ∀ y : E₁, ∑ pq ∈ hfin₁.toFinset,
      ((TauCeti.internalProjection hS₁.submodule_iSupIndep hS₁.submodule_iSup_eq_top pq y : E₁)) =
        y := by
    intro y
    have hy : y ∈ ⨆ i, S₁ i := by
      rw [hS₁.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction S₁
      (motive := fun t => ∑ i ∈ hfin₁.toFinset,
        ((TauCeti.internalProjection hS₁.submodule_iSupIndep hS₁.submodule_iSup_eq_top i t : E₁)) =
          t)
      hy ?_ ?_ ?_
    · intro i0 z hz
      by_cases hi : i0 ∈ hfin₁.toFinset
      · rw [Finset.sum_eq_single i0
          (fun i _ hine => by
            have h0 : TauCeti.internalProjection hS₁.submodule_iSupIndep
                hS₁.submodule_iSup_eq_top i z = 0 :=
              TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne _ _ (Ne.symm hine) hz
            rw [h0]
            rfl)
          (fun h => absurd hi h)]
        rw [TauCeti.internalProjection_apply_of_mem _ _ hz]
      · have hbot : S₁ i0 = ⊥ := by
          have hmem : i0 ∉ {i | S₁ i ≠ ⊥} := by
            rwa [Set.Finite.mem_toFinset] at hi
          simpa using hmem
        have hz0 : z = 0 := by
          rw [hbot] at hz
          simpa using hz
        rw [hz0]
        simp
    · simp
    · intro y₁ y₂ h₁ h₂
      simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, h₁, h₂]
  have sum2 : ∀ y : E₂, ∑ pq ∈ hfin₂.toFinset,
      ((TauCeti.internalProjection hS₂.submodule_iSupIndep hS₂.submodule_iSup_eq_top pq y : E₂)) =
        y := by
    intro y
    have hy : y ∈ ⨆ i, S₂ i := by
      rw [hS₂.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction S₂
      (motive := fun t => ∑ i ∈ hfin₂.toFinset,
        ((TauCeti.internalProjection hS₂.submodule_iSupIndep hS₂.submodule_iSup_eq_top i t : E₂)) =
          t)
      hy ?_ ?_ ?_
    · intro i0 z hz
      by_cases hi : i0 ∈ hfin₂.toFinset
      · rw [Finset.sum_eq_single i0
          (fun i _ hine => by
            have h0 : TauCeti.internalProjection hS₂.submodule_iSupIndep
                hS₂.submodule_iSup_eq_top i z = 0 :=
              TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne _ _ (Ne.symm hine) hz
            rw [h0]
            rfl)
          (fun h => absurd hi h)]
        rw [TauCeti.internalProjection_apply_of_mem _ _ hz]
      · have hbot : S₂ i0 = ⊥ := by
          have hmem : i0 ∉ {i | S₂ i ≠ ⊥} := by
            rwa [Set.Finite.mem_toFinset] at hi
          simpa using hmem
        have hz0 : z = 0 := by
          rw [hbot] at hz
          simpa using hz
        rw [hz0]
        simp
    · simp
    · intro y₁ y₂ h₁ h₂
      simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, h₁, h₂]
  have hT0 : ∀ (pq : ℤ × ℤ), pq.1 ≠ pq.2 → ∀ y ∈ ⨆ p : ℤ, T (p, p),
      TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq y = 0 := by
    intro pq hpq y hy
    refine Submodule.iSup_induction (fun p : ℤ => T (p, p))
      (motive := fun t => TauCeti.internalProjection hT.submodule_iSupIndep
        hT.submodule_iSup_eq_top pq t = 0) hy ?_ ?_ ?_
    · intro p z hz
      exact TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne _ _
        (fun h => hpq (by rw [← h])) hz
    · simp
    · intro y₁ y₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  have hprojT_f₁ : ∀ (pq' : ℤ × ℤ) (t : E₁), t ∈ S₁ pq' → ∀ pq,
      ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
        (f₁ t) : F)) = if pq' = pq then f₁ t else 0 := by
    intro pq' t ht pq
    by_cases h : pq' = pq
    · subst h
      rw [if_pos rfl, TauCeti.internalProjection_apply_of_mem _ _ (hf₁ pq' t ht)]
    · rw [if_neg h, TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne _ _ h (hf₁ pq' t ht)]
      rfl
  have hprojT_f₂ : ∀ (j : Fin m) (q : ℤ × ℤ) (t : E₂), t ∈ S₂ q → ∀ pq,
      ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
        (f₂ j t) : F)) =
        if (q.1 + shift j, q.2 + shift j) = pq then f₂ j t else 0 := by
    intro j q t ht pq
    by_cases h : (q.1 + shift j, q.2 + shift j) = pq
    · subst h
      rw [if_pos rfl, TauCeti.internalProjection_apply_of_mem _ _ (hf₂ j q t ht)]
    · rw [if_neg h,
        TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne _ _ h (hf₂ j q t ht)]
      rfl
  have hXterm : ∀ pq : ℤ × ℤ,
      ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
        (f₁ a) : F)) =
        f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
          hS₁.submodule_iSup_eq_top pq a : E₁)) := by
    intro pq
    have step1 : ((TauCeti.internalProjection hT.submodule_iSupIndep
          hT.submodule_iSup_eq_top pq (f₁ a) : F)) =
        ∑ pq' ∈ hfin₁.toFinset,
          ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
            (f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
              hS₁.submodule_iSup_eq_top pq' a : E₁))) : F)) := by
      conv_lhs => rw [← sum1 a]
      simp only [map_sum, Submodule.coe_sum]
    rw [step1]
    have hterm : ∀ pq' ∈ hfin₁.toFinset,
        ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
          (f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
            hS₁.submodule_iSup_eq_top pq' a : E₁))) : F)) =
          if pq' = pq then f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
            hS₁.submodule_iSup_eq_top pq' a : E₁)) else 0 :=
      fun pq' _ => hprojT_f₁ pq' _ (TauCeti.internalProjection hS₁.submodule_iSupIndep
        hS₁.submodule_iSup_eq_top pq' a).2 pq
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hpq : pq ∈ hfin₁.toFinset
    · rw [if_pos hpq]
    · rw [if_neg hpq]
      have hbot : S₁ pq = ⊥ := by
        have hmem : pq ∉ {pq | S₁ pq ≠ ⊥} := by
          rwa [Set.Finite.mem_toFinset] at hpq
        simpa using hmem
      have h0 : ((TauCeti.internalProjection hS₁.submodule_iSupIndep
          hS₁.submodule_iSup_eq_top pq a : E₁)) = 0 := by
        have hmem := (TauCeti.internalProjection hS₁.submodule_iSupIndep
          hS₁.submodule_iSup_eq_top pq a).2
        simpa [hbot] using hmem
      rw [h0, map_zero]
  have hZterm : ∀ (pq : ℤ × ℤ) (j : Fin m),
      ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
        (f₂ j (b j)) : F)) =
        f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
          hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j) : E₂)) := by
    intro pq j
    have step1 : ((TauCeti.internalProjection hT.submodule_iSupIndep
          hT.submodule_iSup_eq_top pq (f₂ j (b j)) : F)) =
        ∑ q ∈ hfin₂.toFinset,
          ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
            (f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
              hS₂.submodule_iSup_eq_top q (b j) : E₂))) : F)) := by
      conv_lhs => rw [← sum2 (b j)]
      simp only [map_sum, Submodule.coe_sum]
    rw [step1]
    have hterm : ∀ q ∈ hfin₂.toFinset,
        ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq
          (f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
            hS₂.submodule_iSup_eq_top q (b j) : E₂))) : F)) =
          if q = (pq.1 - shift j, pq.2 - shift j) then
            f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
              hS₂.submodule_iSup_eq_top q (b j) : E₂)) else 0 := by
      intro q _
      rw [hprojT_f₂ j q _ (TauCeti.internalProjection hS₂.submodule_iSupIndep
        hS₂.submodule_iSup_eq_top q (b j)).2 pq]
      by_cases hq : q = (pq.1 - shift j, pq.2 - shift j)
      · subst hq
        rw [if_pos rfl, if_pos (show
          ((pq.1 - shift j) + shift j, (pq.2 - shift j) + shift j) = pq from by
            apply Prod.ext <;> simp <;> ring)]
      · rw [if_neg hq, if_neg (fun hshift => hq (by
          apply Prod.ext
          · have h1 := congrArg Prod.fst hshift
            simp only at h1
            omega
          · have h2 := congrArg Prod.snd hshift
            simp only at h2
            omega))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hq0 : (pq.1 - shift j, pq.2 - shift j) ∈ hfin₂.toFinset
    · rw [if_pos hq0]
    · rw [if_neg hq0]
      have hbot : S₂ (pq.1 - shift j, pq.2 - shift j) = ⊥ := by
        have hmem : (pq.1 - shift j, pq.2 - shift j) ∉ {q | S₂ q ≠ ⊥} := by
          rwa [Set.Finite.mem_toFinset] at hq0
        simpa using hmem
      have h0 : ((TauCeti.internalProjection hS₂.submodule_iSupIndep
          hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j) : E₂)) = 0 := by
        have hmem := (TauCeti.internalProjection hS₂.submodule_iSupIndep
          hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j)).2
        simpa [hbot] using hmem
      rw [h0, map_zero]
  have hcomp : ∀ pq : ℤ × ℤ,
      ((TauCeti.internalProjection hT.submodule_iSupIndep hT.submodule_iSup_eq_top pq x : F)) =
        f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
          hS₁.submodule_iSup_eq_top pq a : E₁)) +
        ∑ j, f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
          hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j) : E₂)) := by
    intro pq
    rw [← hdecomp_x]
    simp only [map_add, Submodule.coe_add, map_sum, Submodule.coe_sum]
    rw [hXterm pq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact hZterm pq j
  have hTvan : ∀ pq : ℤ × ℤ, pq.1 ≠ pq.2 →
      f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
        hS₁.submodule_iSup_eq_top pq a : E₁)) +
      ∑ j, f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
        hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j) : E₂)) = 0 := by
    intro pq hpq
    have h0 := hT0 pq hpq x hx
    calc f₁ ((TauCeti.internalProjection hS₁.submodule_iSupIndep
          hS₁.submodule_iSup_eq_top pq a : E₁)) +
        ∑ j, f₂ j ((TauCeti.internalProjection hS₂.submodule_iSupIndep
          hS₂.submodule_iSup_eq_top (pq.1 - shift j, pq.2 - shift j) (b j) : E₂))
        = ((TauCeti.internalProjection hT.submodule_iSupIndep
            hT.submodule_iSup_eq_top pq x : F)) := (hcomp pq).symm
      _ = 0 := by simp [h0]
  have hvan₁ : ∀ pq : ℤ × ℤ, pq.1 ≠ pq.2 →
      TauCeti.internalProjection hS₁.submodule_iSupIndep hS₁.submodule_iSup_eq_top pq a = 0 := by
    intro pq hpq
    have hcoe := (hinj _ _ (hTvan pq hpq)).1
    exact Subtype.ext hcoe
  have hvan₂ : ∀ (j : Fin m) (q : ℤ × ℤ), q.1 ≠ q.2 →
      TauCeti.internalProjection hS₂.submodule_iSupIndep hS₂.submodule_iSup_eq_top q (b j) = 0 := by
    intro j q hq
    have hpq : (q.1 + shift j, q.2 + shift j).1 ≠ (q.1 + shift j, q.2 + shift j).2 := by
      simp only
      intro h
      apply hq
      omega
    have hcoe := (hinj _ _ (hTvan (q.1 + shift j, q.2 + shift j) hpq)).2 j
    have hshiftpq : ((q.1 + shift j) - shift j, (q.2 + shift j) - shift j) = q := by
      apply Prod.ext <;> simp <;> ring
    rw [hshiftpq] at hcoe
    exact Subtype.ext hcoe
  refine ⟨?_, fun j => ?_⟩
  · rw [← sum1 a]
    apply Submodule.sum_mem
    intro pq _
    by_cases hdiag : pq.1 = pq.2
    · apply Submodule.mem_iSup_of_mem pq.1
      have hpqeq : (pq.1, pq.1) = pq := Prod.ext rfl hdiag
      convert (TauCeti.internalProjection hS₁.submodule_iSupIndep
        hS₁.submodule_iSup_eq_top pq a).2 using 2
    · rw [hvan₁ pq hdiag]
      exact Submodule.zero_mem _
  · rw [← sum2 (b j)]
    apply Submodule.sum_mem
    intro q _
    by_cases hdiag : q.1 = q.2
    · apply Submodule.mem_iSup_of_mem q.1
      have hqeq : (q.1, q.1) = q := Prod.ext rfl hdiag
      convert (TauCeti.internalProjection hS₂.submodule_iSupIndep
        hS₂.submodule_iSup_eq_top q (b j)).2 using 2
    · rw [hvan₂ j q hdiag]
      exact Submodule.zero_mem _

/-- Coordinates on `H^*(X) ⊗ T` and `(H^*(Z) ⊗ T)^(r-1)` that are fixed by the matrices `M_X`, `M_Z`
through which every point of `Hod_X̃(ℂ)` acts via `dec` are supported on the Hodge classes (when
every rational Hodge class of `X`, `Z` lies in the span of `φX '' SX`, `φZ '' SZ`). -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.decomposition_fixed_supported"]
theorem decomposition_fixed_supported
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    {LXt LX LZ : ℕ}
    (φXt : Module.Basis (Fin (LXt + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type)))
    (φX : Module.Basis (Fin (LX + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)))
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)))
    (SX : Finset (Fin (LX + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hspanX : ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)),
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure X.over).piece (p, p) →
        v ∈ Submodule.span ℚ (φX '' SX))
    (hspanZ : ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)),
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Z.over).piece (p, p) →
        v ∈ Submodule.span ℚ (φZ '' SZ))
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (v : Fin (LX + 1) → T) (w : Fin (r - 1) → Fin (LZ + 1) → T)
    (hfix : ∀ M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts (smoothCenterBlowupVariety X I r hr hcodim).over).1
      (smoothProjectiveBettiHodgeStructure (smoothCenterBlowupVariety X I r hr hcodim).over)
      (Fin (LXt + 1)) inferInstance inferInstance φXt,
      ∃ (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ) (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ),
        IsDecompositionIntertwining φXt φX φZ
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 M MX MZ ∧
        (∀ i, ∑ k, MX i k • v k = v i) ∧ ∀ j l, ∑ k, MZ l k • w j k = w j l) :
    (∀ i ∉ SX, v i = 0) ∧ ∀ j, ∀ l ∉ SZ, w j l = 0 := by
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let DXt := smoothProjectiveBettiHodgeStructure Xt.over
  let DX := smoothProjectiveBettiHodgeStructure X.over
  let DZ := smoothProjectiveBettiHodgeStructure Z.over
  let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)
  let HX := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
  let HZ := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
  have hneZ : Nonempty I.subscheme := by
    obtain ⟨p⟩ := (inferInstance : Nonempty Z.scheme)
    exact ⟨eZ.hom.left.base p⟩
  have hconnZ : ConnectedSpace I.subscheme := by
    let : Nonempty I.subscheme := hneZ
    let hhomeo : Z.scheme ≃ₜ I.subscheme :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ((Over.forget _).mapIso eZ))
    exact hhomeo.surjective.connectedSpace hhomeo.continuous
  have hdimX : topologicalKrullDim X.scheme = (n : ℕ) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.over.hom
  have hdimZ : topologicalKrullDim I.subscheme = ((n - r : ℕ) : ℕ) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ X.over.hom)
  have hcodim_krull : topologicalKrullDim X.scheme = topologicalKrullDim I.subscheme + r := by
    rw [hdimX, hdimZ]
    have hnr : (n - r) + r = n := Nat.sub_add_cancel hrn
    exact_mod_cast hnr.symm
  obtain ⟨hdec_bij, hdec_hodge⟩ :=
    blowupHodgeStructureIsomorphism X.over.hom n r I hr hrn hcodim_krull
  let ZO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ X.over.hom)
  let BO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ X.over.hom)
  let : Smooth ZO.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let : IsProjective ZO.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : SmoothOfRelativeDimension n BO.hom := smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth BO.hom := SmoothOfRelativeDimension.smooth (n := n) (f := BO.hom)
  let : IsProjective BO.hom := (blowup_projectivity (X := X.over) I).2
  let ezTop : TopCat.of (ComplexPoint ZO) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap eZ.inv)
  let ezTopInv : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (ComplexPoint ZO) :=
    TopCat.ofHom (Point.continuousMap eZ.hom)
  have hez_left : ezTopInv ≫ ezTop = 𝟙 _ := by
    have h1 : ezTopInv ≫ ezTop = TopCat.ofHom (Point.continuousMap (eZ.hom ≫ eZ.inv)) := by
      ext1; rfl
    rw [h1, eZ.hom_inv_id]; ext1; rfl
  have hez_right : ezTop ≫ ezTopInv = 𝟙 _ := by
    have h1 : ezTop ≫ ezTopInv = TopCat.ofHom (Point.continuousMap (eZ.inv ≫ eZ.hom)) := by
      ext1; rfl
    rw [h1, eZ.inv_hom_id]; ext1; rfl
  let HZO := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) k : Type)
  let toZO : HZ →ₗ[ℚ] HZO :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTop)
  let fromZO : HZO →ₗ[ℚ] HZ :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTopInv)
  have htoZO_left : ∀ u, fromZO (toZO u) = u := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      dsimp only [fromZO, toZO]
      rw [DirectSum.lmap_of, DirectSum.lmap_of]
      have hmap : Singular.cohomologyMap ℚ k ezTopInv ∘ₗ Singular.cohomologyMap ℚ k ezTop = LinearMap.id := by
        rw [← Singular.cohomologyMap_comp, hez_left, Singular.cohomologyMap_id]
      have := congrArg (fun f => f a) hmap
      simpa [LinearMap.comp_apply, LinearMap.id_apply] using
        congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) m) k) this
    | add a b ha hb => simp [map_add, ha, hb]
  let blTop : TopCat.of (ComplexPoint Xt.over) ⟶ TopCat.of (ComplexPoint BO) :=
    TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)))
  let blTopInv : TopCat.of (ComplexPoint BO) ⟶ TopCat.of (ComplexPoint Xt.over) :=
    TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm))
  have hbl_left : blTopInv ≫ blTop = 𝟙 _ := by
    have h1 : blTopInv ≫ blTop = TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm ≫
          eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim))) := by
      ext1; rfl
    rw [h1, eqToHom_trans, eqToHom_refl]; ext1; rfl
  have hbl_right : blTop ≫ blTopInv = 𝟙 _ := by
    have h1 : blTop ≫ blTopInv = TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim) ≫
          eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm)) := by
      ext1; rfl
    rw [h1, eqToHom_trans, eqToHom_refl]; ext1; rfl
  let HBO := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) k : Type)
  let toXt : HBO →ₗ[ℚ] HXt :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTop)
  let fromXt : HXt →ₗ[ℚ] HBO :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTopInv)
  have htoXt_left : ∀ u, fromXt (toXt u) = u := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      dsimp only [fromXt, toXt]
      rw [DirectSum.lmap_of, DirectSum.lmap_of]
      have hmap : Singular.cohomologyMap ℚ k blTopInv ∘ₗ Singular.cohomologyMap ℚ k blTop = LinearMap.id := by
        rw [← Singular.cohomologyMap_comp, hbl_left, Singular.cohomologyMap_id]
      have := congrArg (fun f => f a) hmap
      simpa [LinearMap.comp_apply, LinearMap.id_apply] using
        congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) m) k) this
    | add a b ha hb => simp [map_add, ha, hb]
  let dec := @blowupDecompositionMap _ X.over.hom n r hn _ I hnZ hr hrn
  let decX := (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
  let decZ := (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2
  have hdecX_hodge : ∀ (pq : ℤ × ℤ) (x : ℂ ⊗[ℚ] HX), x ∈ DX.piece pq →
      decX.baseChange ℂ x ∈ DXt.piece pq := by
    intro pq x hx
    have h1' : dec.baseChange ℂ ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈
        (smoothProjectiveBettiHodgeStructure BO).piece pq := by
      apply hdec_hodge pq ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x)
      · have hid : (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ
            ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) = x := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : LinearMap.fst ℚ HX (Fin (r - 1) → HZO) ∘ₗ
              LinearMap.inl ℚ HX (Fin (r - 1) → HZO) = LinearMap.id := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
        change (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈ _
        rw [hid]
        exact hx
      · intro l
        have h0 : ((LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
            ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : (LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
              LinearMap.inl ℚ HX (Fin (r - 1) → HZO) = 0 := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
        change ((LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈ _
        rw [h0]
        exact Submodule.zero_mem _
    have h2' := basePullbackTotalPreserves BO Xt.over
      (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)) pq
      ⟨_, h1', rfl⟩
    have heq : decX.baseChange ℂ x =
        toXt.baseChange ℂ (dec.baseChange ℂ
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x)) := by
      simp only [decX, blowupDecompositionComponents_eq_def]
      rw [blowupDecompositionMapComponents_fst]
      simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
      rfl
    rw [heq]
    exact h2'
  have hdecZ_hodge : ∀ (l : Fin (r - 1)) (pq : ℤ × ℤ) (y : ℂ ⊗[ℚ] HZ), y ∈ DZ.piece pq →
      (decZ l).baseChange ℂ y ∈ DXt.piece (pq.1 + (l.val : ℤ) + 1, pq.2 + (l.val : ℤ) + 1) := by
    intro l pq y hy
    have hyZO : toZO.baseChange ℂ y ∈ (smoothProjectiveBettiHodgeStructure ZO).piece pq :=
      basePullbackTotalPreserves Z.over ZO eZ.inv pq ⟨y, hy, rfl⟩
    let pq' : ℤ × ℤ := (pq.1 + (l.val : ℤ) + 1, pq.2 + (l.val : ℤ) + 1)
    let ξ : ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZO)) :=
      ((LinearMap.inr ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
        (((LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l).baseChange ℂ) (toZO.baseChange ℂ y))
    have h1' : dec.baseChange ℂ ξ ∈ (smoothProjectiveBettiHodgeStructure BO).piece pq' := by
      apply hdec_hodge pq' ξ
      · have h0 : (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ = 0 := by
          dsimp only [ξ]
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : LinearMap.fst ℚ HX (Fin (r - 1) → HZO) ∘ₗ
              LinearMap.inr ℚ HX (Fin (r - 1) → HZO) = 0 := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
        change (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈ _
        rw [h0]
        exact Submodule.zero_mem _
      · intro l'
        by_cases hll : l' = l
        · subst hll
          have h1 : (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ =
              toZO.baseChange ℂ y := by
            dsimp only [ξ]
            rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have : ((LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.inr ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l' = LinearMap.id := by
              apply LinearMap.ext; intro u; simp
            rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
          have h2 : (pq'.1 + (-(l'.val : ℤ) - 1), pq'.2 + (-(l'.val : ℤ) - 1)) = pq := by
            dsimp only [pq']
            ext <;> ring
          dsimp only
          change (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈
            (smoothProjectiveBettiHodgeStructure ZO).piece
              (pq'.1 + (-(l'.val : ℤ) - 1), pq'.2 + (-(l'.val : ℤ) - 1))
          rw [h1, h2]
          exact hyZO
        · have h0 : (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ = 0 := by
            dsimp only [ξ]
            rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have : ((LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.inr ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l = 0 := by
              apply LinearMap.ext; intro u; simp [hll]
            rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
          dsimp only
          change (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈ _
          rw [h0]
          exact Submodule.zero_mem _
    have h2' := basePullbackTotalPreserves BO Xt.over
      (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)) pq' ⟨_, h1', rfl⟩
    have heq : (decZ l).baseChange ℂ y = toXt.baseChange ℂ (dec.baseChange ℂ ξ) := by
      simp only [decZ, blowupDecompositionComponents_eq_def, ξ]
      rw [blowupDecompositionMapComponents_snd]
      simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
      rfl
    rw [heq]
    exact h2'
  let eZO : HZ ≃ₗ[ℚ] HZO :=
    LinearEquiv.ofLinearMap toZO fromZO
      (by
        apply LinearMap.ext; intro u
        induction u using DirectSum.induction_on with
        | zero => simp
        | of k a =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          dsimp only [toZO, fromZO]
          rw [DirectSum.lmap_of, DirectSum.lmap_of]
          have hmap : Singular.cohomologyMap ℚ k ezTop ∘ₗ Singular.cohomologyMap ℚ k ezTopInv =
              LinearMap.id := by
            rw [← Singular.cohomologyMap_comp, hez_right, Singular.cohomologyMap_id]
          have := congrArg (fun f => f a) hmap
          simpa [LinearMap.comp_apply, LinearMap.id_apply] using
            congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) m) k) this
        | add a b ha hb => simp [map_add, ha, hb])
      (LinearMap.ext fun u => htoZO_left u)
  let eXt : HBO ≃ₗ[ℚ] HXt :=
    LinearEquiv.ofLinearMap toXt fromXt
      (by
        apply LinearMap.ext; intro u
        induction u using DirectSum.induction_on with
        | zero => simp
        | of k a =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          dsimp only [toXt, fromXt]
          rw [DirectSum.lmap_of, DirectSum.lmap_of]
          have hmap : Singular.cohomologyMap ℚ k blTop ∘ₗ Singular.cohomologyMap ℚ k blTopInv =
              LinearMap.id := by
            rw [← Singular.cohomologyMap_comp, hbl_right, Singular.cohomologyMap_id]
          have := congrArg (fun f => f a) hmap
          simpa [LinearMap.comp_apply, LinearMap.id_apply] using
            congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) m) k) this
        | add a b ha hb => simp [map_add, ha, hb])
      (LinearMap.ext fun u => htoXt_left u)
  let eDec : (HX × (Fin (r - 1) → HZO)) ≃ₗ[ℚ] HBO :=
    LinearEquiv.ofBijective dec hdec_bij
  let decEquiv : (HX × (Fin (r - 1) → HZ)) ≃ₗ[ℚ] HXt :=
    ((LinearEquiv.prodCongr (LinearEquiv.refl ℚ HX)
      (LinearEquiv.piCongrRight fun _ => eZO)).trans eDec).trans eXt
  let eProd : (ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZ))) ≃ₗ[ℂ]
      (ℂ ⊗[ℚ] HX) × (Fin (r - 1) → ℂ ⊗[ℚ] HZ) :=
    (TensorProduct.prodRight ℚ ℂ ℂ HX (Fin (r - 1) → HZ)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
        (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => HZ)))
  have hmap_eq : ∀ u : ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZ)),
      decEquiv.toLinearMap.baseChange ℂ u =
        decX.baseChange ℂ (eProd u).1 + ∑ j, (decZ j).baseChange ℂ ((eProd u).2 j) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul c p =>
      rcases p with ⟨a, f⟩
      change c ⊗ₜ[ℚ] decEquiv (a, f) =
        decX.baseChange ℂ (c ⊗ₜ[ℚ] a) + ∑ j, (decZ j).baseChange ℂ (c ⊗ₜ[ℚ] f j)
      have hdec_pt : decEquiv (a, f) = decX a + ∑ j, decZ j (f j) := by
        let F : (HX × (Fin (r - 1) → HZO)) →ₗ[ℚ] HXt := toXt.comp dec
        let g := fun j => toZO (f j)
        have hsplit : (a, g) = LinearMap.inl ℚ HX (Fin (r - 1) → HZO) a +
            ∑ j, LinearMap.inr ℚ HX (Fin (r - 1) → HZO) (Pi.single j (g j)) := by
          rw [← map_sum, Finset.univ_sum_single]
          exact Prod.ext (add_zero a).symm (zero_add g).symm
        simp only [decX, decZ, blowupDecompositionComponents_eq_def]
        simp only [blowupDecompositionMapComponents_fst, blowupDecompositionMapComponents_snd]
        change F (a, g) = F (LinearMap.inl ℚ HX (Fin (r - 1) → HZO) a) +
          ∑ j, F (LinearMap.inr ℚ HX (Fin (r - 1) → HZO) (Pi.single j (g j)))
        rw [← map_sum, ← map_add]
        exact congrArg F hsplit
      rw [hdec_pt, TensorProduct.tmul_add, TensorProduct.tmul_sum]
      rfl
    | add a b ha hb =>
      rw [map_add, ha, hb, map_add, Prod.fst_add, map_add, Prod.snd_add]
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
  have hdec_inj : ∀ (x : ℂ ⊗[ℚ] HX) (y : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      decX.baseChange ℂ x + ∑ j, (decZ j).baseChange ℂ (y j) = 0 →
        x = 0 ∧ ∀ j, y j = 0 := by
    intro x y hsum
    have h0 : decEquiv.toLinearMap.baseChange ℂ (eProd.symm (x, y)) = 0 := by
      rw [hmap_eq, eProd.apply_symm_apply]
      exact hsum
    have hzero : eProd.symm (x, y) = 0 :=
      (decEquiv.baseChange ℚ ℂ _ _).injective (h0.trans (map_zero (decEquiv.toLinearMap.baseChange ℂ)).symm)
    have hxy : (x, y) = (0, 0) := by
      have := congrArg eProd hzero
      simpa using this
    exact ⟨congrArg Prod.fst hxy, fun j => congrFun (congrArg Prod.snd hxy) j⟩
  have htoLin_irrel : ∀ {ι W : Type} [AddCommGroup W] [Module ℂ W] [Fintype ι]
      (d₁ d₂ : DecidableEq ι) (b : Module.Basis ι ℂ W) (N : Matrix ι ι ℂ) (v : W),
      (@Matrix.toLin ℂ _ ι ι _ _ d₁ W W _ _ _ _ b b N) v =
        (@Matrix.toLin ℂ _ ι ι _ _ d₂ W W _ _ _ _ b b N) v := by
    intro ι W _ _ _ d₁ d₂ b N v
    rw [Subsingleton.elim d₁ d₂]
  have hint_canon : ∀ (M : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
      (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ) (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ),
      IsDecompositionIntertwining φXt φX φZ decX decZ M MX MZ →
      ∀ (x : ℂ ⊗[ℚ] HX) (y : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
        Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt) M
            (decX.baseChange ℂ x + ∑ j, (decZ j).baseChange ℂ (y j)) =
          decX.baseChange ℂ
            (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX) MX x) +
            ∑ j, (decZ j).baseChange ℂ
              (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ (y j)) := by
    intro M MX MZ hint x y
    have h := hint x y
    simp only [htoLin_irrel (Classical.decEq (Fin (LXt + 1))) inferInstance,
      htoLin_irrel (Classical.decEq (Fin (LX + 1))) inferInstance,
      htoLin_irrel (Classical.decEq (Fin (LZ + 1))) inferInstance] at h
    exact h
  let eDecC : (ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZ))) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HXt) :=
    decEquiv.baseChange ℚ ℂ _ _
  let projXc : (ℂ ⊗[ℚ] HXt) →ₗ[ℂ] (ℂ ⊗[ℚ] HX) :=
    (LinearMap.fst ℂ (ℂ ⊗[ℚ] HX) (Fin (r - 1) → ℂ ⊗[ℚ] HZ)) ∘ₗ eProd.toLinearMap ∘ₗ
      eDecC.symm.toLinearMap
  let projZc (j : Fin (r - 1)) : (ℂ ⊗[ℚ] HXt) →ₗ[ℂ] (ℂ ⊗[ℚ] HZ) :=
    ((LinearMap.proj j : (Fin (r - 1) → ℂ ⊗[ℚ] HZ) →ₗ[ℂ] ℂ ⊗[ℚ] HZ)) ∘ₗ
      (LinearMap.snd ℂ (ℂ ⊗[ℚ] HX) (Fin (r - 1) → ℂ ⊗[ℚ] HZ)) ∘ₗ eProd.toLinearMap ∘ₗ
      eDecC.symm.toLinearMap
  have hdecC_eq : ∀ (a : ℂ ⊗[ℚ] HX) (b : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      eDecC (eProd.symm (a, b)) =
        decX.baseChange ℂ a + ∑ j, (decZ j).baseChange ℂ (b j) := by
    intro a b
    have h := hmap_eq (eProd.symm (a, b))
    rw [eProd.apply_symm_apply] at h
    exact h
  have hprojXc : ∀ (a : ℂ ⊗[ℚ] HX) (b : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      projXc (decX.baseChange ℂ a + ∑ j, (decZ j).baseChange ℂ (b j)) = a := by
    intro a b
    rw [← hdecC_eq a b]
    simp [projXc]
  have hprojZc : ∀ (j : Fin (r - 1)) (a : ℂ ⊗[ℚ] HX) (b : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      projZc j (decX.baseChange ℂ a + ∑ j', (decZ j').baseChange ℂ (b j')) = b j := by
    intro j a b
    rw [← hdecC_eq a b]
    simp [projZc]
  have heProd_tmul : ∀ z : HX × (Fin (r - 1) → HZ),
      eProd ((1 : ℂ) ⊗ₜ[ℚ] z) = ((1 : ℂ) ⊗ₜ[ℚ] z.1, fun j => (1 : ℂ) ⊗ₜ[ℚ] z.2 j) := by
    intro z
    simp [eProd, TensorProduct.piRightHom_tmul]
  have hprojXc_tmul : ∀ x : HXt,
      projXc ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1 := by
    intro x
    have hsum : decX.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1) +
        ∑ j, (decZ j).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j) =
        (1 : ℂ) ⊗ₜ[ℚ] x := by
      have h := hmap_eq ((1 : ℂ) ⊗ₜ[ℚ] decEquiv.symm x)
      rw [LinearMap.baseChange_tmul, heProd_tmul] at h
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [← hsum, hprojXc]
  have hprojZc_tmul : ∀ (j : Fin (r - 1)) (x : HXt),
      projZc j ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j := by
    intro j x
    have hsum : decX.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1) +
        ∑ j', (decZ j').baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j') =
        (1 : ℂ) ⊗ₜ[ℚ] x := by
      have h := hmap_eq ((1 : ℂ) ⊗ₜ[ℚ] decEquiv.symm x)
      rw [LinearMap.baseChange_tmul, heProd_tmul] at h
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [← hsum, hprojZc]
  have hdiag_of_dec : ∀ x : HXt,
      (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p) →
      ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1 ∈ ⨆ p : ℤ, DX.piece (p, p)) ∧
      ∀ j, (1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j ∈ ⨆ p : ℤ, DZ.piece (p, p) := by
    intro x hx
    have hY : decX.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1) +
        ∑ j, (decZ j).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j) =
        (1 : ℂ) ⊗ₜ[ℚ] x := by
      have h := hmap_eq ((1 : ℂ) ⊗ₜ[ℚ] decEquiv.symm x)
      rw [LinearMap.baseChange_tmul, heProd_tmul] at h
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    refine HodgeAtoms.memDiagonalOfPreservingInjective
      (a := (1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).1)
      (b := fun j => (1 : ℂ) ⊗ₜ[ℚ] (decEquiv.symm x).2 j)
      (x := (1 : ℂ) ⊗ₜ[ℚ] x)
      DX.isInternal DZ.isInternal DXt.isInternal
      DX.finite_support DZ.finite_support (fun j => (j.val : ℤ) + 1)
      (decX.baseChange ℂ) (fun j => (decZ j).baseChange ℂ) hdecX_hodge ?_ hdec_inj hY hx
    intro j q t ht
    have hmem := hdecZ_hodge j q t ht
    convert hmem using 2
    apply Prod.ext <;> simp <;> ring
  classical
  haveI : FiniteDimensional ℚ HXt := (componentwiseBettiHodgeFacts Xt.over).1
  haveI : FiniteDimensional ℚ HX := (componentwiseBettiHodgeFacts X.over).1
  haveI : FiniteDimensional ℚ HZ := (componentwiseBettiHodgeFacts Z.over).1
  have htoLin_fixed : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W]
      [Module ℂ W] (b : Module.Basis ι ℂ W) (N : Matrix ι ι ℂ) (a : ι → ℂ),
      (∀ i, ∑ k, N i k • a k = a i) →
      Matrix.toLin b b N (∑ k, a k • b k) = ∑ k, a k • b k := by
    intro ι _ _ W _ _ b N a ha
    calc Matrix.toLin b b N (∑ k, a k • b k)
        = ∑ k, a k • (∑ i, N i k • b i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_smul, Matrix.toLin_self]
      _ = ∑ i, (∑ k, N i k • a k) • b i := by
          simp only [Finset.smul_sum, smul_smul, smul_eq_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_smul]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_comm]
      _ = ∑ i, a i • b i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [ha i]
  have hcoord_sum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W]
      [Module ℂ W] (b : Module.Basis ι ℂ W) (a : ι → ℂ) (i : ι),
      b.coord i (∑ k, a k • b k) = a i := by
    intro ι _ _ W _ _ b a i
    rw [map_sum, Finset.sum_eq_single i]
    · simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    · intro k _ hk
      simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, hk]
    · simp
  have hgenXspan : ∀ x : HXt, (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p) →
      projXc ((1 : ℂ) ⊗ₜ[ℚ] x) ∈
        Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φX) '' (SX : Set (Fin (LX + 1)))) := by
    intro x hx
    rw [hprojXc_tmul]
    have hαspan : (decEquiv.symm x).1 ∈
        Submodule.span ℚ (φX '' (SX : Set (Fin (LX + 1)))) :=
      hspanX _ (hdiag_of_dec x hx).1
    refine Submodule.span_induction (p := fun y _ =>
      (1 : ℂ) ⊗ₜ[ℚ] y ∈ (Submodule.span ℂ
        ((Algebra.TensorProduct.basis ℂ φX) '' (SX : Set (Fin (LX + 1))))).restrictScalars ℚ)
      ?_ ?_ ?_ ?_ hαspan
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      rw [← Algebra.TensorProduct.basis_apply]
      exact Submodule.subset_span ⟨γ, hγ, rfl⟩
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ iha ihb
      rw [TensorProduct.tmul_add]
      exact add_mem iha ihb
    · intro a b _ ihb
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ a ihb
  have hgenZspan : ∀ (j : Fin (r - 1)) (x : HXt),
      (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p) →
      projZc j ((1 : ℂ) ⊗ₜ[ℚ] x) ∈
        Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φZ) '' (SZ : Set (Fin (LZ + 1)))) := by
    intro j x hx
    rw [hprojZc_tmul]
    have hβspan : (decEquiv.symm x).2 j ∈
        Submodule.span ℚ (φZ '' (SZ : Set (Fin (LZ + 1)))) :=
      hspanZ _ ((hdiag_of_dec x hx).2 j)
    refine Submodule.span_induction (p := fun y _ =>
      (1 : ℂ) ⊗ₜ[ℚ] y ∈ (Submodule.span ℂ
        ((Algebra.TensorProduct.basis ℂ φZ) '' (SZ : Set (Fin (LZ + 1))))).restrictScalars ℚ)
      ?_ ?_ ?_ ?_ hβspan
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      rw [← Algebra.TensorProduct.basis_apply]
      exact Submodule.subset_span ⟨γ, hγ, rfl⟩
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ iha ihb
      rw [TensorProduct.tmul_add]
      exact add_mem iha ihb
    · intro a b _ ihb
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ a ihb
  have hcore : ∀ s,
      (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
          (Algebra.TensorProduct.basis ℂ φX) k ∈
        Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φX) '' (SX : Set (Fin (LX + 1))))) ∧
      ∀ j, (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
          (Algebra.TensorProduct.basis ℂ φZ) l ∈
        Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φZ) '' (SZ : Set (Fin (LZ + 1))))) := by
    intro s
    have hUfixed : decX.baseChange ℂ
          (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
            (Algebra.TensorProduct.basis ℂ φX) k) +
        ∑ j, (decZ j).baseChange ℂ
          (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
            (Algebra.TensorProduct.basis ℂ φZ) l) ∈
        Offline.hodgeGroupComplexFixedSubspace HXt DXt := by
      rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
      intro g
      obtain ⟨MX, MZ, hint, hv, hw⟩ := hfix
        (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt)
          (Algebra.TensorProduct.basis ℂ φXt)
          ((hodgeGroupComplexPointActionHom HXt DXt g).toLinearMap)) ⟨g, rfl⟩
      have ha : ∀ i, ∑ k, MX i k • ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) =
          (Module.Basis.ofVectorSpace ℂ T).coord s (v i) := by
        intro i
        have h := congrArg ((Module.Basis.ofVectorSpace ℂ T).coord s) (hv i)
        simpa only [map_sum, map_smul] using h
      have hb : ∀ j l, ∑ k, MZ l k • ((Module.Basis.ofVectorSpace ℂ T).coord s (w j k)) =
          (Module.Basis.ofVectorSpace ℂ T).coord s (w j l) := by
        intro j l
        have h := congrArg ((Module.Basis.ofVectorSpace ℂ T).coord s) (hw j l)
        simpa only [map_sum, map_smul] using h
      have htoLX := htoLin_fixed (Algebra.TensorProduct.basis ℂ φX) MX
        (fun k => (Module.Basis.ofVectorSpace ℂ T).coord s (v k)) ha
      have htoLZ : ∀ j, Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ)
            (Algebra.TensorProduct.basis ℂ φZ) MZ
            (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
              (Algebra.TensorProduct.basis ℂ φZ) l) =
          ∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
            (Algebra.TensorProduct.basis ℂ φZ) l :=
        fun j => htoLin_fixed _ _ _ (hb j)
      calc (hodgeGroupComplexPointActionHom HXt DXt g)
            (decX.baseChange ℂ
              (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
                (Algebra.TensorProduct.basis ℂ φX) k) +
            ∑ j, (decZ j).baseChange ℂ
              (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
                (Algebra.TensorProduct.basis ℂ φZ) l))
          = Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt)
              (Algebra.TensorProduct.basis ℂ φXt)
              (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt)
                (Algebra.TensorProduct.basis ℂ φXt)
                ((hodgeGroupComplexPointActionHom HXt DXt g).toLinearMap))
              (decX.baseChange ℂ
                (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
                  (Algebra.TensorProduct.basis ℂ φX) k) +
              ∑ j, (decZ j).baseChange ℂ
                (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
                  (Algebra.TensorProduct.basis ℂ φZ) l)) := by
            rw [← LinearEquiv.coe_toLinearMap, Matrix.toLin_toMatrix]
        _ = decX.baseChange ℂ
              (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX)
                (Algebra.TensorProduct.basis ℂ φX) MX
                (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
                  (Algebra.TensorProduct.basis ℂ φX) k)) +
            ∑ j, (decZ j).baseChange ℂ
              (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ)
                (Algebra.TensorProduct.basis ℂ φZ) MZ
                (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
                  (Algebra.TensorProduct.basis ℂ φZ) l)) :=
            hint_canon _ _ _ hint _ _
        _ = decX.baseChange ℂ
              (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
                (Algebra.TensorProduct.basis ℂ φX) k) +
            ∑ j, (decZ j).baseChange ℂ
              (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
                (Algebra.TensorProduct.basis ℂ φZ) l) := by
            rw [htoLX]
            congr 1
            simp only [htoLZ]
    have hUspan : decX.baseChange ℂ
          (∑ k, ((Module.Basis.ofVectorSpace ℂ T).coord s (v k)) •
            (Algebra.TensorProduct.basis ℂ φX) k) +
        ∑ j, (decZ j).baseChange ℂ
          (∑ l, ((Module.Basis.ofVectorSpace ℂ T).coord s (w j l)) •
            (Algebra.TensorProduct.basis ℂ φZ) l) ∈
        Submodule.span ℂ (Set.range fun x :
          {x : HXt // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p)} =>
            (1 : ℂ) ⊗ₜ[ℚ] (x : HXt)) := by
      rw [← hodgeGroupComplexFixedSubspace_eq_span HXt DXt]
      exact hUfixed
    constructor
    · have hle : (Submodule.span ℂ (Set.range fun x :
            {x : HXt // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p)} =>
              (1 : ℂ) ⊗ₜ[ℚ] (x : HXt))).map projXc ≤
          Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φX) '' (SX : Set (Fin (LX + 1)))) := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact hgenXspan x x.2
      have hmem := hle (Submodule.mem_map.mpr ⟨_, hUspan, rfl⟩)
      rwa [hprojXc] at hmem
    · intro j
      have hle : (Submodule.span ℂ (Set.range fun x :
            {x : HXt // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p)} =>
              (1 : ℂ) ⊗ₜ[ℚ] (x : HXt))).map (projZc j) ≤
          Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φZ) '' (SZ : Set (Fin (LZ + 1)))) := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact hgenZspan j x x.2
      have hmem := hle (Submodule.mem_map.mpr ⟨_, hUspan, rfl⟩)
      rwa [hprojZc] at hmem
  refine ⟨fun i hi => ?_, fun j l hl => ?_⟩
  · have hrep : ∀ s, (Module.Basis.ofVectorSpace ℂ T).coord s (v i) = 0 := by
      intro s
      have hle : Submodule.span ℂ
            ((Algebra.TensorProduct.basis ℂ φX) '' (SX : Set (Fin (LX + 1)))) ≤
          LinearMap.ker ((Algebra.TensorProduct.basis ℂ φX).coord i) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨α, hα, rfl⟩
        have hne : α ≠ i := fun e => hi (Finset.mem_coe.1 (e ▸ hα))
        simp [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self, hne]
      have h0 := LinearMap.mem_ker.mp (hle (hcore s).1)
      rwa [hcoord_sum] at h0
    have hrep0 : (Module.Basis.ofVectorSpace ℂ T).repr (v i) = 0 :=
      Finsupp.ext fun s => by
        have h := hrep s
        rw [Module.Basis.coord_apply] at h
        simpa using h
    exact (Module.Basis.ofVectorSpace ℂ T).repr.injective (by rw [map_zero]; exact hrep0)
  · have hrep : ∀ s, (Module.Basis.ofVectorSpace ℂ T).coord s (w j l) = 0 := by
      intro s
      have hle : Submodule.span ℂ
            ((Algebra.TensorProduct.basis ℂ φZ) '' (SZ : Set (Fin (LZ + 1)))) ≤
          LinearMap.ker ((Algebra.TensorProduct.basis ℂ φZ).coord l) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨α, hα, rfl⟩
        have hne : α ≠ l := fun e => hl (Finset.mem_coe.1 (e ▸ hα))
        simp [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self, hne]
      have h0 := LinearMap.mem_ker.mp (hle ((hcore s).2 j))
      rwa [hcoord_sum] at h0
    have hrep0 : (Module.Basis.ofVectorSpace ℂ T).repr (w j l) = 0 :=
      Finsupp.ext fun s => by
        have h := hrep s
        rw [Module.Basis.coord_apply] at h
        simpa using h
    exact (Module.Basis.ofVectorSpace ℂ T).repr.injective (by rw [map_zero]; exact hrep0)

end HodgeAtoms
