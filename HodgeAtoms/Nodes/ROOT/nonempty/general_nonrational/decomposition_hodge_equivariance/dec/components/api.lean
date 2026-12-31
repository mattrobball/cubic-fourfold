module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

section

variable {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)

/-- Unfolding equation for the base summand restriction of `blowupDecompositionMapComponents`. -/
theorem blowupDecompositionMapComponents_fst :
    (blowupDecompositionMapComponents fX n r I hr hrn).1 =
      blowupDecompositionMap fX n r I hr hrn ∘ₗ LinearMap.inl ℚ _ _ := by
  rfl

/-- Unfolding equation for the `l`-th center summand restriction of
`blowupDecompositionMapComponents`. -/
theorem blowupDecompositionMapComponents_snd (l : Fin (r - 1)) :
    (blowupDecompositionMapComponents fX n r I hr hrn).2 l =
      blowupDecompositionMap fX n r I hr hrn ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
        LinearMap.single ℚ
          (fun _ : Fin (r - 1) =>
            ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k : Type))
          l := by
  rfl

/-- The base summand restriction of `blowupDecompositionMap` is the total pullback along the
blowup morphism on complex points. -/
theorem blowupDecompositionMapComponents_fst_eq_lmap :
    (blowupDecompositionMapComponents fX n r I hr hrn).1 =
      DirectSum.lmap (fun k : ℕ => cohomologyMap ℚ k
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX)))) := by
  rw [blowupDecompositionMapComponents_fst]
  apply LinearMap.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of k y =>
    show (blowupDecompositionMap fX n r I hr hrn ∘ₗ LinearMap.inl ℚ _ _)
        (DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) i : Type)) k y) =
      DirectSum.lmap (fun k : ℕ => cohomologyMap ℚ k
          (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX))))
        (DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) i : Type)) k y)
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, DirectSum.lmap_lof]
    unfold blowupDecompositionMap
    simp [DirectSum.toModule_lof]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The `l`-th exceptional summand restriction of `blowupDecompositionMap` in degree `d` is
the degree-`d` exceptional map `β ↦ j_*(p^l ∪ π^*β)` placed in degree `d + 2l + 2`. -/
theorem blowupDecompositionMapComponents_snd_lof (l : Fin (r - 1)) (d : ℕ) :
    (blowupDecompositionMapComponents fX n r I hr hrn).2 l ∘ₗ
        DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) i : Type)) d =
      DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) i : Type))
          (d + 2 * l.val + 2) ∘ₗ
        (blowupDecompositionExceptional fX n r I hr hrn l.val (d + 2 * l.val + 2) (by omega) ∘ₗ
          (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))))
            (show d = d + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, blowupDecompositionMapComponents_snd]
  simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.single_apply]
  unfold blowupDecompositionMap
  simp [DirectSum.toModule_lof, Pi.single_apply, apply_ite, Finset.mem_univ]

end

end HodgeAtoms
