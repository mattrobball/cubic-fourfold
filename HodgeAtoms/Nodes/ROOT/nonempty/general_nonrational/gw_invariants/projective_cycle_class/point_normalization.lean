module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The rational Chow generator of `Spec ℂ` maps to the class of its unique analytic
point. The degree-zero complex unit evaluates to one on this class, and its augmentation
in `H₀` is one. The first clause is
the base case for `closedPointHomology_augmentation_eq_one`: a closed-point cycle in any
smooth projective variety is the pushforward of this generator along the closed immersion
of the point, so proper pushforward gives augmentation one in general. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization"]
theorem projectiveCycleClass_specComplex :
    let X := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
    let T := TopCat.of (ComplexPoint X)
    let _ : IsProjective X.hom := complexSpecIdentity_isProjective
    let _ : AlgebraicGeometry.IsIntegral X.left := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of ℂ)))
    let _ : IsLocallyNoetherian X.left :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
    let _ : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
    let a : ChowGroup (Spec (CommRingCat.of ℂ)) 0 :=
      (ChowGroup.equivIntOfUnique (Spec (CommRingCat.of ℂ))).symm 1
    let z : Homology ℚ T 0 := projectiveCycleClass X 0 (1 ⊗ₜ[ℤ] a)
    z = (TauCeti.singularHomology₀Section (X := T) (ModuleCat.of ℚ ℚ)
      (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).hom 1 ∧
    mixedKroneckerPairing ℂ T 0 (T.singularCohomologyZeroOne (k := ℂ)) z = 1 ∧
    (T.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom z = 1 := by
  classical
  intro X T hProjective hIntegral hNoetherian hFiniteType a z
  let _ : SmoothOfRelativeDimension 0 X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of ℂ))))
  let idX : X ⟶ X := 𝟙 X
  let _ : IsProjective idX.left := hProjective
  let _ : Unique X.left := by
    change Unique (Spec (CommRingCat.of ℂ))
    infer_instance
  have hDim : topologicalKrullDim X.left = (0 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact Order.krullDim_eq_zero_of_unique
  let g := genericPoint X.left
  let α : cyclesOfDimension X.left 0 :=
    ⟨Function.locallyFinsuppWithin.single g 1, mem_cyclesOfDimension_iff.mpr (by
      intro x _
      apply mem_pointsOfDimension.mpr
      exact ⟨0, Order.height_eq_zero.mpr (fun y _ => (Subsingleton.elim x y).le), rfl⟩)⟩
  have ha : cycleClass (cyclesPushforward idX.left α) = a := by
    apply (ChowGroup.equivIntOfUnique X.left).injective
    have heval := cyclesPushforward_apply (i := idX.left) α (default : X.left)
    rw [show idX.left (default : X.left) = default from Subsingleton.elim _ _] at heval
    rw [ChowGroup.equivIntOfUnique_cycleClass, heval]
    have hcoeff : (ChowGroup.equivIntOfUnique X.left) a = 1 := by
      change (ChowGroup.equivIntOfUnique (Spec (CommRingCat.of ℂ)))
        ((ChowGroup.equivIntOfUnique (Spec (CommRingCat.of ℂ))).symm 1) = 1
      exact AddEquiv.apply_symm_apply _ _
    rw [hcoeff]
    simp [α, show (default : X.left) = g from Subsingleton.elim _ _]
  have hBir : Scheme.BirationalOver idX.left (𝟙 X.left) := by
    simpa [idX] using Scheme.BirationalOver.refl (𝟙 X.left)
  have hformula := (Classical.choose_spec rationalEquivalenceAndProperPushforward
    X X 0 idX 1 a).2 X X 0 idX hDim α rfl X idX hBir
  have hgenerator : z = (TauCeti.singularHomology₀Section (X := T) (ModuleCat.of ℚ ℚ)
      (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).hom 1 := by
    have hrewrite := congrArg (fun b : ChowGroup X.left 0 =>
      projectiveCycleClass X 0 (1 ⊗ₜ[ℤ] b)) ha
    change _ = z at hrewrite
    refine hrewrite.symm.trans (hformula.trans ?_)
    have hid : TopCat.ofHom (Point.continuousMap (𝟙 X)) = 𝟙 T :=
      complexAnalytification.map_id X
    simp only [resolvedCycleCandidate, Fin.sum_univ_one, one_smul, idX, Category.id_comp,
      hid, Nat.mul_zero]
    change homologyMap ℚ 0 (𝟙 T) _ = _
    rw [homologyMap_id ℚ T 0, LinearMap.id_apply]
    exact complexSpec_rationalFundamentalClass
  refine ⟨hgenerator, ?_, ?_⟩
  · rw [hgenerator]
    exact mixedKroneckerPairing_unit_vertex ℂ T _
  · rw [hgenerator]
    exact TauCeti.singularHomology₀Section_singularHomology₀ε_apply ℚ T
      (ModuleCat.of ℚ ℚ) _ 1

end HodgeAtoms
