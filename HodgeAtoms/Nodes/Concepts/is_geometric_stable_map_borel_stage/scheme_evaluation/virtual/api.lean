module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.smooth_presentation.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.scheme_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCycleClass_virtualEvaluation_of_equivalence
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap] [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ S)]
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (δ : Y.over ⟶ P) [IsProper δ.left] {M L : StackOver S} {b : ℤ} {r₁ r₀ : ℕ}
    (hM : IsSeparatedDMFiniteType M) (hL : SmoothAlgebraicStackOfDimension L b)
    (p : StackOver.Hom M L) (E : RelativePerfectObstructionTheory p.left hM.1 hL.1)
    (H : BehrendFantechiConeWitness hM hL p E r₁ r₀)
    (k : ℤ) (hk : k = b + (r₀ : ℤ) - r₁) (hd : k = (d : ℤ)) :
    let A : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let B : StackOver S := ⟨schemeStack P.left, schemeStackMap P.hom⟩
    let G := H.presentation
    ∀ (hB : IsSeparatedDMFiniteType B) (ev : StackOver.Hom M B)
      (hev : IsProperMorphismDMStacks hM hB ev)
      (c : StackOver.Hom A M) (_ : c.left.IsFiberwiseEquiv)
      (_ : c.left.vcomp ev.left = schemeStackMap δ.left)
      (h : Function.Bijective (rationalChowFlatPullback G.bundleDM hM G.projection
        G.projectionFlat r₁ G.projectionDim k)),
      let vir := (Equiv.ofBijective _ h).symm
        (closedSubstackFundamentalChowClass G.bundle G.bundleDM
          (G.cone.subcone.inverseImage G.quotient.left) (k + r₁))
      projectiveCycleClass P (d : ℤ)
        (((exists_addEquiv_chowGroup_schemeStack ℂ P.left (d : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (d : ℤ) hM hB ev hev (hd ▸ vir))) =
        homologyMap ℚ (2 * d) (complexAnalytification.map δ) (rationalFundamentalClass d Y.over) := by
  subst hd
  intro A B G hB ev hev c hc eq h
  have sm : SmoothAlgebraicStackOfDimension M (d : ℤ) :=
    ⟨hM.1.isAlgebraicStack,
      IsSmoothOver.ofFiberwiseEquiv c hc (schemeStack_smoothOver Y.structureMap inferInstance),
      hasDimensionAt_of_isFiberwiseEquiv c hc
        (smoothSchemeStack_hasDimensionAt Y.structureMap (inferInstance : SmoothOfRelativeDimension d _))⟩
  have hv := smoothPresentation_inverseCone_eq_fundamental hM hL p E H (d : ℤ) hk sm h
  let q : StackOver.Hom A B := show A.toOver ⟶ B.toOver from c ≫ ev
  have he := projectiveCycleClass_stackEvaluation_of_equivalence Y d P δ M hM hB ev hev
    c hc q eq ⟨Iso.refl _⟩
  exact (congrArg (fun z => projectiveCycleClass P (d : ℤ)
    (LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack ℂ P.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap
      (chowProperPushforward ℂ (d : ℤ) hM hB ev hev z))) hv).trans he

end HodgeAtoms
