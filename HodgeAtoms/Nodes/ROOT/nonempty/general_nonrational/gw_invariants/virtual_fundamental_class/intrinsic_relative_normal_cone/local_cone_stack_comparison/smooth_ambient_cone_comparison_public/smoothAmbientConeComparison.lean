module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.SmoothAmbientConeComparisonWitness
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack






set_option maxRecDepth 4096 in
/-- The map of graded normal cones for a specified smooth ambient morphism
and étale chart morphism over an arbitrary base scheme `B` is a torsor under
the relative tangent vector group. The tangent actions are those of
`tangentActionOnNormalCone` over the same arbitrary `B`, generalizing
Behrend–Fantechi, Section 3, Proposition 3.1. The induced push-forward on the
normal-cone quotient stacks is an equivalence for their pointed contracting
affine-line actions. The target is presented on the big fppf slice over the
primed chart by the pulled-back cone and linear forms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison"]
theorem smoothAmbientConeComparison
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (_ : IsSmoothOver S)
    (_ : ∃ a : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((a.map.app (.mk (Opposite.op a.U))).toFunctor.obj
        (show ULift.{1} (Discrete (a.U ⟶ a.U)) from ⟨⟨𝟙 a.U⟩⟩))))
    (P P' U U' : Over B)
    [LocallyOfFiniteType P.hom] [LocallyOfFiniteType P'.hom]
    [LocallyOfFiniteType U.hom] [LocallyOfFiniteType U'.hom]
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (pBase : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom))
    (p'Base : Pseudofunctor.StrongTrans.Modification (p'.vcomp S.toBase) (schemeStackMap P'.hom))
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Etale h.left] [Smooth q.left]
    (overS :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q.left).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.X.toSchPseudofunctor) :
    ∃ (source target : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (quotientMap : source ⟶ target)
      (presentation : SmoothAmbientConeQuotientPresentation U'.left source target),
    SmoothAmbientConeComparisonWitness S hS P P' U U' p p' hp hp' i i' h q overS sq a
      source target quotientMap presentation := by
  refine smoothAmbientConeGeometry S hS (by assumption) (by assumption)
    P P' U U' p p' hp hp' pBase p'Base i i' h q overS sq a ?_
  refine fun atlasP hq Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq d d' j j' chartLaws
    hV hV' hVq act act' actD α κ u zeroE zeroD zeroC' scaleC'
    scaleD actionLaws sourceA sourceB targetA targetB AK eA' eB' eA eB eK
    additiveLaws δ' δ φ₀ φ₁ ν comm zero dualLaws => ?_
  obtain ⟨s, t, m, p, h⟩ :=
    smoothAmbientConeQuotientEquivalence S hS (by assumption) (by assumption)
      P P' U U' p p' hp hp' pBase p'Base i i' h q overS sq a
      atlasP hq Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq d d' j j' chartLaws
      hV hV' hVq act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD
      actionLaws sourceA sourceB targetA targetB AK eA' eB' eA eB eK
      additiveLaws δ' δ φ₀ φ₁ ν comm zero dualLaws
  exact ⟨s, t, m, p, h.1⟩

end HodgeAtoms.Stack
