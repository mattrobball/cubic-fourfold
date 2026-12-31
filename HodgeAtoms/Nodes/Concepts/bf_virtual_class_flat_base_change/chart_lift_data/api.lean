module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for the `e`-side pasting composite of a chart square. -/
theorem chartPastingIsoA_def {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (e :
      let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let p0 : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let p'0 : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor := p'
      let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      (g0 ≫ p0) ≅ (p'0 ≫ i0))
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p') :
    chartPastingIsoA e W W' =
      let src' : (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := W'.toSource
      let tgt' : (schemeStack W'.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor := W'.toTarget
      let emb' : (schemeStack W'.U).toSchPseudofunctor ⟶
          (schemeStack W'.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W'.i
      let g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let pR : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let p'R : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor := p'
      let i' : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      let s : (schemeStack W'.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
        (emb' ≫ tgt') ≫ i'
      let t : (schemeStack W'.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
        (src' ≫ g') ≫ pR
      show s ≅ t from
        Bicategory.whiskerRightIso
            (Bicategory.whiskerRightIso
              (eqToIso (HodgeAtoms.schemeStackMap_def W'.i)) tgt' ≪≫ W'.overTarget) i' ≪≫
          α_ src' p'R i' ≪≫
          Bicategory.whiskerLeftIso src' e.symm ≪≫
          (α_ src' g' pR).symm := by
  rfl

/-- Unfolding equation for the chart-square-side pasting composite. -/
theorem chartPastingIsoB_def {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
    (h : W'.U ⟶ W.U) (r : W'.P ⟶ W.P)
    (hpb : IsPullback W'.i h r W.i)
    (c₁ :
      let src' : (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
        W'.toSource
      let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let h0 : (schemeStack W'.U).toSchPseudofunctor ⟶
          (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap h
      let src : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
      (src' ≫ g0) ≅ (h0 ≫ src))
    (c₂ :
      let tgt' : (schemeStack W'.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor :=
        W'.toTarget
      let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      let r0 : (schemeStack W'.P).toSchPseudofunctor ⟶
          (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
      let tgt : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
      (tgt' ≫ i0) ≅ (r0 ≫ tgt)) :
    chartPastingIsoB W W' h r hpb c₁ c₂ =
      let src' : (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := W'.toSource
      let tgt' : (schemeStack W'.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor := W'.toTarget
      let emb' : (schemeStack W'.U).toSchPseudofunctor ⟶
          (schemeStack W'.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W'.i
      let emb : (schemeStack W.U).toSchPseudofunctor ⟶
          (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W.i
      let arr' : (schemeStack W'.P).toSchPseudofunctor ⟶
          (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
      let arr : (schemeStack W'.U).toSchPseudofunctor ⟶
          (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap h
      let src : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
      let tgt : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
      let g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let pR : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let i' : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      let s : (schemeStack W'.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
        (emb' ≫ tgt') ≫ i'
      let t : (schemeStack W'.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
        (src' ≫ g') ≫ pR
      show s ≅ t from
        α_ emb' tgt' i' ≪≫
          Bicategory.whiskerLeftIso emb' c₂ ≪≫
          (α_ emb' arr' tgt).symm ≪≫
          Bicategory.whiskerRightIso
            (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq W'.i r).symm ≪≫
              eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
              eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq h W.i)) tgt ≪≫
          α_ arr emb tgt ≪≫
          Bicategory.whiskerLeftIso arr
            (Bicategory.whiskerRightIso
              (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) tgt ≪≫ W.overTarget) ≪≫
          (α_ arr src pR).symm ≪≫
          Bicategory.whiskerRightIso c₁.symm pR := by
  rfl

end HodgeAtoms.Stack
