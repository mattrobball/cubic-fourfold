module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The composite comparison of the two target composites around the `e` side of a
relative chart square. -/
noncomputable def chartPastingIsoA {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (e :
      let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let p0 : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let p'0 : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor := p'
      let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      (g0 ≫ p0) ≅ (p'0 ≫ i0))
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p') :=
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
      (α_ src' g' pR).symm

/-- The composite comparison of the two target composites around the chart-square side
of a relative chart square. -/
noncomputable def chartPastingIsoB {X X' B B' : StackInGroupoids.{u}}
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
      (tgt' ≫ i0) ≅ (r0 ≫ tgt)) :=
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
      Bicategory.whiskerRightIso c₁.symm pR

/-- A comparison between a chart `W` of `p : X ⟶ B` and a chart `W'` of `p' : X' ⟶ B'`
along maps `g : X' ⟶ X`, `i : B' ⟶ B` compatible through `e : g ≫ p ≅ p' ≫ i`.
It consists of maps `h : W'.U ⟶ W.U`, `r : W'.P ⟶ W.P` which form a
pullback square with the chart embeddings, 2-cells identifying the source and target
composites, and the pasting condition for the over-target 2-cells. The ambient
map must have the specified property, which defaults to flatness. -/
structure RelativeChartSquare {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (e :
      let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let p0 : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let p'0 : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor := p'
      let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      (g0 ≫ p0) ≅ (p'0 ≫ i0))
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
    (ambient : (W'.P ⟶ W.P) → Prop := Flat) where
  /-- Morphism on chart sources. -/
  h : W'.U ⟶ W.U
  /-- Morphism on ambient schemes. -/
  r : W'.P ⟶ W.P
  /-- The ambient comparison has the prescribed property (by default, flatness). -/
  flat : ambient r
  /-- The chart embeddings form a pullback square. -/
  isPullback : IsPullback W'.i h r W.i
  /-- Identification of the source composites. -/
  c₁ :
    let src' : (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
      W'.toSource
    let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
    let h0 : (schemeStack W'.U).toSchPseudofunctor ⟶
        (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap h
    let src : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
    (src' ≫ g0) ≅ (h0 ≫ src)
  /-- Identification of the target composites. -/
  c₂ :
    let tgt' : (schemeStack W'.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor :=
      W'.toTarget
    let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
    let r0 : (schemeStack W'.P).toSchPseudofunctor ⟶
        (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
    let tgt : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
    (tgt' ≫ i0) ≅ (r0 ≫ tgt)
  /-- The five 2-cells paste to one commuting diagram. -/
  pasting : chartPastingIsoA e W W' = chartPastingIsoB W W' h r isPullback c₁ c₂

end HodgeAtoms.Stack
