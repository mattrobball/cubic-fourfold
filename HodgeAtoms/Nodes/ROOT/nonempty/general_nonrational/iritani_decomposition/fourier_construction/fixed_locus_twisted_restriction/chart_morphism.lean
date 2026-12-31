module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The composite comparison of the two target composites around the chart-square side
of a relative chart square. -/
noncomputable def chartPastingIsoComm {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
    (h : W'.U ⟶ W.U) (r : W'.P ⟶ W.P)
    (comm : W'.i ≫ r = h ≫ W.i)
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
          eqToIso (congrArg HodgeAtoms.schemeStackMap comm) ≪≫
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
commuting square with the chart embeddings, 2-cells identifying the source and target
composites, and the pasting condition for the over-target 2-cells. -/
structure EmbeddingChartMorphism {X X' B B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
    (e :
      let g0 : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
      let p0 : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
      let p'0 : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor := p'
      let i0 : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor := i
      (g0 ≫ p0) ≅ (p'0 ≫ i0))
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
    where
  /-- Morphism on chart sources. -/
  h : W'.U ⟶ W.U
  /-- Morphism on ambient schemes. -/
  r : W'.P ⟶ W.P
  /-- The chart embeddings commute. -/
  comm : W'.i ≫ r = h ≫ W.i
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
  pasting : chartPastingIsoA e W W' = chartPastingIsoComm W W' h r comm c₁ c₂

open Opposite
open scoped AlgebraicGeometry

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

variable {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- The map of the points of the charts of a chart square. -/
def EmbeddingChartMorphism.pointMap {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
    (Pseudofunctor.CoGrothendieck.map g).obj W'.point ⟶ W.point :=
  ⟨sq.h, (sq.c₁.hom.as.app ⟨op W'.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 W'.U))) ≫
    (W.toSource.app ⟨op W'.U⟩).toFunctor.map (eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
      ((Category.id_comp sq.h).trans (Category.comp_id sq.h).symm))) ≫
      (W.toSource.naturality sq.h.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 W.U)))⟩

/-- The sections of the conormal module of the upper chart given by sections of that of the lower chart. -/
noncomputable def EmbeddingChartMorphism.conormalSection {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    Γ(W.i.conormal.obj, ⊤) → Γ(W'.i.conormal.obj, ⊤) :=
  letI := W.isClosedImmersion
  letI := W'.isClosedImmersion
  fun w => Scheme.Modules.Hom.app (conormalSquareMap sq.comm) ⊤ (sq.h.pullbackSections W.i.conormal.obj ⊤ w)

end HodgeAtoms.Stack
