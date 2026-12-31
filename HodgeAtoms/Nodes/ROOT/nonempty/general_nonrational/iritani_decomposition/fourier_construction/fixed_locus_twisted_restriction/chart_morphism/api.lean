module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}




/-- Split the point map into the comparison in the fibre and a map of scheme points. -/
theorem EmbeddingChartMorphism.pointMap_as_pair {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
   
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
    ∃ β : (⟨W'.U, ((HodgeAtoms.schemeStackMap sq.h).app ⟨op W'.U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 W'.U)))⟩ : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩, sq.pointMap =
        (ι X.toSchPseudofunctor W'.U).map
          ((sq.c₁.hom.as.app ⟨op W'.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 W'.U)))) ≫
        (Pseudofunctor.CoGrothendieck.map W.toSource).map β := by
  refine ⟨⟨sq.h, eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
    ((Category.id_comp sq.h).trans (Category.comp_id sq.h).symm))⟩, ?_⟩
  exact (ι_map_comp_cgHom sq.h _ _).symm

open scoped AlgebraicGeometry

theorem EmbeddingChartMorphism.conormalSection_def {W : RelativeConeEmbeddingChart p}
    {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    ∀ w : Γ(W.i.conormal.obj, ⊤), sq.conormalSection w =
      Scheme.Modules.Hom.app (conormalSquareMap sq.comm) ⊤
        (sq.h.pullbackSections W.i.conormal.obj ⊤ w) := by
  intros
  rfl

universe u

theorem chartPastingIsoComm_def {X X' B B' : StackInGroupoids.{u}}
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
      (tgt' ≫ i0) ≅ (r0 ≫ tgt)) :
    chartPastingIsoComm W W' h r comm c₁ c₂ =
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
          Bicategory.whiskerRightIso c₁.symm pR := by
  rfl

end HodgeAtoms.Stack

