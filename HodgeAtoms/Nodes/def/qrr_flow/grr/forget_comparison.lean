module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.total.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A stack map induced from a slice transformation has a strictly compatible total functor after precomposition and restriction. -/
theorem qrrForgetWhisker {S : Scheme.{0}} {Q : SchPseudofunctor.{0}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (x : Q ⟶ sliceExtension F) (p : sliceExtension F ⟶ sliceExtension G)
    (q : F ⟶ G) (i : G ⟶ H)
    (e : Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison G =
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map q) :
    Pseudofunctor.CoGrothendieck.map (x ≫ p) ⋙ (sliceExtensionTotalComparison G ⋙ Pseudofunctor.CoGrothendieck.map i) =
      (Pseudofunctor.CoGrothendieck.map x ⋙ sliceExtensionTotalComparison F) ⋙ (Pseudofunctor.CoGrothendieck.map q ⋙ Pseudofunctor.CoGrothendieck.map i) := by
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq]
  exact congrArg (fun t => (Pseudofunctor.CoGrothendieck.map x ⋙ t) ⋙ Pseudofunctor.CoGrothendieck.map i) e

/-- The induced stack morphism acts on families after precomposition by the total functor of the slice morphism. -/
theorem qrrSliceComparison {S : Scheme.{0}} {Q : StackOver S}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hf : F.IsStack (Scheme.fppfTopology.over S)) (hg : G.IsStack (Scheme.fppfTopology.over S))
    (x : StackOver.Hom Q (StackOver.ofSlice F hF hf)) (q : F ⟶ G) (i : G ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (show Q.toOver ⟶ (StackOver.ofSlice G hG hg).toOver from x ≫ StackOver.ofSliceMap hF hG hf hg q).left ⋙
      (sliceExtensionTotalComparison G ⋙ Pseudofunctor.CoGrothendieck.map i) =
      (Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison F) ⋙
        (Pseudofunctor.CoGrothendieck.map q ⋙ Pseudofunctor.CoGrothendieck.map i) := by
  exact qrrForgetWhisker (Q := Q.X.toSchPseudofunctor) (F := F) (G := G) (H := H)
    x.left (StackOver.ofSliceMap hF hG hf hg q).left q i
    (StackOver.ofSliceMap_total_eq hF hG hf hg q)

end HodgeAtoms
