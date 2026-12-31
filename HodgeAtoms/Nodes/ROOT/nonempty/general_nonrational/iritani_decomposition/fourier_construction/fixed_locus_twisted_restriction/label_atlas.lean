module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_loop
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

universe u
variable {S : Scheme.{u}} {H : Grp (Over S)} {X : FppfSliceStack S}
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
variable {Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
local notation "s₀" => (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor

/-- The absolute functor of a cocone on the trivial action, restricted to identity labels. -/
abbrev bigJFixed_label_atlas (p : A ⟶ (π).comp ((D).comp Y)) :
    X.val.CoGrothendieck ⥤ Y.CoGrothendieck := by
  let q := (s₀).whiskerLeft p
  let B := (D).comp Y
  have hi (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) (a : LocallyDiscrete (Over S)ᵒᵖ) :
      (((s₀).comp ((π).comp F)).mapId a).hom = (F.mapId a).hom := by
    exact eq_of_heq (show HEq (((s₀).comp ((π).comp F)).mapId a).hom (F.mapId a).hom from
      (show ∀ G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}, G = F →
        HEq (G.mapId a).hom (F.mapId a).hom from by rintro _ rfl; rfl) _
        (trivialCoherentAction (yonedaGrp.obj H) F).restrict)
  have hc (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) {a b c : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (g : b ⟶ c) :
      (((s₀).comp ((π).comp F)).mapComp f g).hom = (F.mapComp f g).hom := by
    exact eq_of_heq ((show ∀ G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}, G = F →
        HEq (G.mapComp f g).hom (F.mapComp f g).hom from by rintro _ rfl; rfl) _
        (trivialCoherentAction (yonedaGrp.obj H) F).restrict)
  let t : X.val ⟶ B :=
    { app := q.app
      naturality := fun f => q.naturality f
      naturality_naturality := by
        intro a b f g e
        obtain rfl := LocallyDiscrete.eq_of_hom e
        obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
        simp only [PrelaxFunctor.map₂_id]
        ext x
        simp
        change (q.app b).toFunctor.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
        exact (congrArg (fun k => k ≫ (q.naturality f).hom.toNatTrans.app x)
          ((q.app b).toFunctor.map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      naturality_id := by
        intro a
        rw [← hi B a, ← hi X.val a]
        exact q.naturality_id a
      naturality_comp := by
        intro a b c f g
        rw [← hc B f g, ← hc X.val f g]
        exact q.naturality_comp f g }
  exact M t ⋙ coGrothendieckPrecomp (Over.forget S) Y

end HodgeAtoms
