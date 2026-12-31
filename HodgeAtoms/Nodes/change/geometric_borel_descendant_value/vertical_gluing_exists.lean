module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_torsor_factor
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen

public section

open CategoryTheory Opposite CategoryTheory.Functor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
open Pseudofunctor.CoGrothendieck (map)

/-- A prescribed torsor map over the indicated base point is realized
by the canonical comparison for a suitable choice of gluing. -/
theorem mixedCanonicalGluingExists {C : Type 1} [Category.{0} C] {S : C}
    (H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    {F B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ sliceExtension H) (p : B ⟶ sliceExtension H)
    {D T : Type*} [Category* D] [Category* T]
    (σ : F.CoGrothendieck ⥤ D) (M : D ⥤ H.CoGrothendieck)
    (u : σ ⋙ M ≅ map q ⋙ sliceExtensionTotalComparison H)
    (E : D ⥤ T) (R : T ⥤ H.CoGrothendieck) (v : E ⋙ R ≅ M)
    (t : H.CoGrothendieck)
    (s : map p ⋙ sliceExtensionTotalComparison H ⟶ (Functor.const _).obj t)
    (V : C) (x : F.obj ⟨op V⟩) (y : B.obj ⟨op V⟩) (b : V ⟶ t.base.left)
    (r : (σ ⋙ E ⋙ R).obj ⟨V,x⟩ ⟶ t)
    (hv : (totalProj H).IsHomLift (𝟙 V) (v.hom.app (σ.obj ⟨V,x⟩)))
    (hu : (totalProj H).IsHomLift (𝟙 V) (u.hom.app ⟨V,x⟩))
    (hr : (totalProj H).IsHomLift b r)
    (hs : (totalProj H).IsHomLift b (s.app ⟨V,y⟩)) :
    ∃ i : (q.app ⟨op V⟩).toFunctor.obj x ≅ (p.app ⟨op V⟩).toFunctor.obj y,
      (mixedCanonicalTorsorMapGen q p σ (sliceExtensionTotalComparison H) M u.hom E R
        v.hom t s).app ⟨V,⟨x,y,i⟩⟩ = r := by
  let a := v.app (σ.obj ⟨V,x⟩)
  let d := u.app ⟨V,x⟩
  have ha₀ : (totalProj H).IsHomLift (Iso.refl V).hom a.hom := hv
  have hd₀ : (totalProj H).IsHomLift (Iso.refl V).hom d.hom := hu
  have ha : (totalProj H).IsHomLift (𝟙 V) a.inv :=
    IsHomLift.inv_lift_inv (totalProj H) (Iso.refl V) a
  have hd : (totalProj H).IsHomLift (𝟙 V) d.inv :=
    IsHomLift.inv_lift_inv (totalProj H) (Iso.refl V) d
  have hm : (totalProj H).IsHomLift b (d.inv ≫ a.inv ≫ r) := by
    have : (totalProj H).IsHomLift b (a.inv ≫ r) :=
      IsHomLift.comp_lift_id_left (totalProj H) b r a.inv
    exact IsHomLift.comp_lift_id_left (totalProj H) b _ d.inv
  obtain ⟨i,hi⟩ := torsorVerticalFactor H hH ((q.app ⟨op V⟩).toFunctor.obj x)
    ((p.app ⟨op V⟩).toFunctor.obj y) t b _ (s.app ⟨V,y⟩) hm hs
  refine ⟨i,?_⟩
  rw [mixedCanonicalTorsorMapGen_app]
  exact (congrArg (fun m => a.hom ≫ d.hom ≫ m) hi).trans
    (by rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc])

end HodgeAtoms.Stack
