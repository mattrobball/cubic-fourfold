module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Functor.EpiMono

@[expose] public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

/-- An invertible arrow in the total category has an invertible transport
component, even when the fibres themselves are arbitrary categories. -/
@[blueprint "pseudofunctor_grothendieck_invertible_component"]
theorem pseudofunctorGrothendieckInvertibleComponent {C : Type u₁} [Category.{v₁} C]
    {A : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} {X Y : A.Grothendieck} (f : X ⟶ Y) [IsIso f] :
    IsIso f.fiber := by
  have undo {P Q : A.Grothendieck} (u : P ⟶ Q) (v : Q ⟶ P) (h : u ≫ v = 𝟙 P) :
      IsIso ((A.map v.base.toLoc).toFunctor.map u.fiber ≫ v.fiber) := by
    have total : IsIso (u ≫ v).fiber := by
      rw [Pseudofunctor.Grothendieck.Hom.congr h]
      change IsIso (eqToHom _ ≫ (A.mapId ⟨P.base⟩).hom.toNatTrans.app P.fiber)
      exact ((eqToIso (by rw [h]; rfl)) ≪≫ (Cat.Hom.toNatIso (A.mapId ⟨P.base⟩)).app P.fiber).isIso_hom
    change IsIso ((A.mapComp u.base.toLoc v.base.toLoc).hom.toNatTrans.app P.fiber ≫
      (A.map v.base.toLoc).toFunctor.map u.fiber ≫ v.fiber) at total
    have : IsIso ((A.mapComp u.base.toLoc v.base.toLoc).hom.toNatTrans.app P.fiber) :=
      ((Cat.Hom.toNatIso (A.mapComp u.base.toLoc v.base.toLoc)).app P.fiber).isIso_hom
    exact IsIso.of_isIso_comp_left
      ((A.mapComp u.base.toLoc v.base.toLoc).hom.toNatTrans.app P.fiber) _
  let g := inv f
  let F := (A.map f.base.toLoc).toFunctor
  let G := (A.map g.base.toLoc).toFunctor
  have gf : g.base ≫ f.base = 𝟙 Y.base :=
    congrArg (fun v : Y ⟶ Y => v.base) (IsIso.inv_hom_id f)
  have comp : G ⋙ F ≅ 𝟭 (A.obj ⟨Y.base⟩) := by
    refine (Cat.Hom.toNatIso (A.mapComp g.base.toLoc f.base.toLoc)).symm ≪≫ ?_
    change (A.map (g.base ≫ f.base).toLoc).toFunctor ≅ _
    rw [gf]
    exact Cat.Hom.toNatIso (A.mapId ⟨Y.base⟩)
  have : G.Faithful := Functor.Faithful.of_comp_iso comp
  have i₀ : IsIso (G.map f.fiber ≫ g.fiber) := undo f g (IsIso.hom_inv_id f)
  have i₁ : IsIso (F.map g.fiber ≫ f.fiber) := undo g f (IsIso.inv_hom_id f)
  have : Mono f.fiber := G.mono_of_mono_map (mono_of_mono (G.map f.fiber) g.fiber)
  have : IsSplitEpi f.fiber := IsSplitEpi.mk'
    { section_ := inv (F.map g.fiber ≫ f.fiber) ≫ F.map g.fiber
      id := by rw [Category.assoc, IsIso.inv_hom_id] }
  exact isIso_of_mono_of_isSplitEpi _

end HodgeAtoms
