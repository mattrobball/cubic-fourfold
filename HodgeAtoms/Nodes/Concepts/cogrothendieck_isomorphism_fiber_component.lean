module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Functor.EpiMono

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

/-- An invertible change in a contravariant Grothendieck construction
induces an invertible arrow to the pullback in the source fibre. -/
@[blueprint "cogrothendieck_isomorphism_fiber_component"]
theorem coGrothendieckIsomorphismFiberComponent {C : Type u₁} [Category.{v₁} C]
    {A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂, u₂}} {X Y : A.CoGrothendieck} (f : X ⟶ Y) [IsIso f] :
    IsIso f.fiber := by
  have undo {P Q : A.CoGrothendieck} (m : P ⟶ Q) (n : Q ⟶ P) (h : m ≫ n = 𝟙 P) :
      IsIso (m.fiber ≫ (A.map m.base.op.toLoc).toFunctor.map n.fiber) := by
    have total : IsIso (m ≫ n).fiber := by
      rw [Pseudofunctor.CoGrothendieck.Hom.congr h]
      change IsIso ((A.mapId ⟨op P.base⟩).inv.toNatTrans.app P.fiber ≫ eqToHom _)
      exact ((Cat.Hom.toNatIso (A.mapId ⟨op P.base⟩)).symm.app P.fiber ≪≫
        eqToIso (by rw [h]; rfl)).isIso_hom
    let c := (Cat.Hom.toNatIso (A.mapComp n.base.op.toLoc m.base.op.toLoc)).symm.app P.fiber
    change IsIso (m.fiber ≫ (A.map m.base.op.toLoc).toFunctor.map n.fiber ≫ c.hom) at total
    rw [← Category.assoc] at total
    exact IsIso.of_isIso_comp_right _ c.hom
  let g := inv f
  let F := (A.map f.base.op.toLoc).toFunctor
  let G := (A.map g.base.op.toLoc).toFunctor
  have fg : f.base ≫ g.base = 𝟙 X.base :=
    congrArg (fun v : X ⟶ X => v.base) (IsIso.hom_inv_id f)
  have comp : G ⋙ F ≅ 𝟭 (A.obj ⟨op X.base⟩) := by
    refine (Cat.Hom.toNatIso (A.mapComp g.base.op.toLoc f.base.op.toLoc)).symm ≪≫ ?_
    change (A.map (f.base ≫ g.base).op.toLoc).toFunctor ≅ _
    rw [fg]
    exact Cat.Hom.toNatIso (A.mapId ⟨op X.base⟩)
  have : G.Faithful := Functor.Faithful.of_comp_iso comp
  have i₀ : IsIso (f.fiber ≫ F.map g.fiber) := undo f g (IsIso.hom_inv_id f)
  have i₁ : IsIso (g.fiber ≫ G.map f.fiber) := undo g f (IsIso.inv_hom_id f)
  have : Epi f.fiber := G.epi_of_epi_map (epi_of_epi g.fiber (G.map f.fiber))
  have : IsSplitMono f.fiber := IsSplitMono.mk'
    { retraction := F.map g.fiber ≫ inv (f.fiber ≫ F.map g.fiber)
      id := by rw [← Category.assoc, IsIso.hom_inv_id] }
  exact isIso_of_epi_of_isSplitMono _

end HodgeAtoms
