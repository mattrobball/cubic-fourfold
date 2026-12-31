module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! # `Spec A` is the limit of `Spec` of the finitely generated subalgebras of `A` -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- For an `R`-algebra `A`, the scheme `Spec A`, with its canonical maps to `Spec B`, is the limit
of the diagram of schemes `Spec B`, over the finitely generated `R`-subalgebras `B` of `A` ordered
by inclusion, with transition maps induced by the inclusions. -/
@[blueprint "def.stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras"]
theorem spec_isLimit_fg_subalgebras
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] :
    let D : {B : Subalgebra R A // B.FG}ᵒᵖ ⥤ Scheme.{u} :=
      { obj := fun B => Spec (.of B.unop.1)
        map := fun f => Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
        map_id := fun B => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
        map_comp := fun f g => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _) }
    let c : Cone D :=
      { pt := Spec (.of A)
        π :=
          { app := fun B => Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
            naturality := fun B C f => by
              dsimp
              rw [Category.id_comp, ← Spec.map_comp]
              rfl } }
    Nonempty (IsLimit c) := by
  intro D c
  classical
  -- The finitely generated subalgebras are directed under `⊔`.
  have : IsDirectedOrder {B : Subalgebra R A // B.FG} :=
    ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
      (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
  -- The diagram of finitely generated subalgebras with their inclusions.
  let G : {B : Subalgebra R A // B.FG} ⥤ CommRingCat :=
    { obj := fun B => CommRingCat.of ↥B.1
      map := fun {X Y} f => CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom
      map_id := fun B => by ext x; rfl
      map_comp := fun f g => by ext x; rfl }
  -- The cocone of inclusions into `A`.
  let cc : Cocone G :=
    { pt := CommRingCat.of A
      ι :=
        { app := fun B => CommRingCat.ofHom (B.1.val).toRingHom
          naturality := fun B C f => by ext x; rfl } }
  -- `A` is the colimit of its finitely generated subalgebras.
  have : Nonempty {B : Subalgebra R A // B.FG} := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  -- The forgetful functor reflects this filtered colimit.
  have : ReflectsColimit G (forget CommRingCat) := by
    have h1 : ReflectsFilteredColimits (forget CommRingCat) := inferInstance
    exact h1.reflects_filtered_colimits _ |>.reflectsColimit
  have hcc : IsColimit cc := by
    refine isColimitOfReflects (forget CommRingCat)
      (Types.FilteredColimit.isColimitOf' (G ⋙ forget CommRingCat)
        ((forget CommRingCat).mapCocone cc) ?_ ?_)
    · intro x
      exact ⟨⟨Algebra.adjoin R ({x} : Set A), ⟨{x}, by rw [Finset.coe_singleton]⟩⟩,
        ⟨x, Algebra.subset_adjoin rfl⟩, rfl⟩
    · intro i x y h
      refine ⟨i, 𝟙 i, ?_⟩
      simp only [CategoryTheory.Functor.map_id, types_id_apply]
      exact Subtype.ext h
  -- The given diagram is the image of `G` under `Spec`.
  have hD : (G.op ⋙ Scheme.Spec) = D :=
    CategoryTheory.Functor.ext (fun B => rfl)
      (fun X Y f => by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  -- `Spec` turns this colimit into the desired limit.
  have : PreservesLimit (G.op) Scheme.Spec :=
    ΓSpec.adjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit
  have key : IsLimit (Scheme.Spec.mapCone (coneOfCoconeUnop cc)) :=
    isLimitOfPreserves Scheme.Spec (isLimitConeOfCoconeUnop G.op hcc)
  -- The given cone is exactly this limit cone.
  have hc : IsLimit c := key
  exact ⟨hc⟩

end HodgeAtoms.Stack
