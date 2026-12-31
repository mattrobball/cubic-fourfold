module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

/-- The projection map identifies the adjunction unit with the tensor product of the
transpose of the monoidal unit and the identity. -/
theorem splitMono_unit_of_projection {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {L : C ⥤ D} [L.Monoidal] {R : D ⥤ C}
    (adj : L ⊣ R) (K : C)
    (hs : Nonempty (SplitMono (adj.homEquiv (𝟙_ C) (𝟙_ D) (η L))))
    (hp : IsIso (adj.homEquiv (R.obj (𝟙_ D) ⊗ K) (𝟙_ D ⊗ L.obj K)
      (δ L (R.obj (𝟙_ D)) K ≫ tensorHom (adj.counit.app (𝟙_ D)) (𝟙 (L.obj K))))) :
    Nonempty (SplitMono (adj.unit.app K)) := by
  let a := adj.homEquiv (𝟙_ C) (𝟙_ D) (η L)
  let g := δ L (R.obj (𝟙_ D)) K ≫ tensorHom (adj.counit.app (𝟙_ D)) (𝟙 (L.obj K))
  haveI : IsIso (adj.homEquiv (R.obj (𝟙_ D) ⊗ K) (𝟙_ D ⊗ L.obj K) g) := hp
  let e := asIso (adj.homEquiv (R.obj (𝟙_ D) ⊗ K) (𝟙_ D ⊗ L.obj K) g) ≪≫ R.mapIso (λ_ (L.obj K))
  have ha : L.map a ≫ adj.counit.app (𝟙_ D) = η L :=
    (adj.homEquiv_counit _ _ a).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have h : (λ_ K).inv ≫ a ▷ K ≫ e.hom = adj.unit.app K := by
    change (λ_ K).inv ≫ a ▷ K ≫ adj.homEquiv (R.obj (𝟙_ D) ⊗ K) (𝟙_ D ⊗ L.obj K) g ≫ R.map (λ_ (L.obj K)).hom = _
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left,
      ← adj.homEquiv_naturality_left]
    dsimp only [g]
    rw [tensorHom_id, Category.assoc, ← δ_natural_left_assoc, ← Category.assoc
      (L.map a ▷ L.obj K), ← comp_whiskerRight, ha, left_unitality_hom,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id (adj.unit.app K)
  obtain ⟨s⟩ := hs
  have t : SplitMono (a ▷ K) :=
    ⟨s.retraction ▷ K, by
      dsimp only [a]
      rw [← comp_whiskerRight, s.id, id_whiskerRight]⟩
  have l : SplitMono (λ_ K).inv := ⟨_, (λ_ K).inv_hom_id⟩
  rw [← h]
  exact ⟨l.comp (t.comp ⟨_, e.hom_inv_id⟩)⟩

end HodgeAtoms.Stack
