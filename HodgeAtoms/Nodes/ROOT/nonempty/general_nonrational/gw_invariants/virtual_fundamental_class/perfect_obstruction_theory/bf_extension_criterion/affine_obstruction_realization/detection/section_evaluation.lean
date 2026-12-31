module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

open CategoryTheory
namespace HodgeAtoms.Stack

universe a b c

/-- Given an adjunction `F ⊣ H` and a natural isomorphism `G ⋙ H ≅ 𝟭 C`, there is a
natural transformation `v : F ⟶ G` whose component at `M` is chosen through the
adjunction from the inverse component of the isomorphism, and postcomposition with
`v.app M` after `F` is a bijection `(Z ⟶ M) ≃ (F.obj Z ⟶ G.obj M)`. -/
public theorem affineObstruction_section_evaluation
    {C : Type a} {D : Type b} [Category.{c} C] [Category.{c} D]
    {F G : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) (e : G ⋙ H ≅ 𝟭 C) :
    ∃ v : F ⟶ G, ∀ (M Z : C),
      Function.Bijective (fun g : Z ⟶ M => F.map g ≫ v.app M) := by
  let vApp : ∀ M : C, F.obj M ⟶ G.obj M :=
    fun M => (adj.homEquiv M (G.obj M)).symm (e.inv.app M)
  have hvApp : ∀ M : C, adj.homEquiv M (G.obj M) (vApp M) = e.inv.app M :=
    fun M => (adj.homEquiv M (G.obj M)).apply_symm_apply _
  have vnat : ∀ {X Y : C} (f : X ⟶ Y),
      F.map f ≫ vApp Y = vApp X ≫ G.map f := by
    intro X Y f
    apply (adj.homEquiv X (G.obj Y)).injective
    rw [adj.homEquiv_naturality_left, hvApp Y, adj.homEquiv_naturality_right, hvApp X]
    simpa using (e.inv.naturality f)
  refine ⟨{ app := vApp, naturality := fun {X Y} f => vnat f }, ?_⟩
  intro M Z
  have hpost : Function.Bijective (fun g : Z ⟶ M => g ≫ e.inv.app M) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun k => k ≫ e.hom.app M, ?_, ?_⟩
    · intro g
      simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
    · intro k
      simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hmap : (fun g : Z ⟶ M => F.map g ≫ vApp M) =
      (adj.homEquiv Z (G.obj M)).symm ∘ (fun g : Z ⟶ M => g ≫ e.inv.app M) := by
    funext g
    apply (adj.homEquiv Z (G.obj M)).injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_left, hvApp M]
  rw [hmap]
  exact (adj.homEquiv Z (G.obj M)).symm.bijective.comp hpost

end HodgeAtoms.Stack
