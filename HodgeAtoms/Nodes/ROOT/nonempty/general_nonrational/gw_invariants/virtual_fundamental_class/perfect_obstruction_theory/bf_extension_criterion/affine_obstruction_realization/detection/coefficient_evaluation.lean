module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Yoneda

open CategoryTheory
namespace HodgeAtoms.Stack
universe a b c
/-- Choose an evaluation once, before the thickening is known. Any universal
coefficient map upstairs then determines the unique compatible identification. -/
public theorem affineObstruction_coefficient_evaluation
    {C : Type a} {D : Type b} [Category.{c} C] [Category.{c} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {M : C} {N : D} (e : M ≅ G.obj N) :
    ∃ v : F.obj M ⟶ N, ∀ (I : C) (B : D) (k : F.obj I ⟶ B),
      (∀ Z, Function.Bijective (fun g : Z ⟶ I => F.map g ≫ k)) →
      ∀ d : B ≅ N, ∃! u : I ≅ M, F.map u.hom ≫ v = k ≫ d.hom := by
  let v := (adj.homEquiv M N).symm e.hom
  refine ⟨v, ?_⟩
  intro I B k hk d
  have hi : IsIso (adj.homEquiv I B k) := by
    apply isIso_of_yoneda_map_bijective
    intro Z
    have h := (adj.homEquiv Z B).bijective.comp (hk Z)
    simpa only [Function.comp_def, adj.homEquiv_naturality_left] using h
  let u := asIso (adj.homEquiv I B k) ≪≫ G.mapIso d ≪≫ e.symm
  have he : adj.homEquiv M N v = e.hom := (adj.homEquiv M N).apply_symm_apply _
  have eq : ∀ g : I ≅ M, F.map g.hom ≫ v = k ≫ d.hom ↔
      g.hom ≫ e.hom = adj.homEquiv I B k ≫ G.map d.hom := by
    intro g
    rw [← (adj.homEquiv I N).injective.eq_iff, adj.homEquiv_naturality_left,
      adj.homEquiv_naturality_right, he]
  have hu : u.hom ≫ e.hom = adj.homEquiv I B k ≫ G.map d.hom := by
    simp only [u, Iso.trans_hom, asIso_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨u, (eq u).mpr hu, fun g hg => Iso.ext ((cancel_mono e.hom).mp
    (((eq g).mp hg).trans hu.symm))⟩

end HodgeAtoms.Stack
