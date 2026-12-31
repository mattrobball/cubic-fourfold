module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

universe u v w z

/-- If a strong transformation between prestacks is bijective on morphisms between
pullbacks of a fixed pair of objects along a covering sieve, then it is bijective
on morphisms between the original pair of objects. -/
theorem homMap_bijective_of_sieve {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    [F.IsPrestack J] [G.IsPrestack J]
    (α : F ⟶ G) {U : C} (M N : F.obj ⟨op U⟩)
    {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ (V : C) (f : V ⟶ U), R f →
      Function.Bijective (fun y : (F.map f.op.toLoc).toFunctor.obj M ⟶
          (F.map f.op.toLoc).toFunctor.obj N =>
        (α.app ⟨op V⟩).toFunctor.map y)) :
    Function.Bijective (fun y : M ⟶ N => (α.app ⟨op U⟩).toFunctor.map y) := by
  -- Step 1: local bijectivity transfers from `α.app V` to `α.mapPullHom`.
  have hloc : ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Function.Bijective (fun y : (F.map f.op.toLoc).toFunctor.obj M ⟶
          (F.map f.op.toLoc).toFunctor.obj N => α.mapPullHom y) := by
    intro V f hf
    have hb := h V f hf
    let eM := α.naturalityObjIso f.op.toLoc M
    let eN := α.naturalityObjIso f.op.toLoc N
    have hfun : (fun y : (F.map f.op.toLoc).toFunctor.obj M ⟶
          (F.map f.op.toLoc).toFunctor.obj N => α.mapPullHom y) =
        fun y => eM.inv ≫ (α.app ⟨op V⟩).toFunctor.map y ≫ eN.hom := by
      funext y
      dsimp only [eM, eN]
      rw [mapPullHom_def]
      simp only [naturalityObjIso_inv, naturalityObjIso_hom]
    rw [hfun]
    constructor
    · intro y₁ y₂ hy
      dsimp only at hy
      apply hb.1
      have hy' := congrArg (fun k => eM.hom ≫ k ≫ eN.inv) hy
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id] using hy'
    · intro z
      obtain ⟨y, hy⟩ := hb.2 (eM.hom ≫ z ≫ eN.inv)
      refine ⟨y, ?_⟩
      dsimp only at hy ⊢
      rw [hy]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨?_, ?_⟩
  · -- Step 2: injectivity.
    intro y₁ y₂ hy
    dsimp only at hy
    apply IsPrestack.hom_ext (F := F) hR
    intro V f hf
    apply (hloc f hf).1
    simp only [mapPullHom_map, hy]
  · -- Step 3: surjectivity.
    intro z
    have hex : ∀ ⦃T : C⦄ (g : T ⟶ U), R g →
        ∃ y : (F.map g.op.toLoc).toFunctor.obj M ⟶ (F.map g.op.toLoc).toFunctor.obj N,
          α.mapPullHom y = (G.map g.op.toLoc).toFunctor.map z := by
      intro T g hg
      exact (hloc g hg).2 ((G.map g.op.toLoc).toFunctor.map z)
    choose s hs_map using hex
    have hs : ∀ ⦃T : C⦄ (g : T ⟶ U) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ U)
        (hg' : R g') (e : h ≫ g = g'), pullHom (s g hg) h g' g' e e = s g' hg' := by
      intro T g hg T' h g' hg' e
      apply (hloc g' hg').1
      dsimp only
      rw [mapPullHom_pullHom, hs_map g hg]
      rw [pullHom_map]
      exact (hs_map g' hg').symm
    obtain ⟨y, hy⟩ := IsPrestack.exists_map_eq (F := F) hR s hs
    refine ⟨y, ?_⟩
    dsimp only
    apply IsPrestack.hom_ext (F := G) hR
    intro T g hg
    rw [← mapPullHom_map, hy g hg, hs_map g hg]

end HodgeAtoms.Stack
