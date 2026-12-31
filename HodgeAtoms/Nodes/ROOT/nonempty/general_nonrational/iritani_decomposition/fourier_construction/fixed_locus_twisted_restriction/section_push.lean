module

public import Mathlib.CategoryTheory.Adjunction.Unique

public section
open CategoryTheory
namespace HodgeAtoms.Stack

variable {M C : Type*} [Category* M] [Category* C]
    {k k' : C ⥤ C} (K : k ⊣ k')
    {z : C ⥤ M} {z' : M ⥤ C} (Z : z ⊣ z') (s : z ≅ k ⋙ z)

/-- Restriction to a fixed section intertwines the two actions, with the
action on the node transported back along the right adjoint comparison. -/
theorem bigJFixed_section_intertwine {X : C} {W : M}
    (x : k.obj X ⟶ X) (l : z.obj X ⟶ W) (b : W ⟶ W)
    (h : l ≫ b = s.hom.app X ≫ z.map x ≫ l) :
    let r := ((K.comp Z).ofNatIsoLeft s.symm).rightAdjointUniq Z
    Z.homEquiv _ _ l ≫ z'.map b ≫ r.inv.app W =
      K.homEquiv _ _ x ≫ k'.map (Z.homEquiv _ _ l) := by
  intro r
  let m := Z.homEquiv _ _ l
  let n := K.homEquiv _ _ x
  have hm : z.map m ≫ Z.counit.app W = l := (Z.homEquiv _ _).symm_apply_apply _
  have hn : k.map n ≫ K.counit.app X = x := (K.homEquiv _ _).symm_apply_apply _
  have hr : z.map (r.hom.app W) ≫ Z.counit.app W =
      s.hom.app _ ≫ z.map (K.counit.app (z'.obj W)) ≫ Z.counit.app W := by
    rw [← K.comp_counit_app Z W]
    exact Adjunction.rightAdjointUniq_hom_app_counit _ Z W
  apply (cancel_mono (r.hom.app W)).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  apply (Z.homEquiv _ _).symm.injective
  change z.map (m ≫ z'.map b) ≫ Z.counit.app W =
    z.map ((n ≫ k'.map m) ≫ r.hom.app W) ≫ Z.counit.app W
  erw [z.map_comp m (z'.map b),z.map_comp (n ≫ k'.map m) (r.hom.app W),Category.assoc,Z.counit_naturality b,← Category.assoc,hm,h,
    Category.assoc,hr,← Category.assoc (z.map (n ≫ k'.map m)),s.hom.naturality]
  simp only [Functor.comp_map,Functor.map_comp,Category.assoc]
  erw [← Category.assoc (z.map (k.map (k'.map m))),← z.map_comp,K.counit_naturality,
    z.map_comp,Category.assoc,hm,← Category.assoc (z.map (k.map n)),← z.map_comp,hn]

/-- Evaluation identifies the pushforward of the fixed-section action
with the original action on its coefficient. -/
theorem bigJFixed_section_push {a : M ⥤ C} {a' : C ⥤ M} (A : a ⊣ a')
    (e : a ≅ a ⋙ k) (u : 𝟭 M ≅ a ⋙ z)
    (h : ∀ W, s.hom.app (a.obj W) = z.map (e.hom.app W))
    {W : M} (b : W ⟶ W) :
    let p := ((A.comp K).ofNatIsoLeft e.symm).rightAdjointUniq A
    let r := ((K.comp Z).ofNatIsoLeft s.symm).rightAdjointUniq Z
    let val := u.hom.app (a'.obj (z'.obj W)) ≫ z.map (A.counit.app (z'.obj W)) ≫ Z.counit.app W
    a'.map (z'.map b ≫ r.inv.app W) ≫ p.hom.app (z'.obj W) ≫ val = val ≫ b := by
  intro p r val
  let X := z'.obj W
  let v := z'.map b ≫ r.inv.app W
  have hp : a.map (p.hom.app X) ≫ A.counit.app X =
      e.hom.app _ ≫ k.map (A.counit.app (k'.obj X)) ≫ K.counit.app X := by
    rw [← A.comp_counit_app K X]
    exact Adjunction.rightAdjointUniq_hom_app_counit _ A X
  have hr : z.map (r.hom.app W) ≫ Z.counit.app W =
      s.hom.app _ ≫ z.map (K.counit.app X) ≫ Z.counit.app W := by
    rw [← K.comp_counit_app Z W]
    exact Adjunction.rightAdjointUniq_hom_app_counit _ Z W
  let m := a'.map v ≫ p.hom.app X
  have hv : z.map (a.map m) ≫ z.map (A.counit.app X) ≫ Z.counit.app W =
      z.map (A.counit.app X) ≫ Z.counit.app W ≫ b := by
    rw [← Category.assoc, ← z.map_comp]
    dsimp only [m]
    erw [a.map_comp, Category.assoc, hp, ← Category.assoc, e.hom.naturality]
    simp only [Functor.comp_map,Category.assoc]
    erw [← Category.assoc (k.map (a.map (a'.map v))), ← k.map_comp, A.counit_naturality v]
    rw [z.map_comp, ← h, k.map_comp, z.map_comp, z.map_comp]
    simp only [Category.assoc,← Functor.comp_map k z, ← s.hom.naturality_assoc]
    erw [← hr, ← Category.assoc (z.map v), ← z.map_comp]
    simp only [v, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact congrArg (z.map (A.counit.app X) ≫ ·) (Z.counit_naturality b)
  change a'.map v ≫ p.hom.app X ≫ val = val ≫ b
  rw [← Category.assoc]
  change m ≫ u.hom.app _ ≫ _ = _
  rw [← Category.assoc,← Functor.id_map m,u.hom.naturality, Category.assoc]
  exact (congrArg (u.hom.app _ ≫ ·) hv).trans (by simp only [val, X, Category.assoc])

end HodgeAtoms.Stack
