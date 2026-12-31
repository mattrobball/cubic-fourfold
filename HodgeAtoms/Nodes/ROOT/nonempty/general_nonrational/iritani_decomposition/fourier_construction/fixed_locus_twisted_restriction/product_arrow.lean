module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import StacksCore.CategoryTheory.Limits.Shapes.BinaryBiproducts

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Limits
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- Assemble two arrows on a termwise direct sum. The two test functors
record the isomorphism in degree zero and the epimorphism in degree minus one. -/
theorem bigJFixed_product_arrow
    {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [Preadditive C] [Preadditive D] [Preadditive A]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] [HasBinaryBiproducts A]
    (Q : C ⥤ D) [Q.Additive] (H K : D ⥤ A) [H.Additive] [K.Additive]
    {R S : C} {X Y L M T : D}
    (i : X ≅ Q.obj R) (j : Y ≅ Q.obj S) (p : X ⟶ L) (q : Y ⟶ M)
    (a : L ⟶ T) (b : M ⟶ T)
    (hp : IsIso (H.map p)) (hq : IsIso (H.map q))
    (ep : Epi (K.map p)) (eq : Epi (K.map q))
    (hi : IsIso (H.map (biprod.desc a b))) (he : Epi (K.map (biprod.desc a b))) :
    ∃ f : Q.obj (R ⊞ S) ⟶ T,
      i.hom ≫ Q.map biprod.inl ≫ f = p ≫ a ∧
      j.hom ≫ Q.map biprod.inr ≫ f = q ≫ b ∧ IsIso (H.map f) ∧ Epi (K.map f) := by
  let u := i.inv ≫ p
  let v := j.inv ≫ q
  let d := biprod.desc (u ≫ a) (v ≫ b)
  have form (F : D ⥤ A) [F.Additive] :
      F.map d = (F.mapBiprod (Q.obj R) (Q.obj S)).hom ≫ biprod.map (F.map u) (F.map v) ≫
        (F.mapBiprod L M).inv ≫ F.map (biprod.desc a b) := by
    rw [biprod.mapBiprod_inv_map_desc, Stacks.CategoryTheory.Limits.biprod.map_desc,
      ← F.map_comp, ← F.map_comp, biprod.mapBiprod_hom_desc]
  refine ⟨(Q.mapBiprod R S).hom ≫ d, ?_, ?_, ?_, ?_⟩
  · have h : Q.map (biprod.inl : R ⟶ R ⊞ S) = biprod.inl ≫ (Q.mapBiprod R S).inv := by
      rw [Functor.mapBiprod_inv, biprod.inl_desc]
    rw [h, Category.assoc, Iso.inv_hom_id_assoc]
    simp [d,u]
  · have h : Q.map (biprod.inr : S ⟶ R ⊞ S) = biprod.inr ≫ (Q.mapBiprod R S).inv := by
      rw [Functor.mapBiprod_inv, biprod.inr_desc]
    rw [h, Category.assoc, Iso.inv_hom_id_assoc]
    simp [d,v]
  · rw [H.map_comp, form]
    dsimp only [u,v]
    rw [H.map_comp, H.map_comp]
    have hm : IsIso (biprod.map (H.map i.inv ≫ H.map p) (H.map j.inv ≫ H.map q)) :=
      (biprod.mapIso (asIso (H.map i.inv ≫ H.map p)) (asIso (H.map j.inv ≫ H.map q))).isIso_hom
    infer_instance
  · rw [K.map_comp, form]
    dsimp only [u,v]
    rw [K.map_comp, K.map_comp]
    infer_instance

end HodgeAtoms
