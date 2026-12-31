module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Evaluating a cotangent linearization in a common model gives the
inverse differential conjugated by the model comparison. This expression
does not depend on which group section realizes the translation. -/
theorem bigJFixed_target_conjugate {C D : Type*} [Category* C] [Category* D]
    (P A : C ⥤ D) (J : D ⥤ C) (I R : C ⥤ C)
    (p : P ⋙ J ≅ I) (a : A ⋙ J ≅ R) (e : I ≅ 𝟭 C)
    {K L : C} (φ : K ≅ L) (θ : P.obj L ≅ A.obj L) (d : R.obj L ⟶ L)
    (hd : a.hom.app L ≫ d = J.map θ.inv ≫ p.hom.app L ≫ e.hom.app L) :
    ∃ _ : IsIso d,
      p.inv.app K ≫ J.map (P.mapIso φ ≪≫ θ ≪≫ A.mapIso φ.symm).hom ≫ a.hom.app K =
        I.map φ.hom ≫ e.hom.app L ≫ inv d ≫ R.map φ.inv := by
  have hi : IsIso d := by
    have df : d = a.inv.app L ≫ J.map θ.inv ≫ p.hom.app L ≫ e.hom.app L := by
      rw [← hd, Iso.inv_hom_id_app_assoc]
    rw [df]
    infer_instance
  refine ⟨hi,?_⟩
  have hs : p.inv.app L ≫ J.map θ.hom ≫ a.hom.app L = e.hom.app L ≫ inv d := by
    apply (cancel_mono d).mp
    simp only [Category.assoc,hd,IsIso.inv_hom_id,Category.comp_id,
      ← J.map_comp_assoc,Iso.hom_inv_id,J.map_id,Category.id_comp,Iso.inv_hom_id_app_assoc]
  have hp := p.inv.naturality φ.hom
  have ha := a.hom.naturality φ.inv
  simp only [Functor.comp_map] at hp ha
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,J.map_comp,Category.assoc]
  rw [ha,← Category.assoc,← hp,Category.assoc,← Category.assoc _ (a.hom.app L),
    ← Category.assoc _ (J.map θ.hom ≫ a.hom.app L),hs,Category.assoc]

end HodgeAtoms.Stack
