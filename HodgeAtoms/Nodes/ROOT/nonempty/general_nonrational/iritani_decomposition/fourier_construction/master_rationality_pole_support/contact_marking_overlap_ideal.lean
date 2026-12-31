module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

public section

open AlgebraicGeometry CategoryTheory
open Scheme.Modules

namespace HodgeAtoms

universe u

/-- Two pullbacks cutting out the same Cartier marking have a canonical
comparison over the unit. All pulled-back powers still embed in the unit. -/
theorem contact_marking_overlap_ideal {V C : Scheme.{u}}
    (J : C.IdealSheafData) (hJ : J.IsEffectiveCartier) (p q : V ⟶ C)
    (h : J.comap p = J.comap q) (hq : (J.comap q).IsEffectiveCartier) :
    ∃ l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf,
      (∀ k : ℕ, Mono ((pullback q).map (J ^ k).sheafι)) ∧
      l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom := by
  have := J.isIso_pullbackSheafHom p hJ (h.symm ▸ hq)
  have := J.isIso_pullbackSheafHom q hJ hq
  let e := eqToIso (congrArg Scheme.IdealSheafData.sheaf h)
  refine ⟨asIso (J.pullbackSheafHom p) ≪≫ e ≪≫ (asIso (J.pullbackSheafHom q)).symm, ?_, ?_⟩
  · intro k
    have hk : ((J ^ k).comap q).IsEffectiveCartier := by
      rw [Scheme.IdealSheafData.comap_pow]
      exact TauCeti.isEffectiveCartier_pow hq k
    have := (J ^ k).isIso_pullbackSheafHom q (TauCeti.isEffectiveCartier_pow hJ k) hk
    suffices hm : Mono ((pullback q).map (J ^ k).sheafι ≫ (pullbackObjUnitIso q).hom) from
      mono_of_mono _ (pullbackObjUnitIso q).hom
    rw [← Scheme.IdealSheafData.pullbackSheafHom_sheafι]
    infer_instance
  have he : e.hom ≫ (J.comap q).sheafι = (J.comap p).sheafι := by
    unfold e
    generalize J.comap p = I at h ⊢
    subst I
    exact Category.id_comp _
  rw [← Scheme.IdealSheafData.pullbackSheafHom_sheafι,
    ← Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc, he]

end HodgeAtoms
