module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Read a section of the pulled back ideal as a cotangent class over the
ambient quotient, with its normalization on sections of the original ideal. -/
theorem coneSpecialization_outerCotangent {U P : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] :
    let I := RingHom.ker i.appTop.hom
    ∃ e : Γ(((Scheme.Modules.pullback i).obj i.ker.sheaf), ⊤) ≃+ I.Cotangent,
      (∀ (r : Γ(P, ⊤)) x, e ((show Γ(U, ⊤) from i.appTop r) • x) = r • e x) ∧
      ∀ d : Γ(i.ker.sheaf, ⊤), I.cotangentToQuotientSquare
        (e (i.pullbackSections i.ker.sheaf ⊤ d)) = Ideal.Quotient.mk (I ^ 2) (show Γ(P, ⊤) from i.ker.sheafι.app ⊤ d) := by
  intro I
  unfold I
  rw [i.ker_appTop_eq_ideal_ker]
  let K := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
  obtain ⟨e, he, hd⟩ := regularSpecialization_conormalSections i
  let f := i.conormalObjIsoPullbackKer
  let t : Γ(((Scheme.Modules.pullback i).obj i.ker.sheaf), ⊤) ≃+ Γ(i.conormal.obj, ⊤) :=
    { toFun := Scheme.Modules.Hom.app f.inv ⊤
      invFun := Scheme.Modules.Hom.app f.hom ⊤
      left_inv := by
        intro x
        change Scheme.Modules.Hom.app (f.inv ≫ f.hom) ⊤ x = x
        rw [f.inv_hom_id]
        rfl
      right_inv := by
        intro x
        change Scheme.Modules.Hom.app (f.hom ≫ f.inv) ⊤ x = x
        rw [f.hom_inv_id]
        rfl
      map_add' := by intros; apply map_add }
  refine ⟨t.trans e.symm, ?_, ?_⟩
  · intro r x
    apply e.injective
    rw [AddEquiv.trans_apply, AddEquiv.trans_apply, e.apply_symm_apply, he, e.apply_symm_apply]
    apply Scheme.Modules.Hom.app_smul
  · intro d
    let x : K := ⟨i.ker.sheafι.app ⊤ d,
      (i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top P⟩).le (i.ker.sheafι_app_mem ⊤ d)⟩
    have hx := hd x
    change e (K.toCotangent x) = t
      (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk _ (i.ker.sheafι_app_mem ⊤ d))) at hx
    rw [i.ker.sectionMk_sheafι_app] at hx
    rw [AddEquiv.trans_apply, ← hx, e.symm_apply_apply]
    rfl

end HodgeAtoms.Stack
