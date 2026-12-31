module

import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap

public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The defining equation of a regular principal subscheme gives a basis
of the ideal sheaf, and therefore also of its restriction to the subscheme. -/
theorem bigJFixed_principal_section {R : Type} [CommRing R] (t : R) (ht : IsSMulRegular R t) :
    let I := Ideal.span ({t} : Set R)
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ x : Γ(i.ker.sheaf, ⊤),
      i.ker.sheafι.app ⊤ x = (Scheme.ΓSpecIso (.of R)).inv t ∧
      IsIso (i.ker.sheaf.unitHomEquivTop.symm x) ∧
      IsIso (((Scheme.Modules.pullback i).obj i.ker.sheaf).unitHomEquivTop.symm
        (i.pullbackSections i.ker.sheaf ⊤ x)) := by
  intro I i
  let P := Spec (.of R)
  let e := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have mem (a : R) : e a ∈ i.ker.sections ⊤ ↔ a ∈ I := by
    rw [i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top P⟩, ← i.ker_appTop_eq_ideal_ker]
    change i.appTop ((Scheme.ΓSpecIso (.of R)).inv a) = 0 ↔ _
    unfold i
    rw [Stacks.Hilbert.Chart.SpecMap_appTop_apply]
    change (Scheme.ΓSpecIso (.of (R ⧸ I))).inv (Ideal.Quotient.mk I a) = 0 ↔ _
    let c := (Scheme.ΓSpecIso (.of (R ⧸ I))).symm.commRingCatIsoToRingEquiv
    change c (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [← map_zero c, c.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let x := i.ker.sectionMk (e t) ((mem t).mpr (Ideal.subset_span rfl))
  let f := i.ker.sheaf.unitHomEquivTop.symm x
  have eq (r : Γ(P, ⊤)) : i.ker.sheafι.app ⊤ (f.val.app (op ⊤) r) = r * e t := by
    have h := Scheme.Modules.unitHomEquivTop_symm_val_app i.ker.sheaf x ⊤ r
    rw [show (⊤ : P.Opens).leTop = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id] at h
    refine (congrArg (i.ker.sheafι.app ⊤) h).trans ?_
    change i.ker.sheafι.app ⊤ (r • x) = _
    rw [Scheme.Modules.Hom.app_smul]
    exact congrArg (r * ·) (i.ker.sheafι_app_sectionMk _ _)
  have iso : IsIso f := by
    apply Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top
    constructor
    · intro r s h
      change Γ(P, ⊤) at r s
      change f.val.app (op ⊤) r = f.val.app (op ⊤) s at h
      have he := congrArg (i.ker.sheafι.app ⊤) h
      rw [eq, eq] at he
      apply e.symm.injective
      apply ht
      change t * e.symm r = t * e.symm s
      change (r : Γ(P, ⊤)) * e t = (s : Γ(P, ⊤)) * e t at he
      have h' := congrArg e.symm he
      rw [map_mul, map_mul, e.symm_apply_apply] at h'
      exact (mul_comm _ _).trans (h'.trans (mul_comm _ _))
    · intro y
      let a := e.symm (i.ker.sheafι.app ⊤ y)
      have ha : a ∈ I := (mem a).mp (by rw [show e a = _ from e.apply_symm_apply _]; exact i.ker.sheafι_app_mem ⊤ y)
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨e b, i.ker.sheafι_app_injective ⊤ ?_⟩
      change i.ker.sheafι.app ⊤ (f.val.app (op ⊤) (e b)) = _
      rw [eq, mul_comm, ← map_mul, ← hb]
      exact e.apply_symm_apply _
  refine ⟨x, i.ker.sheafι_app_sectionMk _ _, iso, ?_⟩
  rw [Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
  infer_instance

end HodgeAtoms
