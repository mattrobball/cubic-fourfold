module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- Any two cochain maps of two-term finite locally free étale complexes that agree in the
derived category are homotopic. -/
@[blueprint "affine_etale_presentation_homotopy_hom_unique"]
theorem affine_etale_presentation_homotopy_hom_unique
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    ∀ f g : P ⟶ P', Q.map f = Q.map g → Nonempty (Homotopy f g) := by
  have key : ∀ f g : P ⟶ P', DerivedCategory.Q.map f = DerivedCategory.Q.map g →
      Nonempty (Homotopy f g) := by
    intro f g hfg
    have hQsub : DerivedCategory.Q.map (f - g) = 0 := by
      rw [Functor.map_sub, hfg, sub_self]
    have hK0 : DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f - g)) = 0 := by
      have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (f - g)
      rw [hQsub, comp_zero] at hnat
      have h2 : DerivedCategory.Qh.map
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f - g)) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app P' =
          0 ≫ (DerivedCategory.quotientCompQhIso _).hom.app P' := by
        rw [zero_comp]
        exact hnat
      exact (cancel_mono ((DerivedCategory.quotientCompQhIso _).hom.app P')).mp h2
    obtain ⟨Qmid, hQmid, u, v, huv⟩ :=
      ((HomotopyCategory.subcategoryAcyclic _).factorsThrough_iff _).mp
        ((ObjectProperty.TrWLocalization.map_eq_zero_iff_factorsThrough
          (HomotopyCategory.subcategoryAcyclic _) DerivedCategory.Qh
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f - g))).mp hK0)
    set R : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ := Qmid.as with hRdef
    have hRacyc : R.Acyclic :=
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic R).mp hQmid
    have hRex : ∀ i : ℤ, R.ExactAt i := fun i => hRacyc i
    obtain ⟨a, ha⟩ : ∃ a : P ⟶ R,
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map a = u :=
      ⟨_, Functor.map_preimage _ u⟩
    obtain ⟨b, hbmap⟩ : ∃ b : R ⟶ P',
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map b = v :=
      ⟨_, Functor.map_preimage (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
        (v : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj R ⟶
          (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P')⟩
    have hab : Homotopy (a ≫ b) (f - g) := by
      apply HomotopyCategory.homotopyOfEq
      rw [Functor.map_comp, ha, hbmap, huv]
    have hrel01 : (ComplexShape.up ℤ).Rel (0 : ℤ) 1 := by simp
    have hrelm10 : (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 := by simp
    have hrelm2m1 : (ComplexShape.up ℤ).Rel (-2 : ℤ) (-1) := by simp
    have ha0 : a.f 0 ≫ R.d 0 1 = 0 := by
      rw [a.comm 0 1]
      have hz : a.f 1 = 0 := (hP 1 (by norm_num) (by norm_num)).eq_of_src _ _
      rw [hz, comp_zero]
    have hb : R.d (-2) (-1) ≫ b.f (-1) = 0 := by
      rw [← b.comm (-2) (-1)]
      have hz : b.f (-2) = 0 := (hP' (-2) (by norm_num) (by norm_num)).eq_of_tgt _ _
      rw [hz, zero_comp]
    haveI : IsIso (R.opcyclesToCycles (-1) 0) :=
      R.isIso_opcyclesToCycles hrelm10 (hRex (-1)) (hRex 0)
    set lift : P.X 0 ⟶ R.cycles 0 := R.liftCycles' (a.f 0) 1 hrel01 ha0 with hlift
    set desc : R.opcycles (-1) ⟶ P'.X (-1) :=
      R.descOpcycles' (b.f (-1)) (-2) hrelm2m1 hb with hdesc
    set s0 : P.X 0 ⟶ P'.X (-1) :=
      lift ≫ inv (R.opcyclesToCycles (-1) 0) ≫ desc with hs0
    have hlift_i : lift ≫ R.iCycles 0 = a.f 0 := by
      rw [hlift]
      exact R.liftCycles_i _ _ _ _
    have hpdesc : R.pOpcycles (-1) ≫ desc = b.f (-1) := by
      rw [hdesc]
      exact R.p_descOpcycles _ _ _ _
    have hA : a.f 0 ≫ b.f 0 = s0 ≫ P'.d (-1) 0 := by
      have hdesc_d : desc ≫ P'.d (-1) 0 =
          R.opcyclesToCycles (-1) 0 ≫ R.iCycles 0 ≫ b.f 0 := by
        apply (cancel_epi (R.pOpcycles (-1))).mp
        calc R.pOpcycles (-1) ≫ (desc ≫ P'.d (-1) 0)
            = b.f (-1) ≫ P'.d (-1) 0 := by simp only [← Category.assoc, hpdesc]
          _ = R.d (-1) 0 ≫ b.f 0 := b.comm (-1) 0
          _ = R.pOpcycles (-1) ≫ R.opcyclesToCycles (-1) 0 ≫ R.iCycles 0 ≫ b.f 0 := by
              rw [R.pOpcycles_opcyclesToCycles_iCycles_assoc]
      have hs0d : s0 ≫ P'.d (-1) 0 = a.f 0 ≫ b.f 0 := by
        calc s0 ≫ P'.d (-1) 0
            = lift ≫ inv (R.opcyclesToCycles (-1) 0) ≫ (desc ≫ P'.d (-1) 0) := by
              rw [hs0]
              simp only [Category.assoc]
          _ = lift ≫ inv (R.opcyclesToCycles (-1) 0) ≫
                (R.opcyclesToCycles (-1) 0 ≫ R.iCycles 0 ≫ b.f 0) := by rw [hdesc_d]
          _ = lift ≫ R.iCycles 0 ≫ b.f 0 := by
              simp only [IsIso.inv_hom_id_assoc]
          _ = a.f 0 ≫ b.f 0 := by
              rw [← Category.assoc, hlift_i]
      exact hs0d.symm
    have hB : a.f (-1) ≫ b.f (-1) = P.d (-1) 0 ≫ s0 := by
      have hmid : P.d (-1) 0 ≫ lift =
          a.f (-1) ≫ R.pOpcycles (-1) ≫ R.opcyclesToCycles (-1) 0 := by
        apply (cancel_mono (R.iCycles 0)).mp
        calc (P.d (-1) 0 ≫ lift) ≫ R.iCycles 0
            = P.d (-1) 0 ≫ a.f 0 := by rw [Category.assoc, hlift_i]
          _ = a.f (-1) ≫ R.d (-1) 0 := (a.comm (-1) 0).symm
          _ = (a.f (-1) ≫ R.pOpcycles (-1) ≫ R.opcyclesToCycles (-1) 0) ≫ R.iCycles 0 := by
              simp only [Category.assoc, R.pOpcycles_opcyclesToCycles_iCycles]
      have hds : P.d (-1) 0 ≫ s0 = a.f (-1) ≫ b.f (-1) := by
        calc P.d (-1) 0 ≫ s0
            = (P.d (-1) 0 ≫ lift) ≫ inv (R.opcyclesToCycles (-1) 0) ≫ desc := by
              rw [hs0]
              simp only [Category.assoc]
          _ = (a.f (-1) ≫ R.pOpcycles (-1) ≫ R.opcyclesToCycles (-1) 0) ≫
                inv (R.opcyclesToCycles (-1) 0) ≫ desc := by rw [hmid]
          _ = a.f (-1) ≫ R.pOpcycles (-1) ≫ desc := by
              simp only [Category.assoc, IsIso.hom_inv_id_assoc]
          _ = a.f (-1) ≫ b.f (-1) := by
              rw [hpdesc]
      exact hds.symm
    have hnull : Homotopy (a ≫ b) 0 := by
      let homS : ∀ i j : ℤ, P.X i ⟶ P'.X j := fun i j =>
        if h : i = 0 ∧ j = -1 then
          eqToHom (congrArg P.X h.1) ≫ s0 ≫ eqToHom (congrArg P'.X h.2.symm)
        else 0
      have hs0eq : homS 0 (-1) = s0 := by simp [homS]
      have hhomS_ne : ∀ {i j : ℤ}, ¬(i = 0 ∧ j = -1) → homS i j = 0 := by
        intro i j hij
        simp [homS, hij]
      refine ⟨homS, ?_, ?_⟩
      · intro i j hij
        apply hhomS_ne
        rintro ⟨rfl, rfl⟩
        simp at hij
      · intro i
        rw [HomologicalComplex.comp_f]
        by_cases hi0 : i = 0
        · subst hi0
          rw [dNext_eq homS hrel01, prevD_eq homS hrelm10, hs0eq,
            hhomS_ne (show ¬((1 : ℤ) = 0 ∧ (0 : ℤ) = -1) by simp)]
          simp only [comp_zero, zero_add, add_zero, HomologicalComplex.zero_f_apply]
          exact hA
        by_cases hi1 : i = -1
        · subst hi1
          rw [dNext_eq homS hrelm10, prevD_eq homS hrelm2m1, hs0eq,
            hhomS_ne (show ¬((-1 : ℤ) = 0 ∧ (-2 : ℤ) = -1) by simp)]
          simp only [zero_comp, add_zero, HomologicalComplex.zero_f_apply]
          exact hB
        · have hz : a.f i = 0 := (hP i hi1 hi0).eq_of_src _ _
          have hrel : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
          have hrelp : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
          have e1 : homS (i + 1) i = 0 := hhomS_ne (by
            rintro ⟨h1, -⟩
            apply hi1
            omega)
          have e2 : homS i (i - 1) = 0 := hhomS_ne (fun h => hi0 h.1)
          rw [dNext_eq homS hrel, prevD_eq homS hrelp, e1, e2, hz]
          simp
    have hfghom : Homotopy (f - g) 0 := hab.symm.trans hnull
    exact ⟨Homotopy.equivSubZero.symm hfghom⟩
  exact key

end HodgeAtoms
