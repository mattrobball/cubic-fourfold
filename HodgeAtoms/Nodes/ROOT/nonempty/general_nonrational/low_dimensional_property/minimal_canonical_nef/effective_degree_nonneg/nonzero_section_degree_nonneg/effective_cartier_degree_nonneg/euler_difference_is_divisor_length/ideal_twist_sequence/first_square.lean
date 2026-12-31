module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

universe u

private lemma first_square_abstract {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C]
    {I : C} (inclusion : I ⟶ 𝟙_ C) [Mono inclusion] :
    (β_ ((ihom I).obj (𝟙_ C)) I).hom ≫ (ihom.ev I).app (𝟙_ C) ≫
        MonoidalClosed.curry' inclusion =
      (((ihom I).obj (𝟙_ C)) ◁ inclusion) ≫ (ρ_ ((ihom I).obj (𝟙_ C))).hom := by
  let E : C := (ihom I).obj (𝟙_ C)
  -- Because `inclusion : I ⟶ 𝟙_ C` is mono, `inclusion ▷ I ≫ λ_ I = I ◁ inclusion ≫ ρ_ I`.
  have h_symm : (inclusion ▷ I) ≫ (λ_ I).hom = (I ◁ inclusion) ≫ (ρ_ I).hom := by
    rw [← cancel_mono inclusion, Category.assoc, Category.assoc]
    rw [← leftUnitor_naturality, ← rightUnitor_naturality, ← whisker_exchange_assoc,
      unitors_equal]
  -- Uncurry both sides along `tensorLeft I ⊣ ihom I`.
  apply MonoidalClosed.uncurry_injective
  change (I ◁ ((β_ E I).hom ≫ (ihom.ev I).app (𝟙_ C) ≫
      MonoidalClosed.curry' inclusion)) ≫ (ihom.ev I).app (𝟙_ C) =
    (I ◁ ((E ◁ inclusion) ≫ (ρ_ E).hom)) ≫ (ihom.ev I).app (𝟙_ C)
  simp only [whiskerLeft_comp, Category.assoc]
  have hev : (I ◁ MonoidalClosed.curry' inclusion) ≫ (ihom.ev I).app (𝟙_ C) =
      (ρ_ I).hom ≫ inclusion := MonoidalClosed.uncurry_curry _
  rw [hev]
  have hnat : (I ◁ (ihom.ev I).app (𝟙_ C)) ≫ (ρ_ I).hom ≫ inclusion =
      (inclusion ▷ (I ⊗ E)) ≫ (λ_ (I ⊗ E)).hom ≫ (ihom.ev I).app (𝟙_ C) := by
    rw [← rightUnitor_naturality, ← Category.assoc]
    have hwx : I ◁ (ihom.ev I).app (𝟙_ C) ≫ inclusion ▷ 𝟙_ C =
        inclusion ▷ (I ⊗ E) ≫ 𝟙_ C ◁ (ihom.ev I).app (𝟙_ C) :=
      whisker_exchange inclusion ((ihom.ev I).app (𝟙_ C))
    rw [hwx, Category.assoc, ← unitors_equal, leftUnitor_naturality]
  rw [hnat]
  have h_lhs_fac : (inclusion ▷ (I ⊗ E)) ≫ (λ_ (I ⊗ E)).hom =
      (α_ I I E).inv ≫ (((inclusion ▷ I) ≫ (λ_ I).hom) ▷ E) := by
    rw [comp_whiskerRight, Iso.eq_inv_comp, ← associator_naturality_left_assoc,
      leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (inclusion ▷ (I ⊗ E)), h_lhs_fac, h_symm, comp_whiskerRight]
  simp only [Category.assoc]
  have h_coh :
      (I ◁ (β_ E I).hom) ≫ (α_ I I E).inv ≫ ((I ◁ inclusion) ▷ E) ≫ ((ρ_ I).hom ▷ E) =
      (I ◁ (E ◁ inclusion)) ≫ (I ◁ (ρ_ E).hom) := by
    calc (I ◁ (β_ E I).hom) ≫ (α_ I I E).inv ≫ ((I ◁ inclusion) ▷ E) ≫ ((ρ_ I).hom ▷ E)
        = (I ◁ (β_ E I).hom) ≫ (α_ I I E).inv ≫ ((I ◁ inclusion) ▷ E) ≫
            (α_ I (𝟙_ C) E).hom ≫ (I ◁ (λ_ E).hom) := by
          rw [MonoidalCategory.triangle]
      _ = (I ◁ (β_ E I).hom) ≫ (I ◁ (inclusion ▷ E)) ≫ (I ◁ (λ_ E).hom) := by
          rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id_assoc]
      _ = (I ◁ ((β_ E I).hom ≫ (inclusion ▷ E))) ≫ (I ◁ (λ_ E).hom) := by
          rw [← whiskerLeft_comp_assoc]
      _ = (I ◁ ((E ◁ inclusion) ≫ (β_ E (𝟙_ C)).hom)) ≫ (I ◁ (λ_ E).hom) := by
          rw [← BraidedCategory.braiding_naturality_right]
      _ = (I ◁ (E ◁ inclusion)) ≫ (I ◁ ((β_ E (𝟙_ C)).hom ≫ (λ_ E).hom)) := by
          rw [whiskerLeft_comp, Category.assoc, ← whiskerLeft_comp]
      _ = (I ◁ (E ◁ inclusion)) ≫ (I ◁ (ρ_ E).hom) := by
          simp
  simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev I).app (𝟙_ C)) h_coh

/-- For an invertible ideal sheaf, evaluation followed by the canonical section induced by the
ideal inclusion agrees with tensoring that inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.first_square"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.first_square»
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let E : X.Modules := SheafOfModules.dual (R := X.sheaf) I.toModules
    let inclusion : I.toModules ⟶ OX :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let first : OX ⟶ E := MonoidalClosed.curry' inclusion
    (tensorLeft E).map (HodgeAtoms.sheafToModulesIso I).hom ≫
        (β_ E I.toModules).hom ≫ (ihom.ev I.toModules).app OX ≫ first =
      (tensorLeft E).map I.sheafι ≫ (ρ_ E).hom := by
  let _ := hI
  intro OX E inclusion first
  have h_inc : (HodgeAtoms.sheafToModulesIso I).hom ≫ inclusion = I.sheafι := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  have hmono_inc : Mono inclusion := by
    have h_eq : inclusion = (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι := by
      have h1 : (HodgeAtoms.sheafToModulesIso I).inv ≫
          ((HodgeAtoms.sheafToModulesIso I).hom ≫ inclusion) =
          (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι := congrArg _ h_inc
      exact (Iso.inv_hom_id_assoc (HodgeAtoms.sheafToModulesIso I) inclusion).symm.trans h1
    rw [h_eq]
    infer_instance
  have h_map : (tensorLeft E).map I.sheafι =
      (tensorLeft E).map (HodgeAtoms.sheafToModulesIso I).hom ≫
        (tensorLeft E).map inclusion := by
    have h1 := congrArg (tensorLeft E).map h_inc
    exact h1.symm.trans ((tensorLeft E).map_comp _ _)
  have h_abs : (β_ E I.toModules).hom ≫ (ihom.ev I.toModules).app OX ≫ first =
      (tensorLeft E).map inclusion ≫ (ρ_ E).hom :=
    first_square_abstract (C := X.Modules) inclusion
  exact (congrArg ((tensorLeft E).map (HodgeAtoms.sheafToModulesIso I).hom ≫ ·) h_abs).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ_ E).hom) h_map.symm))

end HodgeAtoms
