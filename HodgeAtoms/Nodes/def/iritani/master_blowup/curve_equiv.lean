module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- Canonical additive equivalence between the numerical curve group `N₁(W)` of the sealed
master blowup `W = masterBlowup X I` over a field `K` (with the structure morphism of `W`
over `Spec K` proper) and `N₁(Bl_{C(X,I)}(X ×_K ℙ¹_K))`, induced by `masterBlowup_left`
and `masterBlowup_hom`. -/
def masterBlowupCurveEquiv {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (I : X.left.IdealSheafData)
    [hW : IsProper (masterBlowup X I).hom] :
    letI : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X I
    (oneCycleGroup (masterBlowup X I).left ⧸
      (⨅ L : InvertibleSheaf (masterBlowup X I).left,
        (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
    (oneCycleGroup (masterBlowupCentre X I).blowUp ⧸
      (⨅ L : InvertibleSheaf (masterBlowupCentre X I).blowUp,
        (oneCyclePairing ((masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) L).ker)) :=
  let hBl : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X I
  let hPair : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
      Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =
      ⟨(masterBlowupCentre X I).blowUp,
        (masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom,
        ⟨hBl⟩⟩ := by
    have haux : ∀ {A B : Scheme} (hL : A = B)
        (fA : A ⟶ Spec (CommRingCat.of K)) (fB : B ⟶ Spec (CommRingCat.of K))
        (hA : IsProper fA) (hB : IsProper fB)
        (hH : fA = eqToHom hL ≫ fB),
        (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =
          ⟨B, fB, ⟨hB⟩⟩ := by
      rintro A _ rfl fA fB hA hB hH
      rw [eqToHom_refl, Category.id_comp] at hH
      subst hH
      rfl
    exact haux (masterBlowup_left X I) _ _ hW hBl
      (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
  Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =>
    (oneCycleGroup (masterBlowup X I).left ⧸
      (⨅ L : InvertibleSheaf (masterBlowup X I).left,
        (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
    (oneCycleGroup Y.1 ⧸
      (⨅ L : InvertibleSheaf Y.1, (@oneCyclePairing K _ Y.1 Y.2.1 Y.2.2.down L).ker)))
    (AddEquiv.refl _) hPair

/-- `masterBlowupCurveEquiv` preserves membership in the monoid of effective numerical curve
classes. -/
theorem masterBlowupCurveEquiv_mem_effective {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (I : X.left.IdealSheafData)
    [hW : IsProper (masterBlowup X I).hom]
    {d} (hd : d ∈ effectiveNumericalCurveClasses (masterBlowup X I).hom) :
    letI : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X I
    masterBlowupCurveEquiv X I d ∈
      effectiveNumericalCurveClasses ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) := by
  let hBl : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X I
  have haux : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f))
      (hY : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) = Y)
      (hd : d ∈ effectiveNumericalCurveClasses (masterBlowup X I).hom),
      (Eq.ndrec (motive := fun (Z : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =>
        (oneCycleGroup (masterBlowup X I).left ⧸
          (⨅ L : InvertibleSheaf (masterBlowup X I).left,
            (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
        (oneCycleGroup Z.1 ⧸
          (⨅ L : InvertibleSheaf Z.1, (@oneCyclePairing K _ Z.1 Z.2.1 Z.2.2.down L).ker)))
        (AddEquiv.refl _) hY) d ∈ @effectiveNumericalCurveClasses K _ Y.1 Y.2.1 Y.2.2.down := by
    rintro Y rfl hd
    exact hd
  exact haux ⟨(masterBlowupCentre X I).blowUp,
      (masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom,
      ⟨hBl⟩⟩
    (by
      have hEq : ∀ {A B : Scheme} (hL : A = B)
          (fA : A ⟶ Spec (CommRingCat.of K)) (fB : B ⟶ Spec (CommRingCat.of K))
          (hA : IsProper fA) (hB : IsProper fB)
          (hH : fA = eqToHom hL ≫ fB),
          (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =
            ⟨B, fB, ⟨hB⟩⟩ := by
        rintro A _ rfl fA fB hA hB hH
        rw [eqToHom_refl, Category.id_comp] at hH
        subst hH
        rfl
      exact hEq (masterBlowup_left X I) _ _ hW hBl
        (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])) hd

/-- `(masterBlowupCurveEquiv X I).symm` preserves membership in the monoid of effective
numerical curve classes. -/
theorem masterBlowupCurveEquiv_symm_mem_effective {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (I : X.left.IdealSheafData)
    [hW : IsProper (masterBlowup X I).hom] :
    letI : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X I
    ∀ {d}, d ∈ effectiveNumericalCurveClasses ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) →
      (masterBlowupCurveEquiv X I).symm d ∈
        effectiveNumericalCurveClasses (masterBlowup X I).hom := by
  let hBl : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X I
  intro d hd
  have haux : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f))
      (hY : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) = Y)
      (d : oneCycleGroup Y.1 ⧸
        (⨅ L : InvertibleSheaf Y.1, (@oneCyclePairing K _ Y.1 Y.2.1 Y.2.2.down L).ker))
      (hd : d ∈ @effectiveNumericalCurveClasses K _ Y.1 Y.2.1 Y.2.2.down),
      (Eq.ndrec (motive := fun (Z : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =>
        (oneCycleGroup (masterBlowup X I).left ⧸
          (⨅ L : InvertibleSheaf (masterBlowup X I).left,
            (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
        (oneCycleGroup Z.1 ⧸
          (⨅ L : InvertibleSheaf Z.1, (@oneCyclePairing K _ Z.1 Z.2.1 Z.2.2.down L).ker)))
        (AddEquiv.refl _) hY).symm d ∈ effectiveNumericalCurveClasses (masterBlowup X I).hom := by
    rintro Y rfl d hd
    exact hd
  exact haux ⟨(masterBlowupCentre X I).blowUp,
      (masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom,
      ⟨hBl⟩⟩
    (by
      have hEq : ∀ {A B : Scheme} (hL : A = B)
          (fA : A ⟶ Spec (CommRingCat.of K)) (fB : B ⟶ Spec (CommRingCat.of K))
          (hA : IsProper fA) (hB : IsProper fB)
          (hH : fA = eqToHom hL ≫ fB),
          (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =
            ⟨B, fB, ⟨hB⟩⟩ := by
        rintro A _ rfl fA fB hA hB hH
        rw [eqToHom_refl, Category.id_comp] at hH
        subst hH
        rfl
      exact hEq (masterBlowup_left X I) _ _ hW hBl
        (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])) d hd

end HodgeAtoms
