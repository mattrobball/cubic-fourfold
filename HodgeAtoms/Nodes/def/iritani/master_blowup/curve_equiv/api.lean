module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import all HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- `masterBlowupCurveEquiv` sends the numerical curve class of a map `f` to the master
blowup to the numerical curve class of `f` composed with the identification of the master
blowup with the blowup. -/
theorem masterBlowupCurveEquiv_numericalCurveClassOfMap {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (I : X.left.IdealSheafData)
    [hW : IsProper (masterBlowup X I).hom]
    (C : Scheme) [IsNoetherian C] (f : C ⟶ (masterBlowup X I).left) :
    letI : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X I
    masterBlowupCurveEquiv X I (numericalCurveClassOfMap (masterBlowup X I).hom f) =
      numericalCurveClassOfMap ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom)
        (f ≫ eqToHom (masterBlowup_left X I)) := by
  have haux : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f))
      (hY : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) = Y)
      (g : C ⟶ Y.1),
      g = f ≫ eqToHom (congrArg Sigma.fst hY) →
      (Eq.ndrec (motive := fun (Z : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =>
        (oneCycleGroup (masterBlowup X I).left ⧸
          (⨅ L : InvertibleSheaf (masterBlowup X I).left,
            (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
        (oneCycleGroup Z.1 ⧸
          (⨅ L : InvertibleSheaf Z.1, (@oneCyclePairing K _ Z.1 Z.2.1 Z.2.2.down L).ker)))
        (AddEquiv.refl _) hY) (numericalCurveClassOfMap (masterBlowup X I).hom f) =
        @numericalCurveClassOfMap K _ Y.1 Y.2.1 Y.2.2.down C _ g := by
    rintro Y rfl g rfl
    rfl
  exact haux ⟨(masterBlowupCentre X I).blowUp,
      (masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom,
      ⟨masterBlowup_blowUpπ_comp_hom_isProper X I⟩⟩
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
      exact hEq (masterBlowup_left X I) _ _ hW (masterBlowup_blowUpπ_comp_hom_isProper X I)
        (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]))
    (f ≫ eqToHom (masterBlowup_left X I)) rfl

/-- Transporting the image of a numerical curve class under
`masterBlowupCurveEquiv` back along the sigma-type identification of the master
blowup with the blowup along its centre recovers the original class. -/
theorem masterBlowupCurveEquiv_ndrec_symm {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (I : X.left.IdealSheafData)
    [hW : IsProper (masterBlowup X I).hom]
    (hBl : IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom))
    (q : oneCycleGroup (masterBlowup X I).left ⧸
      (⨅ L : InvertibleSheaf (masterBlowup X I).left,
        (oneCyclePairing (masterBlowup X I).hom L).ker))
    (h : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) =
      ⟨(masterBlowupCentre X I).blowUp,
        (masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom,
        ⟨hBl⟩⟩) :
    Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)),
          PLift (IsProper f)) =>
        oneCycleGroup Y.1 ⧸
          (⨅ L : InvertibleSheaf Y.1, (@oneCyclePairing K _ Y.1 Y.2.1 Y.2.2.down L).ker))
      (masterBlowupCurveEquiv X I q) h.symm = q := by
  have haux : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f))
      (hY : (⟨(masterBlowup X I).left, (masterBlowup X I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)), PLift (IsProper f)) = Y)
      (δ₀ : oneCycleGroup (masterBlowup X I).left ⧸
        (⨅ L : InvertibleSheaf (masterBlowup X I).left,
          (oneCyclePairing (masterBlowup X I).hom L).ker)),
      Eq.ndrec (motive := fun (Z : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)),
            PLift (IsProper f)) =>
          oneCycleGroup Z.1 ⧸
            (⨅ L : InvertibleSheaf Z.1, (@oneCyclePairing K _ Z.1 Z.2.1 Z.2.2.down L).ker))
        ((Eq.ndrec (motive := fun (Z : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of K)),
              PLift (IsProper f)) =>
            (oneCycleGroup (masterBlowup X I).left ⧸
              (⨅ L : InvertibleSheaf (masterBlowup X I).left,
                (oneCyclePairing (masterBlowup X I).hom L).ker)) ≃+
            (oneCycleGroup Z.1 ⧸
              (⨅ L : InvertibleSheaf Z.1, (@oneCyclePairing K _ Z.1 Z.2.1 Z.2.2.down L).ker)))
          (AddEquiv.refl _) hY) δ₀) hY.symm = δ₀ := by
    rintro Y rfl δ₀
    rfl
  exact haux _ h q

end HodgeAtoms
