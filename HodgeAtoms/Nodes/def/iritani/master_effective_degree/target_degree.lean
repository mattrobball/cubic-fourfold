module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.transport
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring (actualNovikovGrading)

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The Novikov degree on the master blowup is the first Chern degree of the corresponding class
on the concrete blowup of the product of `X` and the projective line. -/
theorem novikovCurveDegree_masterTarget
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    [hW : IsProper (masterBlowup X.over I).hom] (n : ℕ)
    (hBl : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom))
    (hBld : SmoothOfRelativeDimension (n + 1)
      ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom))
    (q : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    (hq : masterBlowupCurveEquiv X.over I q.val ∈ effectiveNumericalCurveClasses
      ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)) :
    novikovCurveDegree (masterEquivariantTarget X I) q =
      @actualNovikovGrading ℂ _
        (Over.mk ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)) hBl (n + 1) hBld
        ⟨masterBlowupCurveEquiv X.over I q.val, hq⟩ := by
  have hPair : (⟨(masterBlowup X.over I).left, (masterBlowup X.over I).hom, ⟨hW⟩⟩ :
      Σ (A : Scheme) (f : A ⟶ S), PLift (IsProper f)) =
      ⟨(masterBlowupCentre X.over I).blowUp,
        (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom, ⟨hBl⟩⟩ := by
    have haux : ∀ {A B : Scheme} (hL : A = B) (fA : A ⟶ S) (fB : B ⟶ S)
        (hA : IsProper fA) (hB : IsProper fB) (_ : fA = eqToHom hL ≫ fB),
        (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ S), PLift (IsProper f)) = ⟨B, fB, ⟨hB⟩⟩ := by
      rintro A _ rfl fA fB hA hB hH
      rw [eqToHom_refl, Category.id_comp] at hH
      subst hH
      rfl
    exact haux (masterBlowup_left X.over I) _ _ hW hBl
      (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
  have hWd : SmoothOfRelativeDimension (n + 1) (masterBlowup X.over I).hom := by
    have hgen : ∀ (Y : Σ (A : Scheme) (f : A ⟶ S), PLift (IsProper f)),
        Y = ⟨(masterBlowupCentre X.over I).blowUp,
          (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom, ⟨hBl⟩⟩ →
        SmoothOfRelativeDimension (n + 1) Y.2.1 := by
      rintro _ rfl
      exact hBld
    exact hgen _ hPair
  have hdim : SmoothOfRelativeDimension
      (TopologicalSpace.dim (masterEquivariantTarget X I).over.left)
      (masterEquivariantTarget X I).over.hom := inferInstance
  have hNM : TopologicalSpace.dim (masterEquivariantTarget X I).over.left = n + 1 :=
    haveI : IsIntegral (masterBlowup X.over I).left := (masterEquivariantTarget X I).isIntegral
    haveI : Smooth (masterBlowup X.over I).hom := (masterEquivariantTarget X I).smooth
    SmoothOfRelativeDimension.dim_eq (masterBlowup X.over I).hom (n + 1)
  exact actualNovikovGrading_transport (hA := hW) (hB := hBl) hPair _ _ hNM
    (hAd := hdim) (hBd := hBld) q ⟨masterBlowupCurveEquiv X.over I q.val, hq⟩
    (masterBlowupCurveEquiv_ndrec_symm X.over I hBl q.val hPair)

end HodgeAtoms
