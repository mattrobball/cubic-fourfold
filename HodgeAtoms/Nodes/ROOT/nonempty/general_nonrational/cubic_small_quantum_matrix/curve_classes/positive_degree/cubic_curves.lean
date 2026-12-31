module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.cubic_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_degree
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.cubic_curves"]
theorem positiveDegreeCubicCurves :
    (∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
        (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (hSmooth : Smooth
          («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom),
      let X := ((«def.cubic_fourfold» F hF hhom hSmooth).2.1).left
      let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
      (∀ (C : Scheme.{0}) (hC : IsIntegral C)
          (hcurve : Order.krullDim (C : Type) = (1 : WithBot ℕ∞))
          (ι : C ⟶ X) (f : C ⟶ Spec (.of ℂ)),
        letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
        IsClosedImmersion ι →
        f = (ι ≫ i) ≫ Proj.toSpecZero
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) →
        IsClosedImmersion (ι ≫ i) ∧
        Nonempty ((Scheme.Modules.pullback ι).obj
          (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth) ≅
          (Scheme.Modules.pullback (ι ≫ i)).obj
            (Proj.twistingSheaf
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)) ∧
        TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
          ((Scheme.Modules.pullback ι).obj
            (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth)) ∧
        (∀ k, FiniteDimensional ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback ι).obj
              (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth)) k)) ∧
        (∀ k, 2 ≤ k → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback ι).obj
            (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth)) k)) ∧
        (∀ k, letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
          FiniteDimensional ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k)) ∧
        (∀ k, 2 ≤ k →
          letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k)) ∧
        (1 : ℤ) ≤
          ((Module.finrank ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                ((Scheme.Modules.pullback ι).obj
                  (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth)) 0) : ℤ) -
            (Module.finrank ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                ((Scheme.Modules.pullback ι).obj
                  (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth)) 1) : ℤ)) -
          ((letI := Scheme.Modules.cohomologyBaseModule ℂ C
              (SheafOfModules.unit C.ringCatSheaf) 0
            Module.finrank ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (SheafOfModules.unit C.ringCatSheaf) 0) : ℤ) -
            (letI := Scheme.Modules.cohomologyBaseModule ℂ C
              (SheafOfModules.unit C.ringCatSheaf) 1
            Module.finrank ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)))) := by
  intro F hF hhom hSmooth
  let i := cubicHypersurfaceInclusion F hF hhom
  obtain ⟨hi, hInvX, hRestr⟩ := positiveDegreeCubicRestriction F hF hhom hSmooth
  dsimp only
  intro C hC hcurve ι f
  let _ : C.Over (Spec (.of ℂ)) := ⟨f⟩
  intro hι hf
  have hClosed : IsClosedImmersion (ι ≫ i) := @IsClosedImmersion.comp _ _ _ ι i hι hi
  let L := (Scheme.Modules.pullback ι).obj (restrictedSerreBundle F hF hhom hSmooth)
  have hIso : Nonempty (L ≅ (Scheme.Modules.pullback (ι ≫ i)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)) := by
    dsimp only [L]
    rw [hRestr]
    exact ⟨(Scheme.Modules.pullbackComp ι i).app _⟩
  have hInv : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
      (f := ι) (M := restrictedSerreBundle F hF hhom hSmooth) (hM := hInvX)
  have hCoh := positiveDegreeCurveCohomology C L hC hcurve 5 (ι ≫ i) f hClosed hf hIso hInv
  have hDeg := positiveDegreeCurveDegree C L hC hcurve 5 (ι ≫ i) f hClosed hf hIso hInv
  exact ⟨hClosed, hIso, hInv, hCoh.1, hCoh.2.1, hCoh.2.2.1, hCoh.2.2.2, hDeg⟩

end HodgeAtoms
