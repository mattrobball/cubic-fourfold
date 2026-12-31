module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.cubic_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.cubic_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.projective_line
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree"]
theorem positive_degree :
    (∀ (C : Scheme.{0}) (L : C.Modules)
        (hC : IsIntegral C)
        (hcurve : Order.krullDim (C : Type) = (1 : WithBot ℕ∞))
        (n : ℕ)
        (j : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
        (f : C ⟶ Spec (.of ℂ)),
      letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
      IsClosedImmersion j →
      f = j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) →
      Nonempty (L ≅ (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1)) →
      TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L →
      (∀ k, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k)) ∧
      (∀ k, 2 ≤ k → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k)) ∧
      (∀ k, letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
        FiniteDimensional ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k)) ∧
      (∀ k, 2 ≤ k →
        letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k)) ∧
      (1 : ℤ) ≤
        ((Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L 0) : ℤ) -
          (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L 1) : ℤ)) -
        ((letI := Scheme.Modules.cohomologyBaseModule ℂ C
            (SheafOfModules.unit C.ringCatSheaf) 0
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit C.ringCatSheaf) 0) : ℤ) -
          (letI := Scheme.Modules.cohomologyBaseModule ℂ C
            (SheafOfModules.unit C.ringCatSheaf) 1
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ))) ∧
    (∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
        (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (hSmooth : Smooth
          («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom),
      let X := ((«def.cubic_fourfold» F hF hhom hSmooth).2.1).left
      let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
      IsClosedImmersion i ∧
      TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
        (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth) ∧
      HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth =
        (Scheme.Modules.pullback i).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) ∧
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
                (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)))) ∧
    (letI : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Over (Spec (.of ℂ)) :=
        ⟨𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) ≫
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)))⟩
     AlgebraicGeometry.IsIntegral
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) ∧
      Order.krullDim
          (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) : Type) =
        (1 : WithBot ℕ∞) ∧
      IsClosedImmersion (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))) ∧
      Nonempty
        (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1 ≅
          (Scheme.Modules.pullback
            (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)))).obj
            (Proj.twistingSheaf
              (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1)) ∧
      TauCeti.SheafOfModules.IsInvertible
        (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf)
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) ∧
      (1 : ℤ) =
        ((Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf
                (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) 0) : ℤ) -
          (Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf
                (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) 1) : ℤ)) -
        ((letI := Scheme.Modules.cohomologyBaseModule ℂ
            (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
            (SheafOfModules.unit (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf) 0
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf) 0) : ℤ) -
          (letI := Scheme.Modules.cohomologyBaseModule ℂ
            (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
            (SheafOfModules.unit (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf) 1
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf) 1) : ℤ))) := by
  refine ⟨fun C L hC hcurve n j f => ?_, fun F hF hhom hSmooth => ?_, positiveDegreeProjectiveLine⟩
  · intro hj hf hne hInv
    have hcoh := positiveDegreeCurveCohomology C L hC hcurve n j f hj hf hne hInv
    have hdeg := positiveDegreeCurveDegree C L hC hcurve n j f hj hf hne hInv
    exact ⟨hcoh.1, hcoh.2.1, hcoh.2.2.1, hcoh.2.2.2, hdeg⟩
  · have hr := positiveDegreeCubicRestriction F hF hhom hSmooth
    have hc := positiveDegreeCubicCurves F hF hhom hSmooth
    exact ⟨hr.1, hr.2.1, hr.2.2, hc⟩

end HodgeAtoms
