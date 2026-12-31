module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Order.KrullDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_geometry_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Data.Finsupp.Weight

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.projective_line"]
theorem positiveDegreeProjectiveLine :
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 1).1
  · rw [← AlgebraicGeometry.Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_dimension ℂ 1
  · infer_instance
  · exact ⟨(Scheme.Modules.pullbackId
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))).symm.app
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1)⟩
  ·
    let e := HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2)
      (Pi.basisFun ℂ (Fin 2))
    obtain ⟨i⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
        ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2)) 1
    letI : TauCeti.SheafOfModules.IsInvertible
        ((Scheme.Modules.pullback e.hom).obj
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1)) := by
      infer_instance
    exact TauCeti.SheafOfModules.IsInvertible.of_iso i
  ·
    let S := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ))
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    let e := HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2)
      (Pi.basisFun ℂ (Fin 2))
    letI : P.Over (Spec (.of ℂ)) := ⟨𝟙 P ≫
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)))⟩
    have hOverInv : Scheme.Hom.IsOver e.inv (Spec (.of ℂ)) := by
      constructor
      change (basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2)
          (Pi.basisFun ℂ (Fin 2))).inv ≫
          (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ
              (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)))) =
        TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
      unfold basisProjComparison
      erw [Proj.mapIso_inv, TauCeti.SymmetricAlgebra.projToSpec_def,
        AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
      congr 2
      ext r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin 2))).symm
          (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r) = algebraMap ℂ _ r
      exact AlgEquiv.commutes _ r
    letI : Scheme.Hom.IsOver e.hom (Spec (.of ℂ)) := by
      infer_instance
    have hRank (n : ℤ) (j : ℕ) :
        Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) n) j) =
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) n) j) := by
      obtain ⟨i⟩ :=
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
          ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2)) n
      calc
        _ = Module.finrank ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                ((Scheme.Modules.pullback e.hom).obj
                  (Proj.twistingSheaf
                    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) n)) j) :=
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ i.symm j).finrank_eq
        _ = _ :=
          AlgebraicGeometry.Scheme.Hom.finrank_cohomology_pullback_of_isIso e.hom ℂ
            (Proj.twistingSheaf
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) n) j
    have hSymH0One : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1) 0) = 2 := by
      simpa [Fintype.card_fin, Nat.multichoose_two] using
        (TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf
          (R := ℂ) (M := Fin 2 → ℂ) 1 (Pi.basisFun ℂ (Fin 2)))
    have hSymH0Zero : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0) 0) = 1 := by
      simpa [Fintype.card_fin] using
        (TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf
          (R := ℂ) (M := Fin 2 → ℂ) 0 (Pi.basisFun ℂ (Fin 2)))
    have hSymH1 (n : ℤ) (hn : -2 < n) :
        Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (Proj.twistingSheaf
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) n) 1) = 0 := by
      have hsub : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) n) 1) :=
        Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (Pi.basisFun ℂ (Fin 2)) (by simpa using hn) (by norm_num)
      letI := hsub
      rw [Module.finrank_zero_of_subsingleton]
    have hP0 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) 0) = 2 :=
      (hRank 1 0).trans hSymH0One
    have hP0Sections : Module.finrank ℂ
        ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1).presheaf.obj
          (Opposite.op ⊤)) = 2 := by
      exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ P
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1)).finrank_eq.symm.trans hP0
    have hP1 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) 1) = 0 :=
      (hRank 1 1).trans (hSymH1 1 (by norm_num))
    let U := SheafOfModules.unit
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).ringCatSheaf
    letI := Scheme.Modules.cohomologyBaseModule ℂ P U 0
    letI := Scheme.Modules.cohomologyBaseModule ℂ P U 1
    have hU0 : Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology U 0) = 1 := by
      calc
        _ = Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 0) 0) :=
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
            (Proj.unitIsoTwistingSheafZero
              (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) 0).finrank_eq
        _ = Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0) 0) :=
          hRank 0 0
        _ = 1 := hSymH0Zero
    have hU1 : Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology U 1) = 0 := by
      calc
        _ = Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 0) 1) :=
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
            (Proj.unitIsoTwistingSheafZero
              (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) 1).finrank_eq
        _ = Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0) 1) :=
          hRank 0 1
        _ = 0 := hSymH1 0 (by norm_num)
    norm_num [hP0Sections, hP1, hU0, hU1, U]

end HodgeAtoms
