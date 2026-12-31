module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
import StacksFrontier.AlgebraicGeometry.Curves.Models.MinimalModelNumericalType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A base change of the projective line to an algebraically closed field is a smooth proper
integral curve on which the pullback of `O(1)` has Euler degree one. -/
@[blueprint "projectiveLine_baseChange_standardProjectiveO1"]
theorem projectiveLine_baseChange_standardProjectiveO1 (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    {T : Scheme.{0}} [T.Over (Spec (CommRingCat.of Ω))]
    (r : T ⟶ (standardProjectiveO1 1).1.left)
    (b : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of ℂ))
    (sq : IsPullback r (T ↘ Spec (CommRingCat.of Ω)) (standardProjectiveO1 1).1.hom b) :
    IsIntegral T ∧ topologicalKrullDim T = 1 ∧ Smooth (T ↘ Spec (CommRingCat.of Ω)) ∧
      IsProper (T ↘ Spec (CommRingCat.of Ω)) ∧
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree Ω
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback r).obj (standardProjectiveO1 1).2) = 1 := by
  obtain ⟨φ, rfl⟩ : ∃ φ : ℂ →+* Ω, Spec.map (CommRingCat.ofHom φ) = b :=
    ⟨(Spec.preimage b).hom, by simp⟩
  let : Algebra ℂ Ω := φ.toAlgebra
  let β := HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
  let q := TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection ℂ Ω ≫ β.inv
  have hβ : β.hom ≫ (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) =
      (standardProjectiveO1 1).1.hom := by
    have key : ∀ (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ) →+*ᵍ
          MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
        (g : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ →+*ᵍ
          TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ))
        (h₁ : Function.RightInverse g f) (h₂ : Function.LeftInverse g f),
        (∀ r : ℂ, f (algebraMap ℂ (SymmetricAlgebra ℂ (Fin 2 → ℂ)) r) =
          algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r) →
        (Proj.mapIso f g h₁ h₂).hom ≫
            Proj.toSpecZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ) 0))) =
          Proj.projToSpec (Fin 2) ℂ := by
      intro f g h₁ h₂ hf
      rw [Proj.mapIso_hom, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
      refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map φ) ?_
      refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
      exact hf r
    rw [standardProjectiveO1_hom_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def]
    exact key _ _ _ _ fun r =>
      AlgEquiv.commutes (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin 2))) r
  have sq' : IsPullback q (TauCeti.AlgebraicGeometry.projectiveLine Ω ↘ Spec (CommRingCat.of Ω))
      (standardProjectiveO1 1).1.hom (Spec.map (CommRingCat.ofHom φ)) := by
    refine (TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection ℂ Ω).of_iso
      (Iso.refl _) β.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.comp_id _).trans ?_
      rw [← hβ]
      exact (Iso.inv_hom_id_assoc β _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let e := sq'.isoIsPullback _ _ sq
  have he : e.hom ≫ (T ↘ Spec (CommRingCat.of Ω)) =
      TauCeti.AlgebraicGeometry.projectiveLine Ω ↘ Spec (CommRingCat.of Ω) :=
    sq'.isoIsPullback_hom_snd _ _ sq
  have hq : e.hom ≫ r = q := sq'.isoIsPullback_hom_fst _ _ sq
  have : SmoothOfRelativeDimension 1 (standardProjectiveO1 1).1.hom :=
    standardProjectiveO1_smoothOfRelativeDimension 1
  have hsm : Smooth (standardProjectiveO1 1).1.hom :=
    SmoothOfRelativeDimension.smooth 1 (standardProjectiveO1 1).1.hom
  have hpr : IsProper (standardProjectiveO1 1).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 1 ℂ))
  have hInt : IsIntegral T :=
    IsIntegral.of_isIso e.hom
  have hdim : topologicalKrullDim T = 1 := by
    have e' : T ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) Ω) :=
      e.symm ≪≫ (HodgeAtoms.basisProjComparison Ω (Fin 2 → Ω) (Fin 2)
        (Pi.basisFun Ω (Fin 2))).symm
    rw [(Scheme.homeoOfIso e').isHomeomorph.topologicalKrullDim_eq]
    exact Stacks.AlgebraicGeometry.topologicalKrullDim_projectiveLineProj Ω
  refine ⟨hInt, hdim, MorphismProperty.of_isPullback sq hsm,
    MorphismProperty.of_isPullback sq hpr, ?_⟩
  obtain ⟨j⟩ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.coefficientProjection_pullback_twistingSheaf ℂ Ω 1
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback r).obj (standardProjectiveO1 1).2
  have hL : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj L).obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin 2 → Ω)) 1) :=
    ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.hom L) ≪≫
      (Scheme.Modules.pullback e.hom).mapIso
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj r
            (standardProjectiveO1 1).2) ≪≫
          (Scheme.Modules.pullback r).mapIso (eqToIso (standardProjectiveO1_snd_obj 1))) ≪≫
      (Scheme.Modules.pullbackComp e.hom r).app _ ≪≫
      eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj _) hq) ≪≫ j⟩
  have h1 := (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff Ω
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj L) 1).1 hL
  have h2 := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso (k := Ω) e.hom he
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at h2
  exact h2.symm.trans h1

end HodgeAtoms
