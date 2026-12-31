module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.twist_ideal_iso
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.affine_exactness_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.projectiveSpaceDirectProjSmoothOfRelativeDimension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import Mathlib.GroupTheory.Complement
import Mathlib.Topology.ContinuousMap.Compact

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- Let R = ℂ[x₀,x₁,x₂,x₃,x₄,x₅] with its total-degree grading, let P = Proj(R), let F be a
nonzero homogeneous element of degree 3, let X = Proj(R/(F)) be smooth over Spec ℂ, and let i:
X → P be the canonical closed immersion. For each integer k let O_P(k) be the sheaf associated
with R(k), put O_X(k) = i^*O_P(k), let Ω¹_{P/ℂ} and Ω¹_{X/ℂ} be the sheaves of Kähler
differentials, and put B = i^*Ω¹_{P/ℂ}. If I_X = ker(O_P → i_*O_X) is the ideal sheaf,
multiplication by F identifies O_P(-3) with I_X; under the induced identification i^*I_X ≅
O_X(-3), the conormal sequence 0 → i^*I_X → B → Ω¹_{X/ℂ} → 0 is exact as a sequence of O_X-
modules, and hence so is 0 → O_X(-3) → B → Ω¹_{X/ℂ} → 0. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence"]
theorem fixed_cubic_conormal_sequence
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (_hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let P : Scheme := Proj A
    let pP : P ⟶ Spec (CommRingCat.of ℂ) :=
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let i : X ⟶ P := cubicHypersurfaceInclusion F hF hhom
    let pX : X ⟶ Spec (CommRingCat.of ℂ) := H_F.hom
    letI : IsClosedImmersion i := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let O_P : ℤ → P.Modules := fun k => Proj.twistingSheaf A k
    let O_X : ℤ → X.Modules := fun k => (Scheme.Modules.pullback i).obj (O_P k)
    let Ω_P : P.Modules := (letI : (P).Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; (P).relativeDifferentials ℂ)
    let Ω_X : X.Modules := (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨pX⟩; (X).relativeDifferentials ℂ)
    let B : X.Modules := (Scheme.Modules.pullback i).obj Ω_P
    let I_X : P.Modules := i.ker.sheaf
    let pbI : X.Modules := i.conormal.obj
    ∃ e : O_P (-3) ≅ I_X,
      (∀ j : Fin 6,
        let U : P.Opens := Proj.basicOpen A (MvPolynomial.X j)
        let hx : MvPolynomial.X j ∈ A 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
        Scheme.Modules.Hom.app (e.hom ≫ i.ker.sheafι) U
            (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx U le_rfl) =
          (Proj.awayToSection A (MvPolynomial.X j)).hom
            (HomogeneousLocalization.Away.mk A hx 3 F hhom)) ∧
      ∃ hcomp : i ≫ pP = pX,
        let δ : pbI ⟶ B := conormalToPullbackDifferentialsMap X P pP i
        let π : B ⟶ Ω_X := (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨pX⟩;
          letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩;
          letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
          TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
        ∃ hz : δ ≫ π = 0,
          (ShortComplex.mk δ π hz).ShortExact ∧
            let eX : O_X (-3) ≅ pbI := (Scheme.Modules.pullback i).mapIso e ≪≫
              i.conormalObjIsoPullbackKer.symm
            ∃ hz' : (eX.hom ≫ δ) ≫ π = 0,
              (ShortComplex.mk (eX.hom ≫ δ) π hz').ShortExact := by
  intro P pP H_F X i pX O_P O_X Ω_P Ω_X B I_X pbI
  obtain ⟨e, he⟩ := fixed_cubic_twist_ideal_iso F hF hhom
  have : IsClosedImmersion i := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hcomp : i ≫ pP = pX := cubicHypersurfaceInclusion_comp_structure F hF hhom
  refine ⟨e, he, hcomp, ?_⟩
  intro δ π
  obtain ⟨hz, hSE⟩ : ∃ hz : δ ≫ π = 0, (ShortComplex.mk δ π hz).ShortExact := by
    have hFin0 : Module.Finite ℂ ↥(A 0) := TauCeti.homogeneousSubmodule_moduleFinite 0
    have hInt : Algebra.IsIntegral ℂ ↥(A 0) := Algebra.IsIntegral.of_finite ℂ _
    have hPproper : IsProper pP := by
      change IsProper (Proj.toSpecCoeff A)
      infer_instance
    have hPsmooth : Smooth pP := by
      have h5 : SmoothOfRelativeDimension 5 pP := by
        change SmoothOfRelativeDimension 5 (Proj.toSpecCoeff A)
        rw [Proj.toSpecCoeff_def]
        exact projectiveSpaceDirectProjSmoothOfRelativeDimension
      exact h5.smooth
    have hXsmooth : Smooth pX := _hX
    have hXproper : IsProper pX := by
      rw [← hcomp]
      infer_instance
    have : (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨pX⟩;
        X.relativeDifferentials ℂ).IsQuasicoherent :=
      kahler_differentials_quasicoherent X pX
    have : (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩;
        P.relativeDifferentials ℂ).IsQuasicoherent :=
      kahler_differentials_quasicoherent P pP
    have : i.conormal.obj.IsQuasicoherent :=
      i.conormal.property
    have : B.IsQuasicoherent := by
      change ((Scheme.Modules.pullback i).obj
        (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; P.relativeDifferentials ℂ)).IsQuasicoherent
      infer_instance
    let U : P.affineOpens → X.Opens := fun j => i ⁻¹ᵁ (j : P.Opens)
    have hcover : ⨆ j, U j = ⊤ := by
      apply eq_top_iff.mpr
      intro w _
      have hw : i w ∈ (⊤ : P.Opens) := trivial
      rw [show (⊤ : P.Opens) = ⨆ j : P.affineOpens, (j : P.Opens) from
        (AlgebraicGeometry.iSup_affineOpens_eq_top P).symm] at hw
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
    have haffine : ∀ j, IsAffineOpen (U j) := fun j => j.2.preimage i
    exact affine_exactness_gluing U hcover haffine pbI B Ω_X δ π
      (conormal_sequence_chart_exactness X P pP pX i hcomp)
  refine ⟨hz, hSE, ?_⟩
  intro eX
  have hz' : (eX.hom ≫ δ) ≫ π = 0 := by rw [Category.assoc, hz, Limits.comp_zero]
  refine ⟨hz', ?_⟩
  have iso : ShortComplex.mk δ π hz ≅ ShortComplex.mk (eX.hom ≫ δ) π hz' :=
    ShortComplex.isoMk eX.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  exact ShortComplex.shortExact_of_iso iso hSE

end HodgeAtoms
