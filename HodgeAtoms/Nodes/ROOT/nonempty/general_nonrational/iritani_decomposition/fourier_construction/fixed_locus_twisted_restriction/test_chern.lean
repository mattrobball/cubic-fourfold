module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_line_pullbacks
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
open scoped MonObj
open CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

/-- If `L` is the pullback along `c` of the degree-one twist on projective space and `c`
agrees on complex points with the standard projective parametrization of the finite-model
projection of `b`, then pulling the stage-`s` restriction of the Borel parameter back
along `b` gives the complex first Chern class of `L` in degree two. -/
theorem bigJFixed_test_chern (s t : ℕ) (Z : Over S)
    [SmoothOfRelativeDimension t Z.hom] [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (c : Z ⟶ (standardProjectiveO1 s).1) (L : InvertibleSheaf Z.left)
    (hL : Nonempty (L.obj ≅ (Scheme.Modules.pullback c.left).obj ((stackProjSpaceO1 ℂ s).pullback
        ⟨AlgebraicGeometry.ProjectiveSpace s ℂ, ⟨⟨𝟙 _⟩⟩⟩).obj))
    (b : C(ComplexPoint Z, borelApproximation PUnit.{1} s))
    (hc : ∀ z, Point.map c z = standardProjectiveComplexPointMap s
      (finiteModelProjectiveProjection PUnit.{1} s (b z))) :
    let X := TopCat.of (ComplexPoint Z)
    let a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ :=
      DirectSum.of (fun n => (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
        2 (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Z t L))
    ordinaryCohomologyPullback ℂ b (borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)) = a := by
  classical
  obtain ⟨e_stack⟩ := Stack.stackProjSpaceO1_pullback_identity_iso (K := ℂ) s
  obtain ⟨hL'⟩ := hL
  have hiso : L.obj ≅ (Scheme.Modules.pullback c.left).obj ((standardProjectiveO1 s).2.obj) :=
    hL' ≪≫ (Scheme.Modules.pullback c.left).mapIso
      (e_stack ≪≫ eqToIso (standardProjectiveO1_snd_obj s).symm)
  have hc1_L : algebraicLineBundleFirstChernClass Z t L =
      algebraicLineBundleFirstChernClass Z t
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback c.left).obj
          (standardProjectiveO1 s).2) :=
    algebraicLineBundleFirstChernClass_of_iso Z t ⟨hiso⟩
  have : SmoothOfRelativeDimension s (standardProjectiveO1 s).1.hom :=
    (standardProjectiveO1_hypotheses s).1
  have : T2Space (ComplexPoint (standardProjectiveO1 s).1) :=
    (standardProjectiveO1_hypotheses s).2.1
  have : SecondCountableTopology (ComplexPoint (standardProjectiveO1 s).1) :=
    (standardProjectiveO1_hypotheses s).2.2
  have hc1_pull : algebraicLineBundleFirstChernClass Z t
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback c.left).obj
          (standardProjectiveO1 s).2) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap c))
        (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
          (standardProjectiveO1 s).2) :=
    (algebraicLineBundleFirstChernClass_pullback Z (standardProjectiveO1 s).1 t s c
      (standardProjectiveO1 s).2).symm
  have hcomp : complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
        (algebraicLineBundleFirstChernClass Z t L) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap c)) 2).hom
        (complexIntegralClass (TopCat.of (ComplexPoint (standardProjectiveO1 s).1)) 2
          (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
            (standardProjectiveO1 s).2)) := by
    rw [hc1_L, hc1_pull]
    exact (complexIntegralClass_singularCohomologyMap (TopCat.ofHom (Point.continuousMap c)) 2
      (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
        (standardProjectiveO1 s).2)).symm
  have hcTop : TopCat.ofHom (Point.continuousMap c) =
      TopCat.ofHom b ≫ TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s) ≫
        TopCat.ofHom (standardProjectiveComplexPointMap s) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact hc z
  have key_std := standardProjectiveO1_complexClass_weightOne s
  have hmain : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom b) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom
        (weightOneChernClass s)) =
      complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
        (algebraicLineBundleFirstChernClass Z t L) := by
    rw [hcomp, hcTop]
    simp only [TopCat.singularCohomologyMap_comp_apply]
    rw [key_std]
  show ordinaryCohomologyPullback ℂ b (borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)) =
    DirectSum.of (fun n => ((TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
        (algebraicLineBundleFirstChernClass Z t L))
  rw [borelStageRestriction_borelLambda, ordinaryCohomologyPullback_of, hmain]

end HodgeAtoms
