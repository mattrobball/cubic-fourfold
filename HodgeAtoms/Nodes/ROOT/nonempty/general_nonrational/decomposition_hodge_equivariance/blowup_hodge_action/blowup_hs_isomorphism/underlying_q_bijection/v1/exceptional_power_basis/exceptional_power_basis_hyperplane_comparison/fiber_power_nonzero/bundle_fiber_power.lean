module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_power_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_presentation_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.Algebra.Homology.GrothendieckAbelian

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- On every fiber of the projective bundle of lines in the normal bundle, the powers of exponent
less than the codimension of the restricted relative hyperplane class are nonzero. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.bundle_fiber_power"]
theorem normalBundle_fiber_hyperplane_pow_ne_zero
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z) :
    let N : Z.Modules := SheafOfModules.dual i.conormal.obj
    ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z N)
      (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r))),
      let bundle := projectiveBundleOfLines Z N hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        ∀ (z : ComplexPoint YZ) (a : ℕ), a < r →
          let F' : TopCat.{0} := TopCat.of {x : TD | Point.continuousMap πOver x = z}
          let H : ℕ → Type := fun k ↦
            F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
            (cohomologyMap ℚ 2
              (TopCat.ofHom
                (ContinuousMap.subtypeVal {x : TD | Point.continuousMap πOver x = z}))
              (integralToRationalCohomology TD 2
                (algebraicLineBundleFirstChernClass YD d bundle.2))))) ^ a ≠ 0 := by
  refine exists_fiber_pow_ne_zero_of_family _ _ _ _ _ _
    (fun T q c =>
      let Dz : TopCat.{0} := TopCat.of {x : T // q x}
      let iz : Dz ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) iz 2).hom
          ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c))
      let H : ℕ → Type := fun k ↦
        Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      let w : Unit → ℕ := fun _ ↦ 2
      letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
        MvPolynomial.weightedGradedAlgebra ℚ w
      let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
        ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
          Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
            rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
            exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
      letI : GradedAlgebra I.quotientGrading :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
      (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
        φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
        Function.Bijective φ) ∧
      (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
        ∀ k : Fin r,
          b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val)))
    (fun T q c h k hk => fiber_pow_ne_zero_of_presentation T q c r h k hk)
    ?_
  exact exceptional_fiber_cohomology X Z i n r fX fZ hcomp hr hXdim hZdim

end HodgeAtoms
