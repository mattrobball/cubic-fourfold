module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.Topology.PureDimension

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `X` and a smooth connected closed
subvariety `Z ⊆ X` of complex codimension `r ≥ 2`, let `N_{Z/X}` be the normal bundle,
`D = ℙ(N_{Z/X})` its projective bundle of lines, `π : D → Z` the projection, and
`p = c₁(𝒪_D(1)) ∈ H²(D; ℚ)` the rational first Chern class in rational singular cohomology
of the analytic space. For every `z ∈ Z(ℂ)`, with fiber `D_z = π⁻¹(z)`, inclusion
`i_z : D_z ↪ D`, and pullback `p_z = i_z^* p`, the graded rational singular cohomology
algebra `H^*(D_z; ℚ)` is isomorphic to `ℚ[t]/(t^r)` (`deg t = 2`) via the graded `ℚ`-algebra
homomorphism sending the class of `t` to `p_z`; in particular `1, p_z, …, p_z^{r-1}` is a
homogeneous `ℚ`-basis of `H^*(D_z; ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology"]
theorem exceptional_fiber_cohomology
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
        let pZ : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
          (cochainModelComparison ℤ TD 2).hom
            (algebraicLineBundleFirstChernClass YD d bundle.2)
        let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
          (integralCoefficientMap TD 2).hom pZ
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let iz : Dz ⟶ TD := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) iz 2).hom p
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
      b k ∈ DirectSum.summand ℚ H (2 * k.val)) := by
  classical
  obtain ⟨hN, hRank, hRest⟩ :=
    exceptionalFiberComplexModelSpec_unpack_rest X Z i n r fX fZ hcomp hr hXdim hZdim
      (exceptionalFiberComplexModel X Z i n r fX fZ hcomp hr hXdim hZdim)
  obtain ⟨hrel, hSmoothAbs, hT2, hSC, hFiber⟩ :=
    exceptionalFiberModelRest_unpack X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hRest
  refine exceptionalFiberCohomologyRest_pack X Z i n r fX fZ hcomp hr hXdim hZdim ?_
  refine ⟨hN, hRank, ?_⟩
  exact exceptionalFiberCohomologyRest_ofBody X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank
    (exceptionalFiberCohomologyRest_of_data X Z i n r fX fZ hcomp hr hXdim hZdim
      hN hRank hrel hSmoothAbs hT2 hSC hFiber)

end HodgeAtoms
