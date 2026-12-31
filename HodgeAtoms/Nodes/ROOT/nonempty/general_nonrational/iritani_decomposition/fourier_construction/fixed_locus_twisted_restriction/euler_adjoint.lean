module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.weight

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_chern_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.coarse_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.component_shift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.cap_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.betti_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


theorem bigJFixed_euler_list {I : Type*} {R : Type*} [Monoid R]
    (D : AffineEquivariantDMStack ℂ 1) (a : I → equivariantOperationalChowRing D)
    (b : I → R) (pair : LocalizedEquivariantChow D → R → ℂ)
    (h : ∀ j z q, pair (localizedEquivariantChowCap D (a j) z) q = pair z (q * b j))
    (s : List I) (z : LocalizedEquivariantChow D) (q : R) :
    pair (localizedEquivariantChowCap D (s.map a).prod z) q = pair z (q * (s.map b).prod) := by
  induction s generalizing q with
  | nil => simp [localizedEquivariantChowCap_one]
  | cons j s ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      Stack.localizedEquivariantChowCap_mul, mul_apply_eq_comp, h, ih, mul_assoc]

/-- On an image represented by a smooth scheme, cap by the twisted Euler
factors pairs against multiplication by the graded Euler polynomial. -/
theorem bigJFixed_euler_adjoint (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    {Y : Over S} (i : F.over ⟶ Y) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (StackOver.ofSlice H.val H.property.1 H.property.2))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (hχ : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1) :
    let Fc := trivialEquivariantDMStack H hH 1
    let G := Fc.toStackOver
    ∀ (x y : LocalizedEquivariantChow Fc)
      (f : StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y))),
    bigJFixedNormalCap F i V H hH χ x y f.left →
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G hH.1 hH.2.1 hH.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
        let ev := cmp.symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π hc f).val).hom
        ∀ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
          ev = (Point.continuousMap i).comp r →
          ∀ e : Polynomial (CohomologyRing F),
            e.toLaurent = gradedBundleEquivariantEulerClass F Wt V →
            ∀ (q : Polynomial (CohomologyRing F)) (l : ℤ),
              (bigJFixed_componentScalar A
                (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff x)
                ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                  (borelCohomologyRingPullback (R := ℂ) r hr
                    (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
                      (q * e))))).coeff l =
              (bigJFixed_componentScalar A
                (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff y)
                ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                  (borelCohomologyRingPullback (R := ℂ) r hr
                    (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
                      q)))).coeff l := by
  refine fun x y f hcap proper U π hc rsec hrsec hev e he q l => ?_
  let A := complexAlgebraicSpaceRealization.obj U
  letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  obtain ⟨w, hwEquiv, hwPoint, ddesc, hdesc, B, hBiso, hy⟩ :=
    (bigJFixedNormalCap_iff F i V H hH χ x y f.left).mp hcap
  let eFact : Wt → Polynomial (CohomologyRing F) := fun j =>
    ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
      Polynomial.C ((((j : ℤ) : ℂ) ^ ((V j).rank (genericPoint F.scheme) - i)) •
        (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
          ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
            ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
              OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
        Polynomial.X ^ ((V j).rank (genericPoint F.scheme) - i)
  have heq : e = (((Finset.univ : Finset Wt).sort (· ≤ ·)).map eFact).prod := by
    apply Polynomial.toLaurent_injective
    rw [he, gradedBundleEquivariantEulerClass_list_prod, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_sum, Polynomial.toLaurent_C_mul_X_pow, eFact]
  have hchern := bigJFixed_euler_chern F tf i V H hH coeff f w hwEquiv hwPoint
    ddesc hdesc B hBiso proper U π hc rsec hrsec hev
  have hsingle := bigJFixed_euler_weight_factor F tf V H hH χ coeff hχ ddesc hdesc B
    proper U π hc rsec hrsec hchern l
  let a := fun j : Wt => characterWeightEulerFactor (trivialEquivariantDMStack H hH 1)
    (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T H ddesc hdesc).left (B j))
    ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ)
  let pair := fun (z : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1)) (qq : Polynomial (CohomologyRing F)) =>
    (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff z)
      ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) rsec hrsec
          (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf qq)))).coeff l
  have result := bigJFixed_euler_list (trivialEquivariantDMStack H hH 1) a eFact pair hsingle
    ((Finset.univ : Finset Wt).sort (· ≤ ·)) x q
  exact (congrArg (fun v => pair x (q * v)) heq).trans
    (result.symm.trans (congrArg (fun z => pair z q) hy.symm))

end HodgeAtoms
