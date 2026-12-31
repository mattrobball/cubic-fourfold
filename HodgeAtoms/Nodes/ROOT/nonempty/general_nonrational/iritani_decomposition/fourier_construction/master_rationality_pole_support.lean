module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients.finite_homological_support
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.masterCorrelatorLinearRecurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.masterSpecialPoleRecurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.masterInfinityPoleRecurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.linear_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.master_restrictions

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped BigOperators MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Rationality and pole support for the master space `W`: under the Borel-stage
pullback compatibility for the actual mixed stable-map coefficients on `W`
(the `GeometricBorelFundamentalSolutionInputs W B cor` hypothesis, as in
`master_series_finiteness`), for every effective numerical degree `δ` and
bulk monomial `m` the coefficient `f_δ` of `Q^δ` in `f = M_W(θ)v` (the
`genusZeroFundamentalSolution B bulk odd cor v vOdd δ m j` coefficients in
`z⁻ʲ`) is the expansion at `z = ∞` of an element of the localized rational
Givental space `H^*_{T×ℂˣ}(W)_loc`; its restrictions to the fixed components
`X`, `Z` and `X̃` are regular along `λ = 0` (they admit a fraction
representation whose homogeneous denominator is not divisible by `λ`); if
`k > 0` and the restriction to `X̃` has a pole along `λ + kz = 0` then
`δ - k·y` is effective, i.e. in the coordinates of `master_data` the
coordinate of `δ` lies in `(0,0,k,0) + Q_W`; if `k > 0` and the restriction
to `X` has a pole along `λ - kz = 0` then `δ - k·(x - y)` is effective,
i.e. the coordinate of `δ` lies in `(0,k,-k,0) + Q_W`. No residue formula
is claimed. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support"]
theorem masterRationalityPoleSupport
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj gKir
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool)
        (v : HT) (vOdd : Bool) (δ : D) (m : J →₀ ℕ),
        let coeff : ℤ → HT := fun i =>
          if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd δ m 0
          else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd δ m (-i).toNat
          else 0
        ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
          BorelLoopExpansionAtInfinity Wpt ℂ w coeff ∧
          (∃ (s : ↥(Submonoid.closure
                {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
              (p : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ),
              (masterBorelRestrictionHom X.over I gKir w).1 =
                Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p ∧
                ¬ MvPolynomial.X true ∣ s.val) ∧
          (∃ (s : ↥(Submonoid.closure
                {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
              (p : BorelLoopCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
              (masterBorelRestrictionHom X.over I gKir w).2.1 =
                Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p ∧
                ¬ MvPolynomial.X true ∣ s.val) ∧
          (∃ (s : ↥(Submonoid.closure
                {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
              (p : BorelLoopCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ),
              (masterBorelRestrictionHom X.over I gKir w).2.2 =
                Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p ∧
                ¬ MvPolynomial.X true ∣ s.val) ∧
          (∀ k : ℕ, 0 < k →
            HasPoleAlongHomogeneousParameter (ComplexPoint Bl[X.over,I])
              (MvPolynomial.X true + (k : ℂ) • MvPolynomial.X false)
              (masterBorelRestrictionHom X.over I gKir w).2.2 →
            ∃ e : lat.2.1.1,
              lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
                (0, ![0, (k : ℤ), 0]) + e.val) ∧
          (∀ k : ℕ, 0 < k →
            HasPoleAlongHomogeneousParameter (ComplexPoint X.over)
              (MvPolynomial.X true - (k : ℂ) • MvPolynomial.X false)
              (masterBorelRestrictionHom X.over I gKir w).1 →
            ∃ e : lat.2.1.1,
              lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
                (0, ![(k : ℤ), -(k : ℤ), 0]) + e.val) := by
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) := masterTargetMulAction gKir
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) := masterTarget_continuousSMul gKir
  refine fun B cor hgeo {_} _ bulk odd v vOdd δ m => ?_
  obtain ⟨l, w, hw⟩ := masterCorrelatorLinearRecurrence X I r hr hcodim gKir B cor hgeo δ
    m.toMultiset.toList.length
  obtain ⟨s, p, _, hs, hexp⟩ :=
    genusZeroFundamentalSolution_expansion_of_linear_recurrence
      (ComplexPoint (masterEquivariantTarget X I).over) δ m Finset.univ w B bulk odd cor v vOdd hw
  obtain ⟨⟨px, hx⟩, ⟨pz, hz⟩, ⟨pt, ht⟩, hp, hm⟩ :=
    masterBorelRestrictionHom_regular_and_pole_support X.over I gKir _ _ s p rfl hs hexp
  refine ⟨_, hexp, ⟨s, px, hx⟩, ⟨s, pz, hz⟩, ⟨s, pt, ht⟩, ?_, ?_⟩
  · obtain ⟨K, hK, e, N, hrec, heff⟩ :=
      masterSpecialPoleRecurrence X I r hr hcodim gKir B cor hgeo bulk odd v vOdd δ m
    exact fun k hk pole => heff k (hp K hK e N hrec k hk pole)
  · obtain ⟨K, hK, e, N, hrec, heff⟩ :=
      masterInfinityPoleRecurrence X I r hr hcodim gKir B cor hgeo bulk odd v vOdd δ m
    exact fun k hk pole => heff k (hm K hK e N hrec k hk pole)

end HodgeAtoms
