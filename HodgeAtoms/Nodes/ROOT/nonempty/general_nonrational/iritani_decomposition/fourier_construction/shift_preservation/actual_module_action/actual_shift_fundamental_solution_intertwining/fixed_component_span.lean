module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Algebra.Ring.GeomSum

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The fixed components span the Borel cohomology of the master blowup after inverting the
equivariant parameter. For every class `c` there are a natural number `N` and classes on the
three fixed components `X̃ = Bl_Z X`, `X` and `Z` whose supported Gysin pushforwards sum to
`λ^N · c`. -/
theorem masterBorelSupportGysin_spans
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Blc[X,I]
    let Z := Zc[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
    ∀ c : BorelCohomologyRing (ComplexPoint W) ℂ,
      ∃ N : ℕ, ∃ (qXt : BorelCohomologyRing (ComplexPoint Xt) ℂ)
        (qX : BorelCohomologyRing (ComplexPoint X) ℂ)
        (qZ : BorelCohomologyRing (ComplexPoint Z) ℂ),
        borelLambda (ComplexPoint W) ℂ ^ N * c =
          push.1 qXt + push.2.1 qX + push.2.2 qZ := by
  dsimp only
  let W := W[X,I]
  let Xt := Blc[X,I]
  let Z := Zc[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let ρ := masterBorelRestriction (R := ℂ) X I g
  let O := ordinaryToBorelCohomology (ComplexPoint Xt) (fun _ _ => rfl)
  let D : OrdinaryCohomologyRing (ComplexPoint Xt) ℂ :=
    DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Xt)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
      (masterExceptionalDivisorClass X I g)
  let OD : BorelCohomologyRing (ComplexPoint Xt) ℂ := O D
  have hOD_nil : IsNilpotent OD := by
    let nX := TopologicalSpace.dim X.left
    letI : SmoothOfRelativeDimension nX X.hom :=
      SmoothOfRelativeDimension.of_isIntegral X.hom
    letI : SmoothOfRelativeDimension nX (Blc[X,I]).hom :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom nX I
    letI : IsProjective (Blc[X,I]).hom := (blowup_projectivity (X := X) I).2
    letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint Xt) :=
      complexChartRealCharts nX (ComplexPoint Xt)
    have hD_nil : IsNilpotent D := by
      refine ⟨2 * nX + 1, ?_⟩
      rw [DirectSum.ofPow]
      have hgt : 2 * nX < (2 * nX + 1) • 2 := by
        rw [smul_eq_mul]
        nlinarith
      have h0 : ∀ x : (TopCat.of (ComplexPoint Xt)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((2 * nX + 1) • 2), x = 0 :=
        fun x => cohomology_eq_zero_of_gt (K := ℂ) (B := ComplexPoint Xt) (2 * nX) hgt x
      exact (congrArg (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Xt)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) ((2 * nX + 1) • 2))
        (h0 _)).trans (map_zero _)
    obtain ⟨m, hm⟩ := hD_nil
    refine ⟨m, ?_⟩
    change (O D) ^ m = 0
    rw [← map_pow, hm, map_zero]
  obtain ⟨m, hm⟩ := hOD_nil
  have hfac : (borelLambda (ComplexPoint Xt) ℂ - OD) *
      (∑ i ∈ Finset.range m, (borelLambda (ComplexPoint Xt) ℂ) ^ i * OD ^ (m - 1 - i)) =
      (borelLambda (ComplexPoint Xt) ℂ) ^ m := by
    have hcomm : Commute (borelLambda (ComplexPoint Xt) ℂ) OD :=
      (commute_iff_eq _ _).mpr (borelLambda_comm (ComplexPoint Xt) ℂ OD)
    have h := hcomm.mul_geom_sum₂ m
    rw [hm, sub_zero] at h
    exact h
  have hρ_lam : (ρ (borelLambda (ComplexPoint W) ℂ)).2.2 =
      borelLambda (ComplexPoint Xt) ℂ := by
    rw [masterBorelRestriction_apply X I g]
    exact borelCohomologyRingPullback_lambda _ _
  have hs := masterBorelSupportRestrictions X I r hr hcodim g
  have hker := (masterBorelBlowupCoordinates X I r hr hcodim g).2.2
  intro c
  let qXt : BorelCohomologyRing (ComplexPoint Xt) ℂ :=
    (∑ i ∈ Finset.range m, (borelLambda (ComplexPoint Xt) ℂ) ^ i * OD ^ (m - 1 - i)) *
      (ρ c).2.2
  have hqXt : (borelLambda (ComplexPoint Xt) ℂ - OD) * qXt =
      (borelLambda (ComplexPoint Xt) ℂ) ^ m * (ρ c).2.2 := by
    change (borelLambda (ComplexPoint Xt) ℂ - OD) *
      ((∑ i ∈ Finset.range m, (borelLambda (ComplexPoint Xt) ℂ) ^ i * OD ^ (m - 1 - i)) *
        (ρ c).2.2) = _
    rw [← mul_assoc, hfac]
  let f : BorelCohomologyRing (ComplexPoint W) ℂ :=
    borelLambda (ComplexPoint W) ℂ ^ m * c - push.1 qXt
  have hf : (ρ f).2.2 = 0 := by
    have h1 : (ρ (borelLambda (ComplexPoint W) ℂ ^ m * c)).2.2 =
        (borelLambda (ComplexPoint Xt) ℂ) ^ m * (ρ c).2.2 := by
      rw [map_mul, map_pow]
      change (ρ (borelLambda (ComplexPoint W) ℂ)).2.2 ^ m * (ρ c).2.2 = _
      rw [hρ_lam]
    have h2 : (ρ (push.1 qXt)).2.2 =
        (borelLambda (ComplexPoint Xt) ℂ - OD) * qXt := hs.1 qXt
    change (ρ (borelLambda (ComplexPoint W) ℂ ^ m * c - push.1 qXt)).2.2 = 0
    rw [map_sub]
    change (ρ (borelLambda (ComplexPoint W) ℂ ^ m * c)).2.2 -
        (ρ (push.1 qXt)).2.2 = 0
    rw [h1, h2, hqXt, sub_self]
  obtain ⟨qX, qZ, hf'⟩ := hker f hf
  refine ⟨m, qXt, qX, qZ, ?_⟩
  have hsum : borelLambda (ComplexPoint W) ℂ ^ m * c =
      push.1 qXt + (push.2.1 qX + push.2.2 qZ) := by
    have h : borelLambda (ComplexPoint W) ℂ ^ m * c - push.1 qXt =
        push.2.1 qX + push.2.2 qZ := hf'
    rw [← h]
    abel
  rw [hsum, add_assoc]

end HodgeAtoms
