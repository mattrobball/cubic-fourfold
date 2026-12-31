module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.center_bridge
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_gaussian_linear
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_twisted_factors
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_divisor_class
import HodgeAtoms.Nodes.«def».iritani.center_substitution.input_series
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_cone
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_order
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_repeated
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.center_series_facts
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.master_big_j.api
import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.solution_value

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "Master[" X "," I "]" => masterBlowup (SmoothProjectiveComplexVariety.over X) I
local notation "Center[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- A homogeneous basis of the cohomology of a smooth projective variety in the first model of singular
cohomology. -/
theorem exists_homogeneousBasis_betti (Y : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ) (_ : Nonempty (Fin N))
      (φ : Module.Basis (Fin N) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin N → ℕ), ∀ t, ∃ c, φ t = DirectSum.of _ (deg t) c := by
  obtain ⟨N, b, deg, u, -, -, hb⟩ := exists_homogeneousBasis_with_one Y
  refine ⟨N, ⟨u⟩, b.map (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm, deg,
    fun t => ?_⟩
  obtain ⟨c, hc⟩ := hb t
  refine ⟨complexBettiCompare (TopCat.of (ComplexPoint Y.over)) (deg t) c, ?_⟩
  rw [Module.Basis.map_apply, hc]
  exact QRR.complexBettiToTauCeti_symm_of Y (deg t) c

/-- An equivariant frame of the master space is not empty. -/
theorem masterEquivariantFrame_index_nonempty (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K) : Nonempty (Fin K) := by
  letI : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X Master[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Master[X,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Master[X,I]) ℂ)).toRingHom
  haveI : Nonempty (ComplexPoint Master[X,I]) :=
    inferInstanceAs (Nonempty (ComplexPoint (masterEquivariantTarget X I).over))
  haveI := borelCohomologyRing_nontrivial (ComplexPoint Master[X,I])
  exact Module.Basis.index_nonempty frame.basis

open scoped Classical in
/-- The factors of the center transform of the restricted master J-function on every branch: their
support, degrees, initial values, and their value, the operator of the branch applied to the sum of the
restricted J-function over the curve classes with a given lattice coordinate. -/
theorem exists_masterCenterFactors
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let Z := Center[X,I,r,hr,codimension]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : DW) := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let bulkWeight (b : Fin K ×ₗ ℕ) : ℤ :=
      2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let scalar (j : Fin (r - 1)) : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
    letI : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
    ∃ (f : DW → ((Fin K ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology (ComplexPoint Master[X,I]) ℂ)
      (series : DW → ((Fin K ×ₗ ℕ) →₀ ℕ) → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)))
      (hfib : ∀ l, {d | coord d = l}.Finite),
      MasterEquivariantJFunction X I g frame f ∧
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (series d m)) ∧
      ∀ j : Fin (r - 1), ∃ (σ : _ × ℤ → ((Fin K ×ₗ ℕ) →₀ ℕ) → H)
        (u : _ × ℤ → ((Fin K ×ₗ ℕ) →₀ ℕ) → Polynomial H),
        (∀ x m, x.1 ∉ lat.2.1.1 ∨ (∃ b, Odd (bulkWeight b) ∧ 1 < m b) → σ x m = 0 ∧ u x m = 0) ∧
        (∀ x m (n : ℕ), (σ x m) n ≠ 0 → (n : ℤ) + (lat.1.2.2.2 x.1 - 2 * x.2) +
          m.sum (fun j n => (n : ℤ) * bulkWeight j) = 2) ∧
        (∀ x m (k n : ℕ), ((u x m).coeff k) n ≠ 0 → (n : ℤ) + 2 * (k : ℤ) +
          (lat.1.2.2.2 x.1 - 2 * x.2) + m.sum (fun j n => (n : ℤ) * bulkWeight j) = 0) ∧
        (∀ k : ℤ, k ≤ 0 → σ (0, k) 0 =
          if k = 0 then masterCenterBranchShift X I r hr codimension j else 0) ∧
        (∀ k : ℤ, k ≤ 0 → u (0, k) 0 =
          if k = 0 then Polynomial.C (scalar j • (1 : H)) else 0) ∧
        OrdinaryFourierSolutionConvergentValue Z bulkWeight
          (masterFourierNovikovExponents X I r hr codimension g).2.2 σ u
          (fun x m p => (scalar j • (IsNilpotent.exp
            (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j : H) *
              LaurentPolynomial.T (-1)) *
              ∑ d ∈ (hfib x.1).toFinset,
                (masterCenterChernGaussian X I r hr codimension j (series d m)).coeff x.2)).coeff p) := by
  classical
  intro Z FZ H DW lat coord bulkWeight scalar
  let W := masterEquivariantTarget X I
  let _ : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (Torus).X W.over := g.action
  let _ : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let _ : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  let _ : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
  have hW : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ) := by decide
  -- the center as a smooth projective variety
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    smoothOfRelativeDimension_dim Z
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap :=
    smoothOfRelativeDimension_dim Z
  haveI : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim Z
  -- the input series of the center
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety W
  let ω : AmpleRealDivisorClass (Master[X,I]).left :=
    { count := 1, count_pos := Nat.one_pos, lineBundle := fun _ => A, lineBundle_ample := fun _ => hA
      coefficient := fun _ => 1, coefficient_pos := fun _ => one_pos }
  obtain ⟨M, hM, φ, degree, hφ⟩ := exists_homogeneousBasis_betti Z
  obtain ⟨f, series, hf, hseries, ha00, hk, hkfin, hdeg⟩ :=
    masterCenterInputSeries_exists X I r hr codimension g ω frame φ degree hφ
  -- the lattices
  obtain ⟨rk, -, hrk, hEffTop, hexEff, hexfin, -⟩ :=
    exists_center_integral_rank X I r hr codimension g
  obtain ⟨RK, hRKpos, hRKfin⟩ := exists_effective_integral_rank Z
  obtain ⟨push, rd, hex⟩ := exists_center_exponent_hom X I r hr codimension g
  obtain ⟨-, -, -, -, hc1⟩ := centerExponentFacts X I r hr codimension g
  have hfac := master_curve_coordinate_mem_and_injective X I r hr codimension g
  let coordH : DW →+ _ := (AddMonoidHom.ofClass lat.1.2.1).comp
    ((AddMonoidHom.ofClass (masterBlowupCurveEquiv X.over I)).comp (AddSubmonoid.subtype DW))
  have hfib : ∀ l, {d | coord d = l}.Finite := fun l =>
    (Set.finite_singleton l).preimage hfac.2.injOn
  have hcoord0 : ∀ d, coordH d = 0 → d = 0 := fun d hd =>
    hfac.2 (hd.trans (map_zero coordH).symm)
  have hcoordval : ∀ d, (masterEffectiveOrdinaryCoordinate X I r hr codimension g d).val = coordH d :=
    fun d => masterEffectiveOrdinaryCoordinate_val X I r hr codimension g d
  let e : effectiveNumericalCurveClasses Z.structureMap →+ _ :=
    AddSubmonoid.subtype (effectiveNumericalCurveClasses Z.structureMap)
  have hex1 : ∀ d, ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 = push (e d) :=
    fun d => congrArg Prod.fst (hex d)
  have hex2 : ∀ d, ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 = rd (e d) :=
    fun d => congrArg Prod.snd (hex d)
  have hpushFin : ∀ l, {y ∈ effectiveNumericalCurveClasses Z.structureMap | push y = l}.Finite := by
    intro l
    refine ((hexfin l).image Subtype.val).subset ?_
    rintro y ⟨hy, hl⟩
    exact ⟨⟨y, hy⟩, (hex1 ⟨y, hy⟩).trans hl, rfl⟩
  have hK : Nonempty (Fin K ×ₗ ℕ) := by
    obtain ⟨i⟩ := masterEquivariantFrame_index_nonempty X I g frame
    exact ⟨toLex (i, 0)⟩
  obtain ⟨ρ, hρ, hδ⟩ := exists_masterCenterBranchShift_divisor X I r hr codimension g
  refine ⟨f, series, hfib, hf, hseries, fun j => ?_⟩
  obtain ⟨input, τ, v, hinput, hv0, hsupp, hτ, hv, hval⟩ :=
    exists_masterCenterTwistedFactors X I r hr codimension g φ degree hφ j
  obtain ⟨G, hG, hGf⟩ := exists_masterCenterChernGaussian_linear X I r hr codimension j
  have hmain := exists_center_convergentValue Z lat.2.1.1 rk hrk hEffTop coordH hfac.1 hcoord0 hfib
    lat.1.2.2.2 (sourceExponentFacts X I r hr codimension g).2.2.2.2 bulkWeight degree
    (effectiveNumericalCurveClasses Z.structureMap) RK hRKpos hRKfin push rd
    ?hpushEff ?hpushInj hpushFin e Subtype.val_injective (fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, ?hrange⟩)
    ?hc1 (φ.map (complexBettiToTauCeti (TopCat.of FZ))) series (fun i n k => ha00 (toLex (i, toLex (n, k))))
    hk hkfin ?hdeg
    (masterCenterExpansion_of_repeated X I r hr codimension g frame f series hf hseries)
    (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ) ?hJodd ?hJorder ?hbridge
    ρ ?hδ (hScalar r j.val) (masterCenterBranchShift X I r hr codimension j) (hρ j)
    (isNilpotent_masterCenterBranchShift X I r hr codimension j) (scalar j)
    (centerBranchScalar_ne_zero r hr j.val) G hGf input hinput τ v hv0 hsupp hτ hv ?hval
  case hpushEff =>
    intro y hy
    exact (hex1 ⟨y, hy⟩) ▸ hexEff ⟨y, hy⟩
  case hpushInj =>
    exact fun y hy hy0 => effective_zero_of_finite_zero_fiber _ RK hRKpos push (hpushFin 0) y hy hy0
  case hrange =>
    rintro ⟨d, rfl⟩
    exact d.2
  case hc1 =>
    intro d
    rw [← hex1, ← hex2]
    exact hc1 d
  case hdeg =>
    intro b d m h
    have h1 := hdeg b d m h
    exact ⟨h1.1.trans (congrArg (fun y => lat.1.2.2.2 y + _) (hcoordval d)), h1.2⟩
  case hJodd =>
    intro d m h p
    rw [masterCenterTwistedBigJ_eq X I r hr codimension g φ degree hφ hW]
    exact twistedBigJCoefficient_of_repeated _ _ _ _ _ d m h p
  case hJorder =>
    intro d
    rw [masterCenterTwistedBigJ_eq X I r hr codimension g φ degree hφ hW]
    exact twistedBigJCoefficient_order_bound _ _ _ _ _ d
      (eulerNormalizationTwistedCorrelator_order_bound Z hW _ d)
  case hbridge =>
    intro hEff α u hα hα0 hu s hs p a
    refine masterCenterExpansion_eq_substitution X I r hr codimension g frame φ degree hφ f series
      hf hseries hEff hfib α u hα hα0 (fun d t => ?_) s hs p a
    rw [hex1]
    convert hu d t
  case hδ =>
    intro d β hβ
    rw [← hex2]
    exact hδ d β hβ
  case hval =>
    simp only [hG, ← hex2]
    exact hval
  obtain ⟨σ, u, h1, h2, h3, h4, h5, h6⟩ := hmain
  refine ⟨σ, u, h1, h2, h3, h4, h5, ?_⟩
  have hexp : (fun d => (push (e d), rd (e d))) =
      (masterFourierNovikovExponents X I r hr codimension g).2.2 := funext fun d => (hex d).symm
  rw [hexp] at h6
  have hGfun : ⇑G = masterCenterChernGaussian X I r hr codimension j := funext hG
  rw [hGfun] at h6
  exact h6

end HodgeAtoms
