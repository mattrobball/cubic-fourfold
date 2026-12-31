module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.lowest_exponent
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.reindexed_lowest_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.constant_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.constant_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

private theorem scalar_ne_zero (r : ℕ) (hr : 2 ≤ r) (j : ℕ) :
    ((qAmplitude r : ℂ) * qPhase r j) ≠ 0 := by
  apply mul_ne_zero
  · have hpos : (0 : ℝ) < Real.sqrt ((r : ℝ) - 1) := by
      apply Real.sqrt_pos.mpr
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [qAmplitude_def]
    exact_mod_cast (inv_pos.mpr hpos).ne'
  · rw [qPhase_def]
    exact Complex.exp_ne_zero _

private theorem stride_pos (r : ℕ) (hr : 2 ≤ r) :
    0 < (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) := by
  have h1 : (0 : ℤ) < (r : ℤ) - 1 := by omega
  rw [ramificationIndex_natCast]
  split_ifs
  · rw [Int.ediv_self h1.ne']
    exact one_pos
  · rw [Int.mul_ediv_cancel _ h1.ne']
    exact two_pos

private theorem center_exponent_injective {L : Type*} (stride amp : ℤ) (hst : 0 < stride) :
    Function.Injective fun l : L × ℤ => (l.1, stride * l.2 + amp) := by
  intro l l' hl
  have h1 := congrArg Prod.fst hl
  have h2 := congrArg Prod.snd hl
  dsimp only at h1 h2
  exact Prod.ext h1 (mul_left_cancel₀ hst.ne' (add_right_cancel h2))

/-- Let `v` be a homogeneous equivariant class whose restriction to the center component is an
ordinary class `φ` times `λ ^ n`. The center projection of index `j` of the lifted word on `v` has,
below one step above the exponent `amp - stride * n`, the single coefficient
`q_j * lambdaPhase r j ^ n • φ` at that exponent. -/
@[blueprint "center_fourier_columns_constant_word"]
theorem centerFourierColumns_constant_word
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let amp := centerAmplitudePower r hr
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let b := frame.basis
    let degree := frame.degree
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let V := masterOrdinaryCoordinateSubgroup N₁[X.over] →
      (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ
    let Filtration := Σ' (carrier : ℤ → Submodule ℂ V)
      (levels : ∀ w, ℕ → Submodule ℂ (carrier w)), ∀ w, Antitone (levels w)
    let ProjectionMaps (G : Filtration) := FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    ∀ (one : Fin N), frame.basis one = 1 →
      ∀ P : MasterFourierParameterSpace X I r hr codimension g
        (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)),
        GeometricFourierUnitFactorization X I r hr codimension g N
          frame.basis one frame.degree P →
      ∀ maps : ProjectionMaps G,
        CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps →
        ∀ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
          (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
            ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
              let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                if δ = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
          ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) (φ : HZ) (n : ℕ),
            (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
              (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).2.1 =
              ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φ *
                borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ n →
            ∀ (j : Fin (r - 1)) (k : ℤ), k < amp - stride * n + stride →
              (maps.center j d (embed d (word d v))).val (0, k) 0 =
                if k = amp - stride * n then
                  Polynomial.C (R := HCenter)
                    (((qAmplitude r : ℂ) * qPhase r j.val * lambdaPhase r j.val ^ n) • φ)
                else 0 := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro one hone P hP maps hmaps word hword d v φ n hφ j k hk
  obtain ⟨R, hR, hw⟩ := hword d v
  obtain ⟨-, -, bx, bt, cz, _vx, _vt, uz, hImg, -, -, -, -, -, hZ, hRe⟩ :=
    completedFourierProjections_input_data X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps d _ R hR
  obtain ⟨hv0, -, -, hReZ⟩ := hRe 0 0
  have hst := stride_pos r hr
  have hq := scalar_ne_zero r hr j.val
  rw [centerAmplitudePower_def] at hk ⊢
  set stride : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)
    with hstride
  set amp : ℤ := ((r : ℤ) * (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)) /
    (2 * ((r : ℤ) - 1)) with hamp
  -- the images over the zero exponent
  have hcz := masterFourierImages_center_leading X I r hr codimension g _ bx bt cz hImg 0 φ n
    ((congrArg (fun y => (masterBorelRestrictionHom X.over I g y).2.1)
      (masterFourierHomogeneousInput_constant_slice X I r hr codimension g ampleW frame d _ R
        hR)).trans (masterBorelRestrictionHom_constant_center X I g _ φ n hφ)) j
  -- the reindexing, in the trivial shift
  have hδ : ((0 : ℕ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        (0 : ℕ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))) = 0 := by
    rw [zero_nsmul, zero_nsmul, add_zero]
  have he : (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ =>
      (l.1 + (blowupSubstitutionCoordinates N₁[X.over]
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).1
          ((0 : ℕ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
            (0 : ℕ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))),
        stride * l.2 + amp + (blowupSubstitutionCoordinates N₁[X.over]
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).2
          ((0 : ℕ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
            (0 : ℕ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))))) =
      fun l => (l.1, stride * l.2 + amp) := by
    funext l
    rw [hδ, map_zero, map_zero, add_zero, add_zero]
  have hRe' := (congrArg (fun e => FourierCoefficientReindex e _ _) he).mp (hReZ j)
  obtain ⟨hallowed, hbelow, -⟩ := mem_fourierTargetPositivePiece_iff.mp (maps.center j _
    (TauCeti.ModuleTower.toLimQuotients (R := ℂ) _ _ ⟨_, hv0⟩)).2
  have hval := fourierCoefficientReindex_apply_of_injective hRe'
    (center_exponent_injective stride amp hst)
  have huzC : ∀ l m, l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      uz j l m = 0 := fun l m hl =>
    (smul_eq_zero_iff_right hq).mp ((hval l m).symm.trans
      (hallowed (l.1, stride * l.2 + amp) m (Or.inl hl)))
  -- the solution over the zero exponent
  obtain ⟨-, -, -, -, hprim⟩ :=
    geometricFourierUnitFactorization_center X I r hr codimension g N
      frame.basis one frame.degree P hP j
  obtain ⟨hex0, hexinj⟩ := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
  have hQW : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ≤
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
    refine le_trans ?_ (fourierInputCX_eq X I r hr codimension g).ge
    exact le_sup_left.trans le_sup_left
  have hlow := ordinaryFourierSolutionValue_lowest_exponent
    (masterCenterNormalData X I r hr codimension).1 _
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    (fun x hx y hy hxy => masterSourceCone_add_eq_zero X I r hr codimension g ampleW
      x (hQW hx) y (hQW hy) hxy) _
    (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2 hex0 hexinj
    (fun d => Complex.exp (hScalar r j.val *
      (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
    (by rw [hex0]; simp) (P.center j).primary
    (fun l m hl => ((P.center j).support l m (Or.inl fun h => hl h.1)).1)
    (fun k hk => (hprim k hk).1) (uz j) huzC (cz j) (hZ j)
  obtain ⟨B, hB⟩ := hbelow 0 0
  have hfin := fourierCoefficientReindex_lowest_term (0 : N₁[X.over] × (Fin 3 → ℤ)) 0 (uz j) _ _ (lambdaPhase r j.val ^ n)
    hq stride amp hst hRe' B hB (fun K p => cz j (0, K) 0 p) φ n hlow hcz k hk
  -- transport the evaluated coefficient to the weight of the word
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  let read (w : ℤ) (x : G.1 w) := (maps.center j w (TauCeti.ModuleTower.toLimQuotients (R := ℂ)
    (M := G.1 w) (G.2.1 w) (G.2.2 w) x)).val (0, k) 0
  have read_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w') (hxy : x.val = y.val) :
      read w x = read w' y := by
    subst w'
    exact congrArg (read w) (Subtype.ext hxy)
  have hxe : masterShiftedFourierWord X I r hr codimension g ampleW
      ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
      (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R = (word d v).val := by
    rw [show (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0
      from zero_nsmul _, show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 by simp]
    exact hw.symm
  have hread := read_congr (by simp) ⟨_, hv0⟩ (word d v) hxe
  with_reducible refine hread.symm.trans ?_
  exact hfin

end HodgeAtoms
