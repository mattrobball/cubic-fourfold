module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_term
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.finite.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.convolution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values.core

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A polynomial with cohomology coefficients vanishes when all graded parts of all its
coefficients vanish. -/
private theorem ordinaryPolynomial_eq_zero_of_coeff {Y : Type} [TopologicalSpace Y]
    {v : Polynomial (OrdinaryCohomologyRing Y ℂ)} (h : ∀ k n, (v.coeff k) n = 0) : v = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_zero]
  exact DFinsupp.ext fun n => h k n

/-- The curve coordinate of the master space starts at zero, is injective, and only finitely many
effective classes stay below a given exponent in each of the three cones. -/
private theorem masterCurveCoordinate_cones (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : N₁[X.over] × (Fin 3 → ℤ) := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    coord 0 = 0 ∧ Function.Injective coord ∧ lat.1.2.2.2 (coord 0) = 0 ∧
      (∀ l, {d : D | l - coord d ∈ lat.2.1.2.1}.Finite) ∧
      (∀ l, {d : D | l - coord d ∈ lat.2.1.2.2}.Finite) ∧
      ∀ l, {d : D | l - coord d ∈ lat.2.1.1}.Finite := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  intro D lat coord
  have h0 : coord 0 = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val) = 0
    rw [ZeroMemClass.coe_zero, map_zero, map_zero]
  have hinj : Function.Injective coord := fun d1 d2 hd =>
    Subtype.ext ((masterBlowupCurveEquiv X.over I).injective
      (HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
        codimension _ g hd))
  have hmem : ∀ d : D, coord d ∈ lat.2.1.1 := fun d =>
    ⟨masterBlowupCurveEquiv X.over I d.val,
      masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
  have hfin := masterFourierHomogeneousInput_finite X I r hr codimension g ω
  refine ⟨h0, hinj, by rw [h0, map_zero], fun l => ?_, fun l => ?_, fun l => ?_⟩
  · exact ((hfin l).1.preimage hinj.injOn).subset fun d hd => ⟨hmem d, hd⟩
  · exact ((hfin l).2.1.preimage hinj.injOn).subset fun d hd => ⟨hmem d, hd⟩
  · exact ((hfin l).2.2.1.preimage hinj.injOn).subset fun d hd => ⟨hmem d, hd⟩

open scoped Classical in
/-- The Fourier images of the scalar combinations of homogeneous lifts of a basis are the scalar
combinations of fixed values, whose leading terms on the blowup are the basis. -/
@[blueprint "master_fourier_homogeneous_input_frame_values"]
theorem masterFourierHomogeneousInput_frame_values (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
    (by
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (lifts : Fin K → H) (deg : Fin K → ℕ),
          (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
          (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)) = (β i) (deg i)) →
        ∃ (vx : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
          (vt : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (uz : Fin K → Fin (r-1) → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
          (∀ i, vt i 0 0 = Polynomial.C (β i) ∧
            good CX wt (deg i) (fun l m k n => ((vx i l m).coeff k) n ≠ 0) ∧
            good Ct wt (deg i) (fun l m k n => ((vt i l m).coeff k) n ≠ 0) ∧
            ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2) (deg i)
                (fun l m k n => ((uz i j l m).coeff k) n ≠ 0) ∧
              ∀ l m, ∃ low : ℤ, ∀ k < low, uz i j (l,k) m = 0) ∧
          ∀ (w : ℤ) (c : Fin K → D → M → Polynomial ℂ),
            (∀ i, FourierChamberScalarWeight Set.univ (fun d => wt (coord d)) θ (w - deg i) (c i)) →
          ∃ (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
            (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
            (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (vx' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (vt' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (uz' : Fin K → Fin (r-1) → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
            (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p d m (a, n) =
              ∑ i : Fin K, Polynomial.C ((c i d m).coeff n) * b.repr (lifts i) a) ∧
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R ∧
            MasterFourierImages X I r hr codimension g M (slice R) bx bt cz ∧
            OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
              (fun l m => ∑ i, vx' i l m) bx ∧
            OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
              (fun l m => ∑ i, vt' i l m) bt ∧
            (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
              (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
              (P.center j).primary (fun l m => ∑ i, uz' i j l m) (cz j)) ∧
            ∀ i, (∃ scalar : Λ → M → Polynomial ℂ, FourierCoefficientReindex coord (c i) scalar ∧
                FourierChamberScalarAction θ scalar (vx i) (vx' i) ∧
                FourierChamberScalarAction θ scalar (vt i) (vt' i)) ∧
              ∃ scalar : (Λ × ℤ) → M → Polynomial ℂ,
                FourierCoefficientReindex (fun d : D => (coord d, (0 : ℤ))) (c i) scalar ∧
                ∀ j, FourierChamberScalarAction θ scalar (uz i j) (uz' i j) : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b one degree hb1 hdeg θ bw good goodC P hP K β lifts deg hlifts hkirwan
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨Vx, Vt, Uz, hfam, hvalues⟩ :=
    masterFourierHomogeneousInput_values X I r hr codimension g ω N b one degree hb1 hdeg P hP
  have hreprdeg : ∀ (i : Fin K) (a : Fin N) (k : ℕ), ((b.repr (lifts i)) a).coeff k ≠ 0 →
      degree a + 2 * k = deg i := by
    intro i a k hk
    apply borelBasis_repr_degree _ b degree _ (lifts i) (deg i) _ a k hk
    · intro p y
      rfl
    · exact hdeg
    · intro k' hk'
      exact (hlifts i k' hk').1
  obtain ⟨hcoord0, hinj, hwt0, hconeX, hconeT, hconeZ⟩ :=
    masterCurveCoordinate_cones X I r hr codimension g ω
  have hprimary0 : P.blowup.primary 0 0 = 0 :=
    (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N b one degree hdeg
      P hP).2.1
  refine frameValues_of_convolution θ coord hcoord0 hinj CX Ct QW hconeX hconeT hconeZ
    (fun d => wt (coord d)) hwt0 degree (MasterFourierHomogeneousInput X I r hr codimension g ω N b degree)
    (fun w p hw => exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hdeg
      w p hw)
    (fun R bx bt cz => MasterFourierImages X I r hr codimension g M (slice R) bx bt cz)
    (fun v bx => OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary v bx)
    (fun v bt => OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary v bt)
    (fun j v cz => OrdinaryFourierSolutionValue Z θ ex.2.2
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (P.center j).primary v (cz j))
    (fun w v => good CX wt w (fun l m k n => ((v l m).coeff k) n ≠ 0))
    (fun w v => good Ct wt w (fun l m k n => ((v l m).coeff k) n ≠ 0))
    (fun w v => goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2) w
      (fun l m k n => ((v l m).coeff k) n ≠ 0) ∧ ∀ l m, ∃ low : ℤ, ∀ k < low, v (l,k) m = 0)
    Vx Vt Uz
    (fun a l m hl => ordinaryPolynomial_eq_zero_of_coeff fun k n =>
      not_not.mp fun hne => hl ((hfam a).1 l m k n hne).1)
    (fun a l m hl => ordinaryPolynomial_eq_zero_of_coeff fun k n =>
      not_not.mp fun hne => hl ((hfam a).2.1 l m k n hne).1)
    (fun a j l m hl => ordinaryPolynomial_eq_zero_of_coeff fun k n =>
      not_not.mp fun hne => hl (((hfam a).2.2 j).1 l m k n hne).1)
    (fun w p R hR => ?_) (fun i => b.repr (lifts i)) deg hreprdeg
    (fun i v => v 0 0 = Polynomial.C (β i))
    (fun i R bx bt cz vt hR hI hT hG => ?_)
  · obtain ⟨bx, bt, cz, vx, vt, uz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hvalues w p R hR
    exact ⟨bx, bt, cz, vx, vt, uz, h1, h2, h3, h4, h5, h6, h7,
      fun l m => (h8 l m).trans (fourierConvolutionValue_def θ coord Vx p l m).symm,
      fun l m => (h9 l m).trans (fourierConvolutionValue_def θ coord Vt p l m).symm,
      fun j l m => (h10 j l m).trans
        (fourierConvolutionValue_prod_def θ coord (fun a => Uz a j) p l m).symm⟩
  · refine masterFourierHomogeneousInput_leading_term X I r hr codimension g ω h N b degree hdeg P
      hprimary0 (deg i) (lifts i) (fun k hk => (hlifts i k hk).1) (β i)
      (fun k hk => (hlifts i k hk).2) (hkirwan i) R (by convert hR) bx bt cz vt hI hT ?_
    intro l m hlm
    refine ordinaryPolynomial_eq_zero_of_coeff fun k n => not_not.mp fun hne => ?_
    obtain ⟨h1, h2, -⟩ := hG l m k n hne
    rcases hlm with hl | ⟨j, hj, hj'⟩
    · exact hl h1
    · exact absurd (h2 j hj) (not_le.mpr hj')

end HodgeAtoms
