module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_sum
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions_images
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions_weights
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.convolution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import Mathlib.Data.Finsupp.Interval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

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

open scoped Classical in
/-- A master family which is the convolution of a homogeneous positive input `p` with families `f a`
(indexed by a direction and a power of `λ`) has Fourier images and positive
solution values as soon as every `f a` has them. The solution values keep the chamber supports, the
vanishing on repeated odd variables and the weights. They are the convolutions of `p` with the values
of the families `f a`, so each of their exponents is that of a curve class occurring in `p` plus an
element of the cone. -/
@[blueprint "fourier_input_convolution_solutions"]
theorem fourierInputConvolution_solutions (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    (by
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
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
    exact ∀ (degree : Fin N → ℕ),
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ) (B : Type) (δ : B → ℤ)
        (f : B × ℕ → D → M → LocalizedBorelLoopCohomology F ℂ)
        (bx : B × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : B × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : B × ℕ → Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (vx : B × ℕ → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
        (vt : B × ℕ → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (uz : B × ℕ → Fin (r-1) → (Λ × ℤ) → M →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
        (∀ a : B × ℕ, MasterFourierImages X I r hr codimension g M (f a) (bx a) (bt a) (cz a) ∧
          OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary (vx a) (bx a) ∧
          OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary (vt a) (bt a) ∧
          (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
            (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
            (P.center j).primary (uz a j) (cz a j)) ∧
          good CX wt (δ a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((vx a l m).coeff k) n ≠ 0) ∧
          good Ct wt (δ a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((vt a l m).coeff k) n ≠ 0) ∧
          ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2)
              (δ a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((uz a j l m).coeff k) n ≠ 0) ∧
            ∀ l m, ∃ low : ℤ, ∀ k < low, uz a j (l,k) m = 0) →
        ∀ (w : ℤ) (p : D → M → ((B × ℕ) →₀ Polynomial ℂ)),
          (∀ d m, (∃ j, Odd (θ j) ∧ 1 < m j) → p d m = 0) →
          (∀ d m a k n, ((p d m (a, k)).coeff n) ≠ 0 →
            wt (coord d) + bw m + δ a + 2 * (k : ℤ) + 2 * (n : ℤ) = w) →
          ∀ (fp : D → M → LocalizedBorelLoopCohomology F ℂ),
          (∀ (d : D) (m : M), fp d m = if ∃ j, Odd (θ j) ∧ 1 < m j then 0 else
            ∑ᶠ s : {s : (D × D) × (M × M) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
              (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
                  (localizedZ F ^ q.1.2 * f (q.1.1, q.2) s.1.1.2 s.1.2.2 :
                    LocalizedBorelLoopCohomology F ℂ) : LocalizedBorelLoopCohomology F ℂ)) →
          ∃ (bx' : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (bt' : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (cz' : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (vx' : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (vt' : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (uz' : Fin (r-1) → (Λ × ℤ) → M →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
            MasterFourierImages X I r hr codimension g M fp bx' bt' cz' ∧
            OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx' bx' ∧
            OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt' bt' ∧
            (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
              (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
              (P.center j).primary (uz' j) (cz' j)) ∧
            good CX wt w (fun l m k n => ((vx' l m).coeff k) n ≠ 0) ∧
            good Ct wt w (fun l m k n => ((vt' l m).coeff k) n ≠ 0) ∧
            (∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2) w
                (fun l m k n => ((uz' j l m).coeff k) n ≠ 0) ∧
              ∀ l m, ∃ low : ℤ, ∀ k < low, uz' j (l,k) m = 0) ∧
            -- the values are the convolutions of `p` with the values of the families
            (∀ (l : Λ) (m : M), vx' l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
              ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
                (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                    ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) ^ q.1.2 * vx (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
                      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))) ∧
            (∀ (l : Λ) (m : M), vt' l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
              ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
                (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                    ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) ^ q.1.2 * vt (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
                      Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))) ∧
            (∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M), uz' j l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
              ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
                (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                    ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ^ q.1.2 * uz (q.1.1, q.2) j (l.1 - coord s.1, l.2) s.2.1.2 :
                      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))) ∧
            -- every exponent is that of a curve class of the input plus an element of the cone
            (∀ (l : Λ) (m : M), vx' l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - coord d ∈ CX) ∧
            (∀ (l : Λ) (m : M), vt' l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - coord d ∈ Ct) ∧
            ∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M), uz' j l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l.1 - coord d ∈ QW : Prop) := by
  dsimp only
  intro degree P B δ f bx bt cz vx vt uz hH w p hpodd hpwt fp hfp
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
  let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
  let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
    ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
      (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
  let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ)
      (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
    ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
      (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
  let convX : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) := fun l m =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) ^ q.1.2 *
              vx (q.1.1, q.2) (l - coord s.1) s.2.1.2))
  let convT : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) := fun l m =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) ^ q.1.2 *
              vt (q.1.1, q.2) (l - coord s.1) s.2.1.2))
  let convZ : Fin (r-1) → (Λ × ℤ) → M →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) := fun j l m =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ^ q.1.2 *
              uz (q.1.1, q.2) j (l - (coord s.1, 0)) s.2.1.2))
  let convBX : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ := fun l m z =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            bx (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2))
  let convBT : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ := fun l m z =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            bt (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2))
  let convCZ : Fin (r-1) → (Λ × ℤ) → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ := fun j l m z =>
    if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            cz (q.1.1, q.2) j (l - (coord s.1, 0)) s.2.1.2 (z - q.1.2))
  classical
  have hcoord_mem : ∀ d : D, coord d ∈ QW := by
    obtain ⟨_, -, -, h1, -, -⟩ := fourierInputEnergyX_exists X I r hr codimension g
    exact h1
  have hcoordCX : ∀ d : D, coord d ∈ CX := by
    intro d
    have h2 : coord d ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} :=
      AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left (hcoord_mem d))
    show coord d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1
    rw [fourierInputCX_eq X I r hr codimension g]
    exact h2
  have hcoordCt : ∀ d : D, coord d ∈ Ct := by
    intro d
    have h2 : coord d ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} :=
      AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left (hcoord_mem d))
    show coord d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2
    rw [fourierInputCt_eq X I r hr codimension g]
    exact h2
  have hcone_fin := fourierInputConeFinite_and_antidiagonal X I r hr codimension g
  have hexpX : ∀ d : effectiveNumericalCurveClasses X.structureMap, ex.1 d ∈ CX :=
    fourierInputExponentX_mem X I r hr codimension g
  have hexpT : ∀ d : effectiveNumericalCurveClasses Xt.structureMap, ex.2.1 d ∈ Ct :=
    fourierInputExponentT_mem X I r hr codimension g
  have hexpZfst : ∀ d : effectiveNumericalCurveClasses Z.structureMap, (ex.2.2 d).1 ∈ QW :=
    fourierInputExponentZ_fst_mem X I r hr codimension g
  have hτX : ∀ l m, P.source.primary l m ≠ 0 → l ∈ CX := by
    intro l m hne
    by_contra hmem
    exact hne (P.source.support l m (Or.inl hmem)).1
  have hτT : ∀ l m, P.blowup.primary l m ≠ 0 → l ∈ Ct := by
    intro l m hne
    by_contra hmem
    exact hne (P.blowup.support l m (Or.inl hmem)).1
  have hτZ : ∀ (j : Fin (r - 1)) (l : Λ × ℤ) (m : M),
      (P.center j).primary l m ≠ 0 → l.1 ∈ QW := by
    intro j l m hne
    by_contra hl1
    exact hne ((P.center j).support l m (Or.inl fun h => hl1 h.1)).1
  have hvAX : ∀ a x n, vx a x n ≠ 0 → x ∈ CX := by
    intro a x n hne
    have hex : ∃ k, (vx a x n).coeff k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Polynomial.ext fun k => by rw [hcon k, Polynomial.coeff_zero])
    obtain ⟨k, hk⟩ := hex
    have hex2 : ∃ n', ((vx a x n).coeff k) n' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hk (DFinsupp.ext fun n' => by simp [hcon n'])
    obtain ⟨n', hn'⟩ := hex2
    exact ((hH a).2.2.2.2.1 x n k n' hn').1
  have hvAT : ∀ a x n, vt a x n ≠ 0 → x ∈ Ct := by
    intro a x n hne
    have hex : ∃ k, (vt a x n).coeff k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Polynomial.ext fun k => by rw [hcon k, Polynomial.coeff_zero])
    obtain ⟨k, hk⟩ := hex
    have hex2 : ∃ n', ((vt a x n).coeff k) n' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hk (DFinsupp.ext fun n' => by simp [hcon n'])
    obtain ⟨n', hn'⟩ := hex2
    exact ((hH a).2.2.2.2.2.1 x n k n' hn').1
  have hvAZq : ∀ (j : Fin (r - 1)) a x n, uz a j x n ≠ 0 → x.1 ∈ QW := by
    intro j a x n hne
    have hex : ∃ k, (uz a j x n).coeff k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Polynomial.ext fun k => by rw [hcon k, Polynomial.coeff_zero])
    obtain ⟨k, hk⟩ := hex
    have hex2 : ∃ n', ((uz a j x n).coeff k) n' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hk (DFinsupp.ext fun n' => by simp [hcon n'])
    obtain ⟨n', hn'⟩ := hex2
    exact ((hH a).2.2.2.2.2.2 j).1 x n k n' hn' |>.1
  have hbx : ∀ a x n z, bx a x n z ≠ 0 → x ∈ CX := fun a x n z hz =>
    ordinaryFourierSolutionValue_out_mem_cone X θ ex.1 (fun _ => 1) P.source.primary
      hexpX hτX (fun x' n' hx => hvAX a x' n' hx) ((hH a).2.1) x n z hz
  have hbt : ∀ a x n z, bt a x n z ≠ 0 → x ∈ Ct := fun a x n z hz =>
    ordinaryFourierSolutionValue_out_mem_cone Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
      hexpT hτT (fun x' n' hx => hvAT a x' n' hx) ((hH a).2.2.1) x n z hz
  have hcz : ∀ a (j : Fin (r - 1)) x n z, cz a j x n z ≠ 0 → x.1 ∈ QW := fun a j x n z hz =>
    (ordinaryFourierSolutionValue_out_mem_cone Z θ ex.2.2
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (P.center j).primary
      (C := QW.prod ⊤) (fun d => ⟨hexpZfst d, trivial⟩)
      (fun l m hl => ⟨hτZ j l m hl, trivial⟩)
      (fun x' n' hx => ⟨hvAZq j a x' n' hx, trivial⟩)
      ((hH a).2.2.2.1 j) x n z hz).1
  have hcoefffin : ∀ (d0 : D) (m0 : M),
      {q : (B × ℕ) × ℕ | ((p d0 m0 q.1).coeff q.2) ≠ 0}.Finite :=
    fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)
  have hbdd : ∀ (d : D) (m : M), {t : D × M × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧ ∃ d', d = t.1 + d'}.Finite := by
    intro d m
    have hm0fin : {m0 : M | m0 ≤ m}.Finite := by
      show (Set.Iic m).Finite
      rw [← Finset.coe_Iic]
      exact (Finset.Iic m).finite_toSet
    have hd0fin : {d0 : D | ∃ d', d = d0 + d'}.Finite := by
      refine Set.Finite.subset (((hcone_fin 0).2.2.2 d).image Prod.fst) ?_
      rintro d0 ⟨d', hd'⟩
      exact ⟨(d0, d'), hd'.symm, rfl⟩
    refine Set.Finite.subset (hd0fin.biUnion fun d0 _ => hm0fin.biUnion fun m0 _ =>
      (hcoefffin d0 m0).image (fun q => (d0, m0, q))) ?_
    rintro ⟨d0, m0, q⟩ ⟨hc, hm0, hd'⟩
    exact Set.mem_biUnion hd' (Set.mem_biUnion hm0 ⟨q, hc, rfl⟩)
  have hbddZ : ∀ (l1 : Λ) (m : M), {t : D × M × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        l1 - coord t.1 ∈ QW}.Finite := by
    intro l1 m
    have hm0fin : {m0 : M | m0 ≤ m}.Finite := by
      show (Set.Iic m).Finite
      rw [← Finset.coe_Iic]
      exact (Finset.Iic m).finite_toSet
    refine Set.Finite.subset (((hcone_fin l1).2.2.1).biUnion fun d0 _ =>
      hm0fin.biUnion fun m0 _ => (hcoefffin d0 m0).image (fun q => (d0, m0, q))) ?_
    rintro ⟨d0, m0, q⟩ ⟨hc, hm0, hcone⟩
    exact Set.mem_biUnion hcone (Set.mem_biUnion hm0 ⟨q, hc, rfl⟩)
  have htermM : ∀ t : D × M × ((B × ℕ) × ℕ),
      MasterFourierImages X I r hr codimension g M
        (fun d m => if h : ∃ d', d = t.1 + d' then
          (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
              bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
              else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
            (localizedZ F ^ t.2.2.1.2 * f (t.2.2.1.1, t.2.2.2) h.choose (m - t.2.1))
          else 0)
        (fun l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          bx (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2))
        (fun l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          bt (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2))
        (fun j l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          cz (t.2.2.1.1, t.2.2.2) j (l.1 - coord t.1, l.2) (m - t.2.1)
            (z - t.2.2.1.2)) :=
    fun t => masterFourierImages_convolution_term X I r hr codimension g θ
      _ _ _ _ t.2.2.1.1 t.2.2.1.2 t.2.2.2 t.1 t.2.1
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ((hH (t.2.2.1.1, t.2.2.2)).1)
  have hcancelD : ∀ {a b c : D}, a + b = a + c → b = c :=
    fun h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  refine ⟨convBX, convBT, convCZ, convX, convT, convZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fourierInputConvolution_images X I r hr codimension g θ p f bx bt cz fp convBX
      convBT convCZ hcancelD hfp rfl rfl (by
        funext j l m z
        by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
        · have h0 : convCZ j l m z = 0 := ite_eq_left hodd
          rw [h0, ite_eq_left hodd]
        · have h0 : convCZ j l m z =
              ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
                (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                    cz (q.1.1, q.2) j (l - (coord s.1, 0)) s.2.1.2 (z - q.1.2)) :=
            ite_eq_right hodd
          rw [h0, ite_eq_right hodd]
          refine finsum_congr fun s => ?_
          congr 1
          refine finsum_congr fun q => ?_
          rw [show (l - (coord s.1, 0)) = (l.1 - coord s.1, l.2) from Prod.ext rfl (sub_zero _)]) hbdd (fun l => (hcone_fin l).1)
      (fun l => (hcone_fin l).2.1) hbddZ hbx hbt hcz htermM
  · exact fourierInputSolutionValue_convolution_or_zero X θ ex.1 (fun _ => 1)
      P.source.primary ⟨0⟩ p coord vx bx (fun a => (hH a).2.1) hexpX hτX hvAX
      (fun l => (hcone_fin l).1)
  · exact fourierInputSolutionValue_convolution_or_zero Xt θ ex.2.1 (fun _ => 1)
      P.blowup.primary ⟨0⟩ p coord vt bt (fun a => (hH a).2.2.1) hexpT hτT hvAT
      (fun l => (hcone_fin l).2.1)
  · intro j
    exact fourierInputSolutionValue_convolution_or_zero (C := QW.prod ⊤) Z θ ex.2.2
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (P.center j).primary ⟨0⟩ p
      (fun d0 => (coord d0, 0)) (fun a => uz a j) (fun a => cz a j)
      (fun a => (hH a).2.2.2.1 j) (fun d => ⟨hexpZfst d, trivial⟩)
      (fun l m hl => ⟨hτZ j l m hl, trivial⟩) (fun a x n hx => ⟨hvAZq j a x n hx, trivial⟩)
      (fun l => (hcone_fin l.1).2.2.1.subset fun d0 hd => hd.1)
  · exact fourierInputConvolution_weights θ coord wt (fun x y => map_sub wt x y)
      (fun {x y} (hx : x ∈ CX) (hy : y ∈ CX) => add_mem hx hy) hcoordCX δ w p vx
      (fun x n => x n) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract X θ p coord vx l m K n hnz)
      (fun b n0 l m K n h => (hH (b, n0)).2.2.2.2.1 l m K n h) hpwt
  · exact fourierInputConvolution_weights θ coord wt (fun x y => map_sub wt x y)
      (fun {x y} (hx : x ∈ Ct) (hy : y ∈ Ct) => add_mem hx hy) hcoordCt δ w p vt
      (fun x n => x n) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract Xt θ p coord vt l m K n hnz)
      (fun b n0 l m K n h => (hH (b, n0)).2.2.2.2.2.1 l m K n h) hpwt
  · intro j
    refine ⟨?_, ?_⟩
    · exact fourierInputConvolution_weights (C := {l : Λ × ℤ | l.1 ∈ QW}) θ (fun d0 => (coord d0, 0))
        (fun l => wt l.1 - 2 * l.2)
        (fun x y => by
          show wt (x.1 - y.1) - 2 * (x.2 - y.2) = (wt x.1 - 2 * x.2) - (wt y.1 - 2 * y.2)
          rw [map_sub wt]; ring)
        (fun {x y} (hx : x.1 ∈ QW) (hy : y.1 ∈ QW) => add_mem hx hy)
        (fun d => hcoord_mem d) δ w p (fun a => uz a j)
        (fun x n => x n) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract Z θ p (fun d0 => (coord d0, 0)) (fun a => uz a j) l m K n hnz)
        (fun b n0 l m K n h => ((hH (b, n0)).2.2.2.2.2.2 j).1 l m K n h)
        (fun d m a k n hc => by simpa using hpwt d m a k n hc)
    · intro l m
      obtain ⟨low, hlow⟩ := fourierInputConvolution_lower θ coord p (fun a => uz a j) (hvAZq j)
        (fun a l m => ((hH a).2.2.2.2.2.2 j).2 l m) hbddZ l m
      refine ⟨low, fun k hk => ?_⟩
      have hk0 := hlow k hk
      by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
      · exact ite_eq_left hodd
      · rw [ite_eq_right hodd] at hk0
        have h0 : convZ j (l, k) m =
            ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
              (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                  ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ^ q.1.2 *
                    uz (q.1.1, q.2) j ((l, k) - (coord s.1, 0)) s.2.1.2)) :=
          ite_eq_right hodd
        rw [h0, ← hk0]
        refine finsum_congr fun s => ?_
        congr 1
        refine finsum_congr fun q => ?_
        rw [show ((l, k) - (coord s.1, 0)) = (l - coord s.1, k) from Prod.ext rfl (sub_zero _)]
  · intro l m
    rfl
  · intro l m
    rfl
  · intro j l m
    by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
    · have h0 : convZ j l m = 0 := ite_eq_left hodd
      rw [h0, ite_eq_left hodd]
    · have h0 : convZ j l m =
          ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
            (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
                ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ^ q.1.2 *
                  uz (q.1.1, q.2) j (l - (coord s.1, 0)) s.2.1.2)) :=
        ite_eq_right hodd
      rw [h0, ite_eq_right hodd]
      refine finsum_congr fun s => ?_
      congr 1
      refine finsum_congr fun q => ?_
      rw [show (l - (coord s.1, 0)) = (l.1 - coord s.1, l.2) from Prod.ext rfl (sub_zero _)]
  · exact fourierInputConvolution_exponents θ coord p vx (fun x n => x n)
      (fun x h => DFinsupp.ext h) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract X θ p coord vx l m K n hnz)
      (fun b n0 x m K n h => ((hH (b, n0)).2.2.2.2.1 x m K n h).1)
  · exact fourierInputConvolution_exponents θ coord p vt (fun x n => x n)
      (fun x h => DFinsupp.ext h) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract Xt θ p coord vt l m K n hnz)
      (fun b n0 x m K n h => ((hH (b, n0)).2.2.2.2.2.1 x m K n h).1)
  · intro j
    exact fourierInputConvolution_exponents (C := {l : Λ × ℤ | l.1 ∈ QW}) θ (fun d0 => (coord d0, 0)) p (fun a => uz a j)
      (fun x n => x n) (fun x h => DFinsupp.ext h) (fun l m K n hnz => ordinaryFourierSolutionValue_convolution_extract Z θ p (fun d0 => (coord d0, 0)) (fun a => uz a j) l m K n hnz)
      (fun b n0 x m K n h => (((hH (b, n0)).2.2.2.2.2.2 j).1 x m K n h).1)

end HodgeAtoms
