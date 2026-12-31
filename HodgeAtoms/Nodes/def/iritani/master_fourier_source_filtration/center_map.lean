module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_word_image
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_map_word
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_normal_factor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_exponent_arith
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.word_maps
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_word_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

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
/-- The Fourier solution values at a center point of the shifted words extend to linear maps from the
spans of the words to the Laurent pieces. -/
@[blueprint "master_fourier_source_filtration_center_map"]
theorem masterFourierSourceFiltration_exists_center_map (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : QW :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let Sgen : Λ := (0, ![0,0,1])
    let qgen : Λ := (0, ![0,1,-1])
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
    let ampPower : ℤ := ((r : ℤ) * s) / (2 * ((r : ℤ)-1))
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
      ∀ a : Fin (r-1),
      (∀ k : ℤ, k ≤ 0 → (P.center a).primary (0, k) 0 = 0) →
      let lauDegree (l : Λ × ℤ) : ℤ := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
      let good (w : ℤ) (R : rat)
          (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
          (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) : Prop :=
        (∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz' : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          cz' a = cz ∧ MasterFourierImages X I r hr codimension g M (slice R) bx bt cz') ∧
        OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) (P.center a).primary uz cz ∧
        (∀ (l : Λ × ℤ) (m : M), (l.1 ∉ QW ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → uz l m = 0) ∧
        (∀ (l : Λ) (m : M), ∃ low : ℤ, ∀ k < low, uz (l,k) m = 0) ∧
        ∀ (l : Λ × ℤ) (m : M) (k n : ℕ), ((uz l m).coeff k) n ≠ 0 →
          wt l.1 - 2 * l.2 + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (p' : pos) (R' : rat), input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R') →
        (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
          (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)), good w R cz uz) →
        ∃ φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J
            (fun l => l.1 ∈ QW) lauDegree θ (w - r)),
          ∀ (w : ℤ) (p : pos) (R : rat)
            (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
            input w p R → good w R cz uz → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ × ℤ =>
                    ((l.1 + sub.1 (i • Sgen + j • qgen),
                      stride * l.2 + ampPower + sub.2 (i • Sgen + j • qgen)) : Λ × ℤ))
                  (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • uz l m)
                  (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val := by
  classical
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower sub
    Xt Z ex pos rat word slice b degree hdeg θ input G P a hP lauDegree good hshift hgood
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Z.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z.over) := trivialTorusAction_continuousSMul _
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hwtS : wt Sgen = 2 := hgen.1
  have hwtq : wt qgen = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hwtd : ∀ i j : ℕ, wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    rw [map_add, map_nsmul, map_nsmul, hwtS, hwtq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨hstride, hstr, hamp⟩ := centerExponent_arith (r : ℤ) (by exact_mod_cast hr)
  -- the class `y` and its multiples
  have hyQW : ((0, ![0, 1, 0]) : Λ) ∈ QW :=
    (BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g).2
  have hwty : wt ((0, ![0, 1, 0]) : Λ) = 2 * (r : ℤ) := by
    have h1 : ((0, ![0, 1, 0]) : Λ) = Sgen + qgen := by
      refine Prod.ext (add_zero _).symm ?_
      funext t
      fin_cases t <;> rfl
    rw [h1, map_add, hwtS, hwtq]
    ring
  let e : Λ × ℤ → Λ × ℤ := fun l => (l.1, stride * l.2 + ampPower)
  have he : Function.Injective e := by
    intro l l' h
    have h1 := congrArg Prod.fst h
    have h2 : stride * l.2 + ampPower = stride * l'.2 + ampPower := congrArg Prod.snd h
    exact Prod.ext h1 (mul_left_cancel₀ hstride.ne' (add_right_cancel h2))
  let character : effectiveNumericalCurveClasses Z.structureMap → ℂ :=
    fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))
  have hchar : character 0 = 1 := by
    change Complex.exp (hScalar r a.val * ((ex.2.2 0).2 : ℂ)) = 1
    rw [show ex.2.2 0 = 0 from (masterFourierCenterExponent_ne_zero X I r hr codimension g).2]
    simp
  let K : ℂ := (qAmplitude r : ℂ) * qPhase r a.val
  -- the image of a word on the chosen branch of the centre
  let Img : (L → M → LocalizedBorelLoopCohomology F ℂ) →
      ((Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) → Prop := fun v c =>
    ∃ series : L → M → LaurentSeries (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      (∀ l m, CenterInverseLambdaExpansion (ComplexPoint Z.over)
        ((masterBorelRestrictionHom X.over I g (v l m)).2.1) (series l m)) ∧
      ∀ (l' : Λ × ℤ) (m : M) (z : ℤ),
        (Function.support (fun l : L => if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
          else 0)).Finite ∧
        c l' m z = ∑ᶠ l : L, if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
          else 0
  -- the relation between a word and its value in the target
  let Rel : ℤ → (L → M → LocalizedBorelLoopCohomology F ℂ) →
      ((Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) → Prop :=
    fun w v t => ∃ (c : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (u : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      Img v c ∧
      OrdinaryFourierSolutionValue Z θ ex.2.2 character (P.center a).primary u c ∧
      (∀ l m, (l.1 ∉ QW ∨ ∃ jj, Odd (θ jj) ∧ 1 < m jj) → u l m = 0) ∧
      (∀ (l : Λ) (m : M), ∃ low : ℤ, ∀ k < low, u (l, k) m = 0) ∧
      (∀ l m k n, ((u l m).coeff k) n ≠ 0 →
        wt l.1 - 2 * l.2 + m.sum (fun jj e => (e : ℤ) * θ jj) + 2 * (k : ℤ) + n = w) ∧
      FourierCoefficientReindex e (K • u) t
  have hadd : ∀ (w : ℤ) (v v' : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      Rel w v t → Rel w v' t' → Rel w (v + v') (t + t') := by
    rintro w v v' t t' ⟨c, u, himg, hval, hvan, hlow, hhom, hrei⟩
      ⟨c', u', himg', hval', hvan', hlow', hhom', hrei'⟩
    refine ⟨c + c', u + u', masterFourierCenterWordImage_add X I r hr codimension g a himg himg',
      ordinaryFourierSolutionValue_add Z θ ex.2.2 character (P.center a).primary hval hval',
      ?_, ?_, ?_, ?_⟩
    · intro l m hl
      show u l m + u' l m = 0
      rw [hvan l m hl, hvan' l m hl, add_zero]
    · intro l m
      obtain ⟨k₁, h₁⟩ := hlow l m
      obtain ⟨k₂, h₂⟩ := hlow' l m
      refine ⟨min k₁ k₂, fun k hk => ?_⟩
      show u (l, k) m + u' (l, k) m = 0
      rw [h₁ k (lt_of_lt_of_le hk (min_le_left _ _)),
        h₂ k (lt_of_lt_of_le hk (min_le_right _ _)), add_zero]
    · intro l m k n hne
      have hne' : ((u l m).coeff k) n + ((u' l m).coeff k) n ≠ 0 := by
        have he : ((u + u') l m).coeff k = (u l m).coeff k + (u' l m).coeff k :=
          Polynomial.coeff_add _ _ _
        rw [he] at hne
        exact hne
      by_cases h0 : ((u l m).coeff k) n = 0
      · exact hhom' l m k n fun h1 => hne' (by rw [h0, h1, add_zero])
      · exact hhom l m k n h0
    · rw [smul_add]
      exact fourierCoefficientReindex_add hrei hrei'
  have hsmul : ∀ (w : ℤ) (c : ℂ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      Rel w v t → Rel w (c • v) (c • t) := by
    rintro w z v t ⟨c, u, himg, hval, hvan, hlow, hhom, hrei⟩
    refine ⟨z • c, z • u, masterFourierCenterWordImage_smul X I r hr codimension g a z himg,
      ordinaryFourierSolutionValue_smul Z θ ex.2.2 character (P.center a).primary z hval,
      ?_, ?_, ?_, ?_⟩
    · intro l m hl
      show z • u l m = 0
      rw [hvan l m hl, smul_zero]
    · intro l m
      obtain ⟨k₁, h₁⟩ := hlow l m
      refine ⟨k₁, fun k hk => ?_⟩
      show z • u (l, k) m = 0
      rw [h₁ k hk, smul_zero]
    · intro l m k n hne
      refine hhom l m k n fun h0 => hne ?_
      have he : ((z • u) l m).coeff k = z • (u l m).coeff k := Polynomial.coeff_smul _ _ _
      rw [he]
      show z • ((u l m).coeff k) n = 0
      rw [h0, smul_zero]
    · rw [smul_comm]
      exact fourierCoefficientReindex_smul z hrei
  have huniq : ∀ (w : ℤ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      Rel w v t → Rel w v t' → t = t' := by
    rintro w v t t' ⟨c, u, himg, hval, hvan, hlow, hhom, hrei⟩
      ⟨c', u', himg', hval', hvan', hlow', hhom', hrei'⟩
    obtain rfl : c = c' := masterFourierCenterWordImage_unique X I r hr codimension g a himg himg'
    have hdiff := ordinaryFourierSolutionValue_add Z θ ex.2.2 character (P.center a).primary hval
      (ordinaryFourierSolutionValue_smul Z θ ex.2.2 character (P.center a).primary (-1 : ℂ) hval')
    have hb0 : c + (-1 : ℂ) • c = fun _ _ _ => 0 := by
      funext l m n
      show c l m n + (-1 : ℂ) • c l m n = 0
      rw [neg_one_smul, add_neg_cancel]
    rw [hb0] at hdiff
    have hu0 := masterFourierCenterValue_eq_zero X I r hr codimension g ω N θ P a hP
      character hchar _
      (fun l m hl => by
        show u l m + (-1 : ℂ) • u' l m = 0
        rw [hvan l m hl, hvan' l m hl, smul_zero, add_zero])
      (fun l m => by
        obtain ⟨k₁, h₁⟩ := hlow l m
        obtain ⟨k₂, h₂⟩ := hlow' l m
        refine ⟨min k₁ k₂, fun k hk => ?_⟩
        show u (l, k) m + (-1 : ℂ) • u' (l, k) m = 0
        rw [h₁ k (lt_of_lt_of_le hk (min_le_left _ _)),
          h₂ k (lt_of_lt_of_le hk (min_le_right _ _)), smul_zero, add_zero]) hdiff
    have huu : u = u' := by
      funext l m
      have h1 : u l m + (-1 : ℂ) • u' l m = 0 := congrFun (congrFun hu0 l) m
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      exact sub_eq_zero.mp h1
    subst huu
    funext p m
    rw [fourierCoefficientReindex_out_eq hrei, fourierCoefficientReindex_out_eq hrei']
  have htarget : ∀ (w : ℤ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      Rel w v t → t ∈ fourierTargetPositivePiece (ComplexPoint Z.over) Λ J
        (fun l => l.1 ∈ QW) lauDegree θ (w - r) := by
    rintro w v t ⟨c, u, -, -, hvan, hlow, hhom, hrei⟩
    rw [mem_fourierTargetPositivePiece_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro p m hp
      refine fourierCoefficientReindex_eq_zero hrei p m fun d hd => ?_
      subst hd
      show K • u d m = 0
      rw [hvan d m hp, smul_zero]
    · intro l m
      obtain ⟨low, hlo⟩ := hlow l m
      refine ⟨stride * low + ampPower, fun k hk =>
        fourierCoefficientReindex_eq_zero hrei (l, k) m fun d hd => ?_⟩
      have h1 : d.1 = l := congrArg Prod.fst hd
      have h2 : stride * d.2 + ampPower = k := congrArg Prod.snd hd
      have h3 : d.2 < low := by
        by_contra h
        have h4 := mul_le_mul_of_nonneg_left (not_lt.mp h) hstride.le
        exact absurd hk (not_lt.mpr ((Int.add_le_add_right h4 ampPower).trans h2.le))
      show K • u (d.1, d.2) m = 0
      rw [h1, hlo d.2 h3, smul_zero]
    · intro p m k n hne
      obtain ⟨d, hd, hcoeff⟩ := fourierCoefficientReindex_exists_coeff_ne_zero hrei p m k n hne
      subst hd
      have h1 : ((u d m).coeff k) n ≠ 0 := fun h0 => hcoeff (by
        have he : ((K • u) d m).coeff k = K • (u d m).coeff k := Polynomial.coeff_smul _ _ _
        rw [he]
        show K • ((u d m).coeff k) n = 0
        rw [h0, smul_zero])
      have h2 := hhom d m k n h1
      have h3 := hamp d.2
      change wt d.1 + (stride * d.2 + ampPower) * (if Even (r : ℤ) then -2 else -1) + _ + _ + _ = _
      rw [h3]
      linarith
  have hword : ∀ (w : ℤ) (Rr : rat)
      (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      (∃ p, input w p Rr) → good w Rr cz uz → ∀ i j : ℕ,
      ∃ t, Rel (w + wt (i • Sgen + j • qgen)) (word (j • y) ((i : ℤ) - (j : ℤ)) Rr) t ∧
        FourierCoefficientReindex
          (fun l : Λ × ℤ => ((l.1 + sub.1 (i • Sgen + j • qgen),
            stride * l.2 + ampPower + sub.2 (i • Sgen + j • qgen)) : Λ × ℤ))
          (fun l m => K • uz l m) t := by
    rintro w Rr cz uz - ⟨⟨bx, bt, cz', hcz', himgs⟩, hval, hvan, hlow, hhom⟩ i j
    subst hcz'
    rw [masterFourierImages_def] at himgs
    obtain ⟨-, -, -, -, series, hser, hcz⟩ := himgs
    have hw := masterShiftedFourierWord_centerImage X I r hr codimension g ω (j • y)
      ((i : ℤ) - (j : ℤ)) Rr (masterCenterNormalFactor_eq X I r hr codimension g) a (cz' a)
      ⟨series, hser, hcz a⟩
    -- the shift of the exponent
    let δ : Λ × ℤ := ((0, ![0, (i : ℤ), 0]), ((i : ℤ) - (j : ℤ)) * ((r : ℤ) - 1))
    have hδ : (j • y).val + ((0, ![0, (i : ℤ) - (j : ℤ), 0]) : Λ) = δ.1 := by
      show (j • ((0, ![0, 1, 0]) : Λ) + ((0, ![0, (i : ℤ) - (j : ℤ), 0]) : Λ) : Λ) =
        (0, ![0, (i : ℤ), 0])
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      · funext t
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
        fin_cases t <;> simp
    have hδ1 : δ.1 = i • ((0, ![0, 1, 0]) : Λ) := by
      refine Prod.ext (smul_zero i).symm ?_
      funext t
      fin_cases t <;> simp [δ]
    have hd2 : (i • Sgen + j • qgen : Λ).2 = ![0, (j : ℤ), (i : ℤ) - (j : ℤ)] := by
      funext t
      show (i • (![0, 0, 1] : Fin 3 → ℤ) + j • (![0, 1, -1] : Fin 3 → ℤ)) t = _
      simp only [Pi.add_apply, Pi.smul_apply]
      fin_cases t <;> simp <;> ring
    have hd1 : (i • Sgen + j • qgen : Λ).1 = 0 := by
      show i • (0 : N₁[X.over]) + j • (0 : N₁[X.over]) = 0
      rw [smul_zero, smul_zero, add_zero]
    have hsub1 : sub.1 (i • Sgen + j • qgen) = δ.1 := by
      rw [blowupSubstitution_fst_apply, hd1, hd2]
      refine Prod.ext rfl ?_
      funext t
      fin_cases t <;> simp [δ]
    have hsub2 : sub.2 (i • Sgen + j • qgen) = stride * δ.2 := by
      rw [blowupSubstitution_snd_apply, hd2]
      change (s : ℤ) * ((i : ℤ) - (j : ℤ)) = stride * (((i : ℤ) - (j : ℤ)) * ((r : ℤ) - 1))
      rw [← hstr]
      ring
    have hwtδ : wt δ.1 - 2 * δ.2 = wt (i • Sgen + j • qgen) := by
      rw [hδ1, map_nsmul, hwty, hwtd, nsmul_eq_mul]
      change (i : ℤ) * (2 * (r : ℤ)) - 2 * (((i : ℤ) - (j : ℤ)) * ((r : ℤ) - 1)) = _
      ring
    have hδQW : δ.1 ∈ QW := by
      rw [hδ1]
      exact QW.nsmul_mem hyQW i
    have hw' : Img (word (j • y) ((i : ℤ) - (j : ℤ)) Rr) (fun l => cz' a (l - δ)) := by
      obtain ⟨ser, h1, h2⟩ := hw
      refine ⟨ser, h1, fun l m z => ⟨(h2 l m z).1, ?_⟩⟩
      refine Eq.trans ?_ (h2 l m z).2
      rw [hδ]
      rfl
    obtain ⟨t, ht⟩ := fourierCoefficientReindex_exists_of_injective he
      (fun l m => K • uz (l - δ) m)
    refine ⟨t, ⟨_, _, hw', ordinaryFourierSolutionValue_shift Z θ ex.2.2 character
      (P.center a).primary δ hval, ?_, ?_, ?_, ht⟩, ?_⟩
    · intro l m hl
      refine hvan _ m (hl.imp (fun hn hd => hn ?_) id)
      have := QW.add_mem hd hδQW
      rwa [Prod.fst_sub, sub_add_cancel] at this
    · intro l m
      obtain ⟨low, hlo⟩ := hlow (l - δ.1) m
      exact ⟨low + δ.2, fun k hk => hlo (k - δ.2) (by omega)⟩
    · intro l m k n hne
      have h1 := hhom _ m k n hne
      rw [Prod.fst_sub, Prod.snd_sub, map_sub] at h1
      linarith
    · have h1 := fourierCoefficientReindex_shift (v := fun l m => K • uz l m) δ ht
      have h2 : (fun l : Λ × ℤ => e (l + δ)) =
          fun l : Λ × ℤ => ((l.1 + sub.1 (i • Sgen + j • qgen),
            stride * l.2 + ampPower + sub.2 (i • Sgen + j • qgen)) : Λ × ℤ) := by
        funext l
        rw [hsub1, hsub2]
        refine Prod.ext rfl ?_
        change stride * (l.2 + δ.2) + ampPower = stride * l.2 + ampPower + stride * δ.2
        ring
      rw [h2] at h1
      exact h1
  obtain ⟨φ, hφ⟩ := exists_gradedWordMaps_of_relation (fun w => G.1 w)
    (fun w => fourierTargetPositivePiece (ComplexPoint Z.over) Λ J
      (fun l => l.1 ∈ QW) lauDegree θ (w - r))
    (fun w Rr => ∃ p, input w p Rr) (fun w Rr cz uz => good w Rr cz uz)
    (fun j k Rr => word (j • y) k Rr) 2 (2 * ((r : ℤ) - 1))
    (fun i j => wt (i • Sgen + j • qgen)) hwtd
    (fun w v => mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N b degree w v)
    (fun w Rr ⟨p, hp⟩ => by
      obtain ⟨p', R', hin, he⟩ := hshift w p Rr hp
      exact ⟨R', ⟨p', hin⟩, fun j k =>
        masterShiftedFourierWord_shift_succ X I r hr codimension g ω (j • y) k Rr R' he⟩)
    Rel hadd hsmul huniq htarget
    (fun i j uz t => FourierCoefficientReindex
      (fun l : Λ × ℤ => ((l.1 + sub.1 (i • Sgen + j • qgen),
        stride * l.2 + ampPower + sub.2 (i • Sgen + j • qgen)) : Λ × ℤ))
      (fun l m => K • uz l m) t)
    (fun w Rr ⟨p, hp⟩ => hgood w p Rr hp) hword
  exact ⟨φ, fun w p Rr cz uz hin hg i j => hφ w Rr cz uz ⟨p, hin⟩ hg i j⟩

end HodgeAtoms
