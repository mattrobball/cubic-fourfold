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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_word_shift
import HodgeAtoms.Nodes.«def».iritani.linear_map_of_relation
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.images
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api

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
/-- The relation package for the base map: the Fourier-image/solution-value relation
is additive, homogeneous, deterministic, and total on homogeneous words. -/
theorem masterFourierSourceFiltrationBaseRel_package (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      P.source.primary 0 0 = 0 →
      let lauDegree (l : Λ × ℤ) : ℤ := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
      let good (w : ℤ) (R : rat)
          (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) : Prop :=
        (∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz) ∧
        OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx bx ∧
        (∀ (l : Λ) (m : M), (l ∉ CX ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) ∧
        ∀ (l : Λ) (m : M) (k n : ℕ), ((vx l m).coeff k) n ≠ 0 →
          wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      ∀ (ρ : (Λ × M) →+ ℝ)
        (hρexp : ∀ d : effectiveNumericalCurveClasses X.structureMap, d ≠ 0 →
          0 < ρ ((d.val, (0 : Fin 3 → ℤ)), 0))
        (hρτ : ∀ (l : Λ) (m : M), P.source.primary l m ≠ 0 → 0 < ρ (l, m))
        (hρfin : ∀ B : ℝ, {p : Λ × M | p.1 ∈ CX ∧ ρ p ≤ B}.Finite)
        (hshift : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
          ∃ p' R', input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R')
        (hgoodExists : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
          ∃ bx vx, good w R bx vx),
      let Rel : ∀ w : ℤ, (L → M → LocalizedBorelLoopCohomology F ℂ) →
          ((Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) → Prop :=
        fun w v t => ∃ bx u,
          FixedDivisorFourierImage (ComplexPoint X.over) (fun l : L => l.val) (0, ![-1, 0, 1]) true 0
            (masterNormalFactorX X.over)
            (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).1) bx ∧
          OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary u bx ∧
          (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → u l m = 0) ∧
          (∀ l m k n, ((u l m).coeff k) n ≠ 0 →
            wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w) ∧
          (∀ l m, u l m ≠ 0 → sub.1 l ∈ QW) ∧
          (∀ B : ℝ, {p : Λ × M | u p.1 p.2 ≠ 0 ∧ ρ p ≤ B}.Finite) ∧
          FourierCoefficientReindex (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) u t
      (∀ (w : ℤ) {v v' : L → M → LocalizedBorelLoopCohomology F ℂ}
        {t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
        Rel w v t → Rel w v' t' → Rel w (v + v') (t + t')) ∧
      (∀ (w : ℤ) (c : ℂ) {v : L → M → LocalizedBorelLoopCohomology F ℂ}
        {t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
        Rel w v t → Rel w (c • v) (c • t)) ∧
      (∀ (w : ℤ) {v : L → M → LocalizedBorelLoopCohomology F ℂ}
        {t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
        Rel w v t → Rel w v t' → t = t') ∧
      (∀ (w : ℤ) (j : ℕ) (p : pos) (R : rat),
        input (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R →
        ∃ t, Rel w (word (j • y) (-(j : ℤ)) R) t)  := by
  classical
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower sub Xt Z ex pos rat
    word slice b degree hbdeg θ input G P hP0 lauDegree good ρ hρexp hρτ hρfin hshift
    hgoodExists Rel
  have hexp1 : ∀ d : effectiveNumericalCurveClasses X.structureMap,
      ex.1 d = (d.val, (0 : Fin 3 → ℤ)) :=
    fun d => masterFourierNovikovExponents_fst_apply X I r hr codimension g d
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hwtS : wt Sgen = 2 := hgen.1
  have hwtq : wt qgen = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hs_cast : (s : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) :=
    ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  have hs0 : ((s : ℕ) : ℤ) ≠ 0 := by
    rw [hs_cast]
    have h2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    split_ifs <;> omega
  have hinj : Function.Injective (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) :=
    blowupSubstitution_pair_injective s hs0
  have hexists_reindex : ∀ u : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
      ∃ t, FourierCoefficientReindex (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) u t :=
    fun u => fourierCoefficientReindex_exists_of_injective hinj u
  have hsub1f : ∀ l, sub.1 l = (l.1, ![l.2 0, l.2 1 + l.2 2, 0]) :=
    fun l => blowupSubstitution_fst_apply s l
  have hsubq : sub.1 qgen = 0 := by
    rw [hsub1f]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hsub1_CX : ∀ l ∈ CX, sub.1 l ∈ QW := fun l hl =>
    blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g s l hl
  have hδcomp1 : ∀ j : ℕ, (j • y).val + (-(j : ℤ)) • (0, ![0, 0, 1]) = j • qgen := by
    intro j
    show (j • (0, ![0, 1, 0]) + (-(j : ℤ)) • (0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) =
      j • (0, ![0, 1, -1])
    refine Prod.ext ?_ ?_
    · show ((j • (0, ![0, 1, 0]) + (-(j : ℤ)) • (0, ![0, 0, 1])) :
          N₁[X.over] × (Fin 3 → ℤ)).1 =
        (j • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))).1
      simp
    · funext i
      show ((j • (0, ![0, 1, 0]) + (-(j : ℤ)) • (0, ![0, 0, 1])) :
          N₁[X.over] × (Fin 3 → ℤ)).2 i =
        (j • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))).2 i
      fin_cases i <;> simp
  -- finite sublevels of translated families
  have hfin_translate : ∀ (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (δ : Λ), (∀ l m, (l ∉ CX ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) →
      ∀ B : ℝ, {p : Λ × M | (fun l => vx (l - δ)) p.1 p.2 ≠ 0 ∧ ρ p ≤ B}.Finite := by
    intro vx δ hvan B
    have hfin1 : {q : Λ × M | vx q.1 q.2 ≠ 0 ∧ ρ q ≤ B - ρ (δ, 0)}.Finite := by
      refine (hρfin (B - ρ (δ, 0))).subset ?_
      rintro q ⟨hqne, hqle⟩
      have hqCX : q.1 ∈ CX := by
        by_contra hc
        exact hqne (hvan q.1 q.2 (Or.inl hc))
      exact ⟨hqCX, hqle⟩
    have hinjΦ : Function.Injective (fun p : Λ × M => (p.1 - δ, p.2)) := by
      intro a b h
      have h1 : (a.1 - δ, a.2) = (b.1 - δ, b.2) := h
      obtain ⟨hf, hs⟩ := Prod.mk.injEq .. |>.mp h1
      exact Prod.ext ((Equiv.subRight δ).injective hf) hs
    have heq : {p : Λ × M | (fun l => vx (l - δ)) p.1 p.2 ≠ 0 ∧ ρ p ≤ B} ⊆
        (fun p : Λ × M => (p.1 - δ, p.2)) ⁻¹'
          {q : Λ × M | vx q.1 q.2 ≠ 0 ∧ ρ q ≤ B - ρ (δ, 0)} := by
      rintro p ⟨hpne, hpB⟩
      refine ⟨?_, ?_⟩
      · exact hpne
      · have hρeq : ρ p = ρ (p.1 - δ, p.2) + ρ (δ, 0) := by
          have hpeq : p = (p.1 - δ, p.2) + (δ, 0) :=
            Prod.ext_iff.mpr ⟨(sub_add_cancel p.1 δ).symm, by simp⟩
          exact (congrArg ρ hpeq).trans (map_add ρ _ _)
        linarith
    exact (hfin1.preimage hinjΦ.injOn).subset heq
  obtain ⟨Nb, bX, degX, hdegX⟩ := exists_homogeneous_basis_ordinaryCohomologyRing X
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  have hRel_add : ∀ (w : ℤ) {v v' : L → M → LocalizedBorelLoopCohomology F ℂ}
      {t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
      Rel w v t → Rel w v' t' → Rel w (v + v') (t + t') := by
    rintro w v v' t t' ⟨bx, u, hbx, hu, hodd, hwt, hsub, hfinu, ht⟩
      ⟨bx', u', hbx', hu', hodd', hwt', hsub', hfinu', ht'⟩
    refine ⟨bx + bx', u + u', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfeq : (fun l m => (masterBorelRestrictionHom X.over I g ((v + v') l m)).1) =
          (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).1) +
          (fun l m => (masterBorelRestrictionHom X.over I g (v' l m)).1) := by
        funext l m
        simp only [Pi.add_apply]
        rw [← Prod.fst_add, ← map_add]
      rw [hfeq]
      exact fixedDivisorFourierImage_add (ComplexPoint X.over) (fun l : L => l.val)
        (0, ![-1, 0, 1]) true hbx hbx'
    · exact ordinaryFourierSolutionValue_add X θ ex.1 (fun _ => 1) P.source.primary hu hu'
    · intro l m hodd''
      simp [Pi.add_apply, hodd l m hodd'', hodd' l m hodd'']
    · intro l m k n hne
      by_cases h1 : ((u l m).coeff k) n = 0
      · apply hwt' l m k n
        intro h2
        apply hne
        simp only [Pi.add_apply, Polynomial.coeff_add, DirectSum.add_apply, h1, h2, add_zero]
      · exact hwt l m k n h1
    · intro l m hne
      by_cases h1 : u l m = 0
      · apply hsub' l m
        intro h2
        apply hne
        simp [Pi.add_apply, h1, h2]
      · exact hsub l m h1
    · intro B
      refine ((hfinu B).union (hfinu' B)).subset ?_
      rintro p ⟨hne, hle⟩
      by_cases h1 : u p.1 p.2 = 0
      · refine Or.inr ⟨?_, hle⟩
        intro h2
        exact hne (by simp [Pi.add_apply, h1, h2])
      · exact Or.inl ⟨h1, hle⟩
    · exact fourierCoefficientReindex_add ht ht'
  have hRel_smul : ∀ (w : ℤ) (c : ℂ) {v : L → M → LocalizedBorelLoopCohomology F ℂ}
      {t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
      Rel w v t → Rel w (c • v) (c • t) := by
    rintro w c v t ⟨bx, u, hbx, hu, hodd, hwt, hsub, hfinu, ht⟩
    refine ⟨c • bx, c • u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfeq : (fun l m => (masterBorelRestrictionHom X.over I g ((c • v) l m)).1) =
          c • (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).1) := by
        funext l m
        show (masterBorelRestrictionHom X.over I g (c • (v l m))).1 =
          c • ((masterBorelRestrictionHom X.over I g (v l m)).1)
        rw [show masterBorelRestrictionHom X.over I g (c • (v l m)) =
          c • masterBorelRestrictionHom X.over I g (v l m) from
          AlgHom.map_smul_of_tower _ _ _]
        rfl
      rw [hfeq]
      exact fixedDivisorFourierImage_smul (ComplexPoint X.over) (fun l : L => l.val)
        (0, ![-1, 0, 1]) true c hbx
    · exact ordinaryFourierSolutionValue_smul X θ ex.1 (fun _ => 1) P.source.primary c hu
    · intro l m hodd''
      simp [Pi.smul_apply, hodd l m hodd'']
    · intro l m k n hne
      apply hwt l m k n
      intro h0
      apply hne
      simp only [Pi.smul_apply, Polynomial.coeff_smul, DirectSum.smul_apply, h0, smul_zero]
    · intro l m hne
      apply hsub l m
      intro h0
      apply hne
      simp [Pi.smul_apply, h0]
    · intro B
      refine (hfinu B).subset ?_
      rintro p ⟨hne, hle⟩
      refine ⟨?_, hle⟩
      intro h0
      exact hne (by simp [Pi.smul_apply, h0])
    · exact fourierCoefficientReindex_smul c ht
  have hRel_uniq : ∀ (w : ℤ) {v : L → M → LocalizedBorelLoopCohomology F ℂ}
      {t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)},
      Rel w v t → Rel w v t' → t = t' := by
    rintro w v t t' ⟨bx, u, hbx, hu, hodd, -, -, hfinu, ht⟩
      ⟨bx', u', hbx', hu', hodd', -, -, hfinu', ht'⟩
    have hbxeq : bx = bx' := by
      funext l m n
      exact fixedDivisorFourierImage_unique (ComplexPoint X.over) (fun l : L => l.val)
        (0, ![-1, 0, 1]) true hbx hbx' (fun d => rfl) l n
    have huD : OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
        (u + (-1 : ℂ) • u') (fun _ _ _ => 0) := by
      have h1 := ordinaryFourierSolutionValue_add X θ ex.1 (fun _ => 1) P.source.primary hu
        (ordinaryFourierSolutionValue_smul X θ ex.1 (fun _ => 1) P.source.primary (-1) hu')
      have hbx0 : bx + (-1 : ℂ) • bx' =
          (fun _ _ _ => (0 : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) := by
        funext l m n
        simp [Pi.add_apply, Pi.smul_apply, hbxeq]
      rwa [hbx0] at h1
    have hoddD : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → (u + (-1 : ℂ) • u') l m = 0 :=
      fun l m h => by simp [Pi.add_apply, Pi.smul_apply, hodd l m h, hodd' l m h]
    have hfinD : ∀ B : ℝ, {p : Λ × M | (u + (-1 : ℂ) • u') p.1 p.2 ≠ 0 ∧ ρ p ≤ B}.Finite := by
      intro B
      refine ((hfinu B).union (hfinu' B)).subset ?_
      rintro p ⟨hne, hle⟩
      by_cases h1 : u p.1 p.2 = 0
      · refine Or.inr ⟨?_, hle⟩
        intro h2
        exact hne (by simp [Pi.add_apply, Pi.smul_apply, h1, h2])
      · exact Or.inl ⟨h1, hle⟩
    have hminD : ∀ l m, (u + (-1 : ℂ) • u') l m ≠ 0 →
        ∃ l₀ m₀, (u + (-1 : ℂ) • u') l₀ m₀ ≠ 0 ∧
          ∀ l' m', (u + (-1 : ℂ) • u') l' m' ≠ 0 → ρ (l₀, m₀) ≤ ρ (l', m') := by
      intro l m hlm
      obtain ⟨⟨l₀, m₀⟩, hp0, hmin⟩ := Finset.exists_min_image (hfinD (ρ (l, m))).toFinset
        (fun p => ρ p) ⟨(l, m), by rw [Set.Finite.mem_toFinset]; exact ⟨hlm, le_refl _⟩⟩
      refine ⟨l₀, m₀, ?_, ?_⟩
      · have h := hp0
        rw [Set.Finite.mem_toFinset] at h
        exact h.1
      · intro l' m' hvne
        by_cases hle : ρ (l', m') ≤ ρ (l, m)
        · exact hmin (l', m') (by rw [Set.Finite.mem_toFinset]; exact ⟨hvne, hle⟩)
        · have hp0le : ρ (l₀, m₀) ≤ ρ (l, m) := by
            have h := hp0
            rw [Set.Finite.mem_toFinset] at h
            exact h.2
          linarith
    have huu' : u + (-1 : ℂ) • u' = fun _ _ => 0 :=
      ordinaryFourierSolutionValue_eq_zero_of_order X ρ θ ex.1 (hexp1 0)
        (fun d hd => by rw [hexp1 d]; exact hρexp d hd) (fun _ => 1) rfl Nb bX degX hdegX
        P.source.primary hρτ _ hoddD hminD huD
    have huu : u = u' := by
      funext l m
      have h := congrFun (congrFun huu' l) m
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, neg_smul, one_smul] at h
      have h' : u l m - u' l m = 0 := by
        rw [sub_eq_add_neg]
        exact h
      exact sub_eq_zero.mp h'
    funext p m
    rw [fourierCoefficientReindex_out_eq ht, fourierCoefficientReindex_out_eq ht', huu]
  have hRel_gen : ∀ (w : ℤ) (j : ℕ) (p : pos) (R : rat),
      input (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R →
      ∃ t, Rel w (word (j • y) (-(j : ℤ)) R) t := by
    intro w j p R hinput
    set d₁ : Λ := j • qgen with hd₁
    obtain ⟨bx, vx, himgE, hvx, hoddvx, hwtvx⟩ :=
      hgoodExists (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R hinput
    obtain ⟨bt, cz, himg⟩ := himgE
    rw [masterFourierImages_def] at himg
    obtain ⟨-, -, hslice, -, -⟩ := himg
    have hwordimg := (masterShiftedFourierWord_images X I r hr codimension g ω (j • y)
      (-(j : ℤ)) R bx bt).1 hslice
    have hbxw : FixedDivisorFourierImage (ComplexPoint X.over) (fun l : L => l.val)
        (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
        (fun l m => (masterBorelRestrictionHom X.over I g ((word (j • y) (-(j : ℤ)) R) l m)).1)
        (fun l m => bx (l - d₁) m) :=
by
      rw [hd₁, ← hδcomp1 j]
      exact hwordimg
    have hu : OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
        (fun l : Λ => vx (l - d₁)) (fun l : Λ => bx (l - d₁)) :=
      ordinaryFourierSolutionValue_shift X θ ex.1 (fun _ => 1) P.source.primary (j • qgen) hvx
    obtain ⟨t, ht⟩ := hexists_reindex (fun l => vx (l - d₁))
    refine ⟨t, ⟨fun l : Λ => bx (l - d₁), fun l : Λ => vx (l - d₁), hbxw, hu, ?_, ?_, ?_, ?_, ht⟩⟩
    · show ∀ (l : Λ) (m : M), (∃ j, Odd (θ j) ∧ 1 < m j) → (fun l : Λ => vx (l - d₁)) l m = 0
      intro l m hodd'
      exact hoddvx (l - d₁) m (Or.inr hodd')
    · show ∀ (l : Λ) (m : M) (k n : ℕ), (((fun l : Λ => vx (l - d₁)) l m).coeff k) n ≠ 0 →
        wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      intro l m k n hne
      have h1 := hwtvx (l - d₁) m k n hne
      have hδwt : wt (j • qgen) = 2 * ((r : ℤ) - 1) * (j : ℤ) := by
        rw [map_nsmul, hwtq, nsmul_eq_mul]
        ring
      rw [map_sub, hd₁, hδwt] at h1
      linarith
    · show ∀ (l : Λ) (m : M), (fun l : Λ => vx (l - d₁)) l m ≠ 0 → sub.1 l ∈ QW
      intro l m hne
      have hCX' : l - d₁ ∈ CX := by
        by_contra hc
        exact hne (hoddvx (l - d₁) m (Or.inl hc))
      have h1 := hsub1_CX (l - d₁) hCX'
      have h2 : sub.1 l = sub.1 (l - d₁) := by
        rw [map_sub, hd₁, map_nsmul, hsubq, nsmul_zero, sub_zero]
      rw [h2]
      exact h1
    · exact hfin_translate vx d₁ hoddvx
  exact ⟨hRel_add, hRel_smul, hRel_uniq, hRel_gen⟩

/-- The Fourier solution values on the base of the shifted words extend to linear maps from the
spans of the words to the Laurent pieces. -/
@[blueprint "master_fourier_source_filtration_base_map"]
theorem masterFourierSourceFiltration_exists_base_map (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      P.source.primary 0 0 = 0 →
      let lauDegree (l : Λ × ℤ) : ℤ := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
      let good (w : ℤ) (R : rat)
          (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) : Prop :=
        (∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz) ∧
        OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx bx ∧
        (∀ (l : Λ) (m : M), (l ∉ CX ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) ∧
        ∀ (l : Λ) (m : M) (k n : ℕ), ((vx l m).coeff k) n ≠ 0 →
          wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (p' : pos) (R' : rat), input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R') →
        (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)), good w R bx vx) →
        ∃ φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint X.over) Λ J
            (fun l => l.1 ∈ QW) lauDegree θ w),
          ∀ (w : ℤ) (p : pos) (R : rat)
            (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
            input w p R → good w R bx vx → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ =>
                    ((sub.1 (l + (i • Sgen + j • qgen)), sub.2 (l + (i • Sgen + j • qgen))) : Λ × ℤ)) vx
                  (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val := by
  classical
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower sub Xt Z ex pos rat
    word slice b degree hbdeg θ input G P hP0 lauDegree good hshift hgoodExists
  obtain ⟨Nb, bX, degX, hdegX⟩ := exists_homogeneous_basis_ordinaryCohomologyRing X
  obtain ⟨ρ, hρexp, hρτ, hρmin, hρfin⟩ :=
    exists_masterFourierBaseOrder X I r hr codimension g ω N θ P hP0
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hwtS : wt Sgen = 2 := hgen.1
  have hwtq : wt qgen = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hwtd : ∀ i j : ℕ, wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    rw [map_add, map_nsmul, map_nsmul, hwtS, hwtq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hs_cast : (s : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) :=
    ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  have hs0 : ((s : ℕ) : ℤ) ≠ 0 := by
    rw [hs_cast]
    have h2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    split_ifs <;> omega
  have hinj : Function.Injective (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) :=
    blowupSubstitution_pair_injective s hs0
  have hexists_reindex : ∀ u : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
      ∃ t, FourierCoefficientReindex (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) u t :=
    fun u => fourierCoefficientReindex_exists_of_injective hinj u
  have hsub1f : ∀ l, sub.1 l = (l.1, ![l.2 0, l.2 1 + l.2 2, 0]) :=
    fun l => blowupSubstitution_fst_apply s l
  have hsubS : sub.1 Sgen = (0, ![0, 1, 0]) := by
    rw [hsub1f]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hsubq : sub.1 qgen = 0 := by
    rw [hsub1f]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hsub1d : ∀ i j : ℕ, sub.1 (i • Sgen + j • qgen) ∈ QW := by
    intro i j
    have hmem : (0, ![0, 1, 0]) ∈ QW :=
      (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2
    rw [map_add, map_nsmul, map_nsmul, hsubS, hsubq, smul_zero]
    exact add_mem (nsmul_mem hmem i) (zero_mem _)
  have hsub1_CX : ∀ l ∈ CX, sub.1 l ∈ QW := fun l hl =>
    blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g s l hl
  have hwtid : ∀ l, wt (sub.1 l) + sub.2 l * (if Even (r : ℤ) then -2 else -1) = wt l :=
    fun l => weight_blowupSubstitution X I r hr codimension g l
  have hδcomp2 : ∀ i j : ℕ, (j • y).val + ((i : ℤ) - (j : ℤ)) • (0, ![0, 0, 1]) =
      i • Sgen + j • qgen := by
    intro i j
    show (j • (0, ![0, 1, 0]) + ((i : ℤ) - (j : ℤ)) • (0, ![0, 0, 1]) :
        N₁[X.over] × (Fin 3 → ℤ)) =
      i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])
    refine Prod.ext ?_ ?_
    · show ((j • (0, ![0, 1, 0]) + ((i : ℤ) - (j : ℤ)) • (0, ![0, 0, 1])) :
          N₁[X.over] × (Fin 3 → ℤ)).1 =
        (i • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
          j • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))).1
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    · funext i'
      show ((j • (0, ![0, 1, 0]) + ((i : ℤ) - (j : ℤ)) • (0, ![0, 0, 1])) :
          N₁[X.over] × (Fin 3 → ℤ)).2 i' =
        (i • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
          j • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))).2 i'
      fin_cases i' <;> simp <;> ring
  -- finite sublevels of translated families
  have hfin_translate : ∀ (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (δ : Λ), (∀ l m, (l ∉ CX ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) →
      ∀ B : ℝ, {p : Λ × M | (fun l => vx (l - δ)) p.1 p.2 ≠ 0 ∧ ρ p ≤ B}.Finite := by
    intro vx δ hvan B
    have hfin1 : {q : Λ × M | vx q.1 q.2 ≠ 0 ∧ ρ q ≤ B - ρ (δ, 0)}.Finite := by
      refine (hρfin (B - ρ (δ, 0))).subset ?_
      rintro q ⟨hqne, hqle⟩
      have hqCX : q.1 ∈ CX := by
        by_contra hc
        exact hqne (hvan q.1 q.2 (Or.inl hc))
      exact ⟨hqCX, hqle⟩
    have hinjΦ : Function.Injective (fun p : Λ × M => (p.1 - δ, p.2)) := by
      intro a b h
      have h1 : (a.1 - δ, a.2) = (b.1 - δ, b.2) := h
      obtain ⟨hf, hs⟩ := Prod.mk.injEq .. |>.mp h1
      exact Prod.ext ((Equiv.subRight δ).injective hf) hs
    have heq : {p : Λ × M | (fun l => vx (l - δ)) p.1 p.2 ≠ 0 ∧ ρ p ≤ B} ⊆
        (fun p : Λ × M => (p.1 - δ, p.2)) ⁻¹'
          {q : Λ × M | vx q.1 q.2 ≠ 0 ∧ ρ q ≤ B - ρ (δ, 0)} := by
      rintro p ⟨hpne, hpB⟩
      refine ⟨?_, ?_⟩
      · exact hpne
      · have hρeq : ρ p = ρ (p.1 - δ, p.2) + ρ (δ, 0) := by
          have hpeq : p = (p.1 - δ, p.2) + (δ, 0) :=
            Prod.ext_iff.mpr ⟨(sub_add_cancel p.1 δ).symm, by simp⟩
          exact (congrArg ρ hpeq).trans (map_add ρ _ _)
        linarith
    exact (hfin1.preimage hinjΦ.injOn).subset heq
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  -- the relation
  let Rel : ∀ w : ℤ, (L → M → LocalizedBorelLoopCohomology F ℂ) →
      ((Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) → Prop :=
    fun w v t => ∃ bx u,
      FixedDivisorFourierImage (ComplexPoint X.over) (fun l : L => l.val) (0, ![-1, 0, 1]) true 0
        (masterNormalFactorX X.over)
        (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).1) bx ∧
      OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary u bx ∧
      (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → u l m = 0) ∧
      (∀ l m k n, ((u l m).coeff k) n ≠ 0 →
        wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w) ∧
      (∀ l m, u l m ≠ 0 → sub.1 l ∈ QW) ∧
      (∀ B : ℝ, {p : Λ × M | u p.1 p.2 ≠ 0 ∧ ρ p ≤ B}.Finite) ∧
      FourierCoefficientReindex (fun l : Λ => ((sub.1 l, sub.2 l) : Λ × ℤ)) u t
  obtain ⟨hRel_add, hRel_smul, hRel_uniq, hRel_gen⟩ :=
    masterFourierSourceFiltrationBaseRel_package X I r hr codimension g ω N b degree hbdeg P hP0
      ρ hρexp hρτ hρfin hshift hgoodExists
  -- span description of the source filtration
  let Sw : ℤ → Set (L → M → LocalizedBorelLoopCohomology F ℂ) := fun w =>
    {x | ∃ j : ℕ, ∃ p R, input (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R ∧
      x = word (j • y) (-(j : ℤ)) R}
  have hGspan : ∀ w : ℤ, G.1 w = Submodule.span ℂ (Sw w) := by
    intro w
    have hmem := mem_fourierDegreewiseAdicTower_carrier (k := ℂ)
      (fun w' i j => {v | ∃ p R, MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
        (w' - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R ∧
        v = masterShiftedFourierWord X I r hr codimension g ω (j • y) ((i : ℤ) - (j : ℤ)) R}) w
    have hseteq : {x | ∃ j, x ∈ (fun (w' : ℤ) (i j : ℕ) => {v | ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w' - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R ∧
        v = masterShiftedFourierWord X I r hr codimension g ω (j • y) ((i : ℤ) - (j : ℤ)) R}) w 0 j} =
        Sw w := by
      ext z
      constructor
      · rintro ⟨j, p, R, hinput, hxy⟩
        refine ⟨j, p, R, ?_, ?_⟩
        · rw [show w - 2 * ((r : ℤ) - 1) * (j : ℤ) =
              w - 2 * ((0 : ℕ) : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) by push_cast; ring]
          exact hinput
        · rw [show (-(j : ℤ)) = ((0 : ℕ) : ℤ) - (j : ℤ) by push_cast; ring]
          exact hxy
      · rintro ⟨j, p, R, hinput, hxy⟩
        refine ⟨j, p, R, ?_, ?_⟩
        · rw [show w - 2 * ((0 : ℕ) : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) =
              w - 2 * ((r : ℤ) - 1) * (j : ℤ) by push_cast; ring]
          exact hinput
        · rw [show ((0 : ℕ) : ℤ) - (j : ℤ) = -(j : ℤ) by push_cast; ring]
          exact hxy
    apply le_antisymm
    · intro x hx
      exact (Submodule.span_le.mpr (fun y hy => Submodule.subset_span (by rw [← hseteq]; exact hy))) ((hmem x).mp hx)
    · intro x hx
      exact (hmem x).mpr ((Submodule.span_le.mpr
        (fun y hy => Submodule.subset_span (by rw [hseteq]; exact hy))) hx)
  -- the linear maps on each graded piece
  have hφ : ∀ w : ℤ, ∃ φ : (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint X.over) Λ J
        (fun l => l.1 ∈ QW) lauDegree θ w),
      ∀ (v : G.1 w) (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
        Rel w v.val t → (φ v).val = t := by
    intro w
    have htarget : ∀ (v : L → M → LocalizedBorelLoopCohomology F ℂ)
        (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
        Rel w v t → t ∈ fourierTargetPositivePiece (ComplexPoint X.over) Λ J
          (fun l => l.1 ∈ QW) lauDegree θ w := by
      rintro v t ⟨bx, u, -, -, hodd, hwt, hsub, -, ht⟩
      rw [mem_fourierTargetPositivePiece_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro l m hcond
        rcases hcond with hnot | hodd'
        · refine fourierCoefficientReindex_eq_zero ht l m (fun l₀ hl₀ => ?_)
          by_contra hne
          exact hnot (congrArg Prod.fst hl₀ ▸ hsub l₀ m hne)
        · exact fourierCoefficientReindex_eq_zero ht l m (fun l₀ _ => hodd l₀ m hodd')
      · intro l m
        refine ⟨-((w - wt l - m.sum (fun j e => (e : ℤ) * θ j)).natAbs) - 1, ?_⟩
        intro kk hkk
        by_contra hne
        obtain ⟨a, ha⟩ : ∃ a, ((t (l, kk) m).coeff a) ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hne (Polynomial.ext hc)
        obtain ⟨n, hn⟩ : ∃ n, (((t (l, kk) m).coeff a)) n ≠ 0 := by
          by_contra hc
          push Not at hc
          apply ha
          ext n'
          exact hc n'
        obtain ⟨l₀, hl₀, hcoeff⟩ :=
          fourierCoefficientReindex_exists_coeff_ne_zero ht (l, kk) m a n hn
        have hf1 : sub.1 l₀ = l := congrArg Prod.fst hl₀
        have hf2 : sub.2 l₀ = kk := congrArg Prod.snd hl₀
        have hw := hwt l₀ m a n hcoeff
        have hid := hwtid l₀
        rw [hf1, hf2] at hid
        have hC0le : kk * (if Even (r : ℤ) then (-2 : ℤ) else -1) ≤
            w - wt l - m.sum (fun j e => (e : ℤ) * θ j) := by
          have h2a : 0 ≤ 2 * (a : ℤ) + (n : ℤ) := by
            have ha0 := Nat.cast_nonneg (α := ℤ) a
            have hn0 := Nat.cast_nonneg (α := ℤ) n
            linarith
          linarith
        have hC0 : w - wt l - m.sum (fun j e => (e : ℤ) * θ j) ≤
            ((w - wt l - m.sum (fun j e => (e : ℤ) * θ j)).natAbs : ℤ) := by omega
        by_cases hev : Even (r : ℤ)
        · simp only [hev, if_true] at hC0le
          linarith
        · simp only [hev, if_false] at hC0le
          linarith
      · intro l m a n hne
        obtain ⟨l₀, hl₀, hcoeff⟩ :=
          fourierCoefficientReindex_exists_coeff_ne_zero ht l m a n hne
        have hf1 : sub.1 l₀ = l.1 := congrArg Prod.fst hl₀
        have hf2 : sub.2 l₀ = l.2 := congrArg Prod.snd hl₀
        have hw := hwt l₀ m a n hcoeff
        have hid := hwtid l₀
        rw [hf1, hf2] at hid
        show wt l.1 + l.2 * (if Even (r : ℤ) then (-2 : ℤ) else -1) +
          m.sum (fun j e => (e : ℤ) * θ j) + 2 * (a : ℤ) + (n : ℤ) = w
        linarith
    obtain ⟨φ', hφ', hφ'N⟩ := exists_linearMap_of_relation (Rel w)
      (fun {v v' t t'} h1 h2 => hRel_add w h1 h2) (fun c {v t} h => hRel_smul w c h)
      (fun {v t t'} h1 h2 => hRel_uniq w h1 h2) (Sw w) (by
        rintro v ⟨j, p, R, hinput, rfl⟩
        exact hRel_gen w j p R hinput)
    refine ⟨(φ'.codRestrict _ (fun v => hφ'N _ htarget v)).comp
      (LinearEquiv.ofEq _ _ (hGspan w)).toLinearMap, ?_⟩
    intro v t ht
    show φ' ((LinearEquiv.ofEq _ _ (hGspan w)) v) = t
    exact hφ' _ t ht
  refine ⟨fun w => (hφ w).choose, ?_⟩
  intro w p R bx vx hinput hgood i j
  set d₂ : Λ := i • Sgen + j • qgen with hd₂
  obtain ⟨himgE, hvx, hoddvx, hwtvx⟩ := hgood
  obtain ⟨bt, cz, himg⟩ := himgE
  have hgen : ∀ (n : ℕ), ∃ p' R', input (w + 2 * (n : ℤ)) p' R' ∧
      ∀ t : ℤ, word (j • y) (t + (n : ℤ)) R = word (j • y) t R' := by
    intro n
    induction n with
    | zero => exact ⟨p, R, by rw [Nat.cast_zero, mul_zero, add_zero]; exact hinput, fun t => by rw [Nat.cast_zero, add_zero]⟩
    | succ n ih =>
      obtain ⟨p₁, R₁, hinput₁, hword₁⟩ := ih
      obtain ⟨p₂, R₂, hinput₂, hword₂⟩ := hshift (w + 2 * (n : ℤ)) p₁ R₁ hinput₁
      refine ⟨p₂, R₂, ?_, ?_⟩
      · rw [show w + 2 * ((n + 1 : ℕ) : ℤ) = w + 2 * (n : ℤ) + 2 by push_cast; ring]
        exact hinput₂
      intro t
      calc word (j • y) (t + ((n + 1 : ℕ) : ℤ)) R
          = word (j • y) ((t + 1) + (n : ℤ)) R := by
            rw [show t + ((n + 1 : ℕ) : ℤ) = (t + 1) + (n : ℤ) by push_cast; ring]
        _ = word (j • y) (t + 1) R₁ := hword₁ (t + 1)
        _ = word (j • y) t R₂ :=
            masterShiftedFourierWord_shift_succ X I r hr codimension g ω (j • y) t R₁ R₂ hword₂
  obtain ⟨p', R', hinput', hword'⟩ := hgen i
  have hword'i : word (j • y) ((i : ℤ) - (j : ℤ)) R = word (j • y) (-(j : ℤ)) R' := by
    have h := hword' (-(j : ℤ))
    rwa [show (-(j : ℤ)) + (i : ℤ) = (i : ℤ) - (j : ℤ) by ring] at h
  have hinput'' : input (w + wt (i • Sgen + j • qgen) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p' R' := by
    rw [hwtd i j]
    convert hinput' using 2
    ring
  have hv : word (j • y) ((i : ℤ) - (j : ℤ)) R ∈ G.1 (w + wt (i • Sgen + j • qgen)) := by
    rw [hword'i, hGspan]
    exact Submodule.subset_span ⟨j, p', R', hinput'', rfl⟩
  refine ⟨hv, ?_⟩
  rw [masterFourierImages_def] at himg
  obtain ⟨-, -, hslice, -, -⟩ := himg
  have hwordimg := (masterShiftedFourierWord_images X I r hr codimension g ω (j • y)
    ((i : ℤ) - (j : ℤ)) R bx bt).1 hslice
  have hbxw : FixedDivisorFourierImage (ComplexPoint X.over) (fun l : L => l.val)
      (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
      (fun l m => (masterBorelRestrictionHom X.over I g
        ((word (j • y) ((i : ℤ) - (j : ℤ)) R) l m)).1)
      (fun l m => bx (l - d₂) m) :=
by
    rw [hd₂, ← hδcomp2 i j]
    exact hwordimg
  have hu : OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
      (fun l : Λ => vx (l - d₂)) (fun l : Λ => bx (l - d₂)) :=
    ordinaryFourierSolutionValue_shift X θ ex.1 (fun _ => 1) P.source.primary
      (i • Sgen + j • qgen) hvx
  obtain ⟨t, ht⟩ := hexists_reindex (fun l => vx (l - d₂))
  have hRelw : Rel (w + wt (i • Sgen + j • qgen)) (word (j • y) ((i : ℤ) - (j : ℤ)) R) t := by
    refine ⟨fun l : Λ => bx (l - d₂), fun l : Λ => vx (l - d₂),
      hbxw, hu, ?_, ?_, ?_, ?_, ht⟩
    · show ∀ (l : Λ) (m : M), (∃ j, Odd (θ j) ∧ 1 < m j) →
        (fun l : Λ => vx (l - d₂)) l m = 0
      intro l m hodd'
      exact hoddvx (l - d₂) m (Or.inr hodd')
    · show ∀ (l : Λ) (m : M) (k n : ℕ), (((fun l : Λ => vx (l - d₂)) l m).coeff k) n ≠ 0 →
        wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w + wt d₂
      intro l m k n hne
      have h1 := hwtvx (l - d₂) m k n hne
      rw [map_sub] at h1
      linarith
    · show ∀ (l : Λ) (m : M), (fun l : Λ => vx (l - d₂)) l m ≠ 0 → sub.1 l ∈ QW
      intro l m hne
      have hCX' : l - d₂ ∈ CX := by
        by_contra hc
        exact hne (hoddvx (l - d₂) m (Or.inl hc))
      have h1 := hsub1_CX (l - d₂) hCX'
      have h2 : sub.1 l = sub.1 (l - d₂) + sub.1 (i • Sgen + j • qgen) := by
        rw [← map_add, sub_add_cancel]
      rw [h2]
      exact add_mem h1 (hd₂.symm ▸ hsub1d i j)
    · exact hfin_translate vx d₂ hoddvx
  have hφval := (hφ (w + wt (i • Sgen + j • qgen))).choose_spec
    ⟨word (j • y) ((i : ℤ) - (j : ℤ)) R, hv⟩ t hRelw
  rw [hφval]
  exact fourierCoefficientReindex_shift d₂ ht

end HodgeAtoms
