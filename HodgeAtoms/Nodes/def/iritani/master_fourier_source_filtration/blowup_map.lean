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
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.word_maps
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_word_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api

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
/-- The Fourier solution values on the blowup of the shifted words extend to linear maps from the
spans of the words to the chamber pieces. -/
@[blueprint "master_fourier_source_filtration_blowup_map"]
theorem masterFourierSourceFiltration_exists_blowup_map (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      let good (w : ℤ) (R : rat)
          (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) : Prop :=
        (∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz) ∧
        OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt bt ∧
        (∀ (l : Λ) (m : M), (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vt l m = 0) ∧
        ∀ (l : Λ) (m : M) (k n : ℕ), ((vt l m).coeff k) n ≠ 0 →
          wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (p' : pos) (R' : rat), input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R') →
        (∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)), good w R bt vt) →
        ∃ φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
            (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w),
          ∀ (w : ℤ) (p : pos) (R : rat)
            (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
            input w p R → good w R bt vt → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt
                  (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val := by
  classical
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower sub
    Xt Z ex pos rat word slice b degree hdeg θ input G P good hshift hgood
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hwtS : wt Sgen = 2 := hgen.1
  have hwtq : wt qgen = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hS_Ct : Sgen ∈ Ct := hgen.2.2.1
  have hq_Ct : qgen ∈ Ct := hgen.2.2.2
  have hwtd : ∀ i j : ℕ, wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    rw [map_add, map_nsmul, map_nsmul, hwtS, hwtq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hd_Ct : ∀ i j : ℕ, i • Sgen + j • qgen ∈ Ct := fun i j =>
    Ct.add_mem (Ct.nsmul_mem hS_Ct i) (Ct.nsmul_mem hq_Ct j)
  have hinj : Function.Injective (fun l : Λ => ((l, (0 : ℤ)) : Λ × ℤ)) :=
    fun l l' hl => congrArg Prod.fst hl
  -- the relation between a word and its value in the target
  let Rel : ℤ → (L → M → LocalizedBorelLoopCohomology F ℂ) →
      ((Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) → Prop :=
    fun w v t => ∃ (exc : Subalgebra.center ℂ (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)))
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (u : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      exc.val = LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) ∧
      FixedDivisorFourierImage (ComplexPoint Bl[X.over,I]) (fun l : L => l.val) Sgen false
        exc (masterNormalFactorXt X.over I g)
        (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).2.2) bx ∧
      OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary u bx ∧
      (∀ l m, (l ∉ Ct ∨ ∃ jj, Odd (θ jj) ∧ 1 < m jj) → u l m = 0) ∧
      (∀ l m k n, ((u l m).coeff k) n ≠ 0 →
        wt l + m.sum (fun jj e => (e : ℤ) * θ jj) + 2 * (k : ℤ) + n = w) ∧
      FourierCoefficientReindex (fun l : Λ => ((l, (0 : ℤ)) : Λ × ℤ)) u t
  have hadd : ∀ (w : ℤ) (v v' : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      Rel w v t → Rel w v' t' → Rel w (v + v') (t + t') := by
    rintro w v v' t t' ⟨exc, bx, u, hexc, hfix, hval, hvan, hhom, hrei⟩
      ⟨exc', bx', u', hexc', hfix', hval', hvan', hhom', hrei'⟩
    obtain rfl : exc = exc' := Subtype.ext (hexc.trans hexc'.symm)
    refine ⟨exc, bx + bx', u + u', hexc, ?_, ?_, ?_, ?_, fourierCoefficientReindex_add hrei hrei'⟩
    · have h0 := fixedDivisorFourierImage_add (ComplexPoint Bl[X.over,I]) (fun l : L => l.val)
        Sgen false hfix hfix'
      have hfam : (fun l m => (masterBorelRestrictionHom X.over I g ((v + v') l m)).2.2) =
          (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).2.2) +
          (fun l m => (masterBorelRestrictionHom X.over I g (v' l m)).2.2) := by
        funext l m
        exact congrArg (fun z => z.2.2)
          (map_add (masterBorelRestrictionHom X.over I g) (v l m) (v' l m))
      rw [hfam]
      exact h0
    · exact ordinaryFourierSolutionValue_add Xt θ ex.2.1 (fun _ => 1) P.blowup.primary hval hval'
    · intro l m hl
      show u l m + u' l m = 0
      rw [hvan l m hl, hvan' l m hl, add_zero]
    · intro l m k n hne
      have hne' : ((u l m).coeff k) n + ((u' l m).coeff k) n ≠ 0 := by
        have he : ((u + u') l m).coeff k = (u l m).coeff k + (u' l m).coeff k :=
          Polynomial.coeff_add _ _ _
        rw [he] at hne
        exact hne
      by_cases h0 : ((u l m).coeff k) n = 0
      · exact hhom' l m k n fun h1 => hne' (by rw [h0, h1, add_zero])
      · exact hhom l m k n h0
  have hsmul : ∀ (w : ℤ) (c : ℂ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      Rel w v t → Rel w (c • v) (c • t) := by
    rintro w c v t ⟨exc, bx, u, hexc, hfix, hval, hvan, hhom, hrei⟩
    refine ⟨exc, c • bx, c • u, hexc, ?_, ?_, ?_, ?_, fourierCoefficientReindex_smul c hrei⟩
    · have h0 := fixedDivisorFourierImage_smul (ComplexPoint Bl[X.over,I]) (fun l : L => l.val)
        Sgen false c hfix
      have hfam : (fun l m => (masterBorelRestrictionHom X.over I g ((c • v) l m)).2.2) =
          c • (fun l m => (masterBorelRestrictionHom X.over I g (v l m)).2.2) := by
        funext l m
        exact congrArg (fun z => z.2.2)
          (AlgHom.map_smul_of_tower (masterBorelRestrictionHom X.over I g) c (v l m))
      rw [hfam]
      exact h0
    · exact ordinaryFourierSolutionValue_smul Xt θ ex.2.1 (fun _ => 1) P.blowup.primary c hval
    · intro l m hl
      show c • u l m = 0
      rw [hvan l m hl, smul_zero]
    · intro l m k n hne
      refine hhom l m k n fun h0 => hne ?_
      have he : ((c • u) l m).coeff k = c • (u l m).coeff k := Polynomial.coeff_smul _ _ _
      rw [he]
      show c • ((u l m).coeff k) n = 0
      rw [h0, smul_zero]
  have huniq : ∀ (w : ℤ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t t' : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      Rel w v t → Rel w v t' → t = t' := by
    rintro w v t t' ⟨exc, bx, u, hexc, hfix, hval, hvan, hhom, hrei⟩
      ⟨exc', bx', u', hexc', hfix', hval', hvan', hhom', hrei'⟩
    obtain rfl : exc = exc' := Subtype.ext (hexc.trans hexc'.symm)
    have hbx : bx = bx' := funext fun l => funext fun m => funext fun n =>
      fixedDivisorFourierImage_unique (ComplexPoint Bl[X.over,I]) (fun l : L => l.val) Sgen false
        hfix hfix' (fun _ => rfl) l n
    subst hbx
    have hdiff := ordinaryFourierSolutionValue_add Xt θ ex.2.1 (fun _ => 1) P.blowup.primary hval
      (ordinaryFourierSolutionValue_smul Xt θ ex.2.1 (fun _ => 1) P.blowup.primary (-1 : ℂ) hval')
    have hb0 : bx + (-1 : ℂ) • bx = fun _ _ _ => 0 := by
      funext l m n
      show bx l m n + (-1 : ℂ) • bx l m n = 0
      rw [neg_one_smul, add_neg_cancel]
    rw [hb0] at hdiff
    have hu0 := masterFourierBlowupValue_eq_zero X I r hr codimension g ω N θ P _
      (fun l m hl => by
        show u l m + (-1 : ℂ) • u' l m = 0
        rw [hvan l m hl, hvan' l m hl, smul_zero, add_zero]) hdiff
    have huu : u = u' := by
      funext l m
      have h1 : u l m + (-1 : ℂ) • u' l m = 0 := congrFun (congrFun hu0 l) m
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      exact sub_eq_zero.mp h1
    subst huu
    funext p m
    rw [fourierCoefficientReindex_out_eq hrei, fourierCoefficientReindex_out_eq hrei']
  have htarget : ∀ (w : ℤ) (v : L → M → LocalizedBorelLoopCohomology F ℂ)
      (t : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      Rel w v t → t ∈ fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
        (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w := by
    rintro w v t ⟨exc, bx, u, -, -, -, hvan, hhom, hrei⟩
    rw [mem_fourierTargetPositivePiece_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro p m hp
      refine fourierCoefficientReindex_eq_zero hrei p m fun d hd => ?_
      subst hd
      exact hvan d m (hp.imp (fun hn hd => hn ⟨hd, rfl⟩) id)
    · intro l m
      refine ⟨0, fun k hk => fourierCoefficientReindex_eq_zero hrei (l, k) m fun d hd => ?_⟩
      exact absurd (congrArg Prod.snd hd) (ne_of_gt hk)
    · intro p m k n hne
      obtain ⟨d, hd, hcoeff⟩ := fourierCoefficientReindex_exists_coeff_ne_zero hrei p m k n hne
      subst hd
      exact hhom d m k n hcoeff
  have hword : ∀ (w : ℤ) (Rr : rat)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      (∃ p, input w p Rr) → good w Rr bt vt → ∀ i j : ℕ,
      ∃ t, Rel (w + wt (i • Sgen + j • qgen)) (word (j • y) ((i : ℤ) - (j : ℤ)) Rr) t ∧
        FourierCoefficientReindex
          (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt t := by
    rintro w Rr bt vt - ⟨⟨bx, cz, himgs⟩, hval, hvan, hhom⟩ i j
    rw [masterFourierImages_def] at himgs
    obtain ⟨exc, hexc, -, hbt, -⟩ := himgs
    have hw := (masterShiftedFourierWord_images X I r hr codimension g ω (j • y)
      ((i : ℤ) - (j : ℤ)) Rr bx bt).2 exc hbt
    have hδ : (j • y).val + ((i : ℤ) - (j : ℤ)) • ((0, ![0, 0, 1]) : Λ) =
        i • Sgen + j • qgen := by
      show (j • ((0, ![0, 1, 0]) : Λ) + ((i : ℤ) - (j : ℤ)) • ((0, ![0, 0, 1]) : Λ) : Λ) =
        i • ((0, ![0, 0, 1]) : Λ) + j • ((0, ![0, 1, -1]) : Λ)
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      · funext t
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
        fin_cases t <;> simp <;> ring
    rw [hδ] at hw
    obtain ⟨t, ht⟩ := fourierCoefficientReindex_exists_of_injective hinj
      (fun l m => vt (l - (i • Sgen + j • qgen)) m)
    refine ⟨t, ⟨exc, _, _, hexc, hw, ordinaryFourierSolutionValue_shift Xt θ ex.2.1 (fun _ => 1)
      P.blowup.primary (i • Sgen + j • qgen) hval, ?_, ?_, ht⟩,
      fourierCoefficientReindex_shift (e := fun l : Λ => (l, (0 : ℤ))) (v := vt)
        (i • Sgen + j • qgen) ht⟩
    · intro l m hl
      refine hvan _ m (hl.imp (fun hn hd => hn ?_) id)
      have := Ct.add_mem hd (hd_Ct i j)
      rwa [sub_add_cancel] at this
    · intro l m k n hne
      have h1 := hhom _ m k n hne
      rw [map_sub] at h1
      linarith
  obtain ⟨φ, hφ⟩ := exists_gradedWordMaps_of_relation (fun w => G.1 w)
    (fun w => fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
      (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w)
    (fun w Rr => ∃ p, input w p Rr) (fun w Rr bt vt => good w Rr bt vt)
    (fun j k Rr => word (j • y) k Rr) 2 (2 * ((r : ℤ) - 1))
    (fun i j => wt (i • Sgen + j • qgen)) hwtd
    (fun w v => mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N b degree w v)
    (fun w Rr ⟨p, hp⟩ => by
      obtain ⟨p', R', hin, he⟩ := hshift w p Rr hp
      exact ⟨R', ⟨p', hin⟩, fun j k =>
        masterShiftedFourierWord_shift_succ X I r hr codimension g ω (j • y) k Rr R' he⟩)
    Rel hadd hsmul huniq htarget
    (fun i j vt t => FourierCoefficientReindex
      (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt t)
    (fun w Rr ⟨p, hp⟩ => hgood w p Rr hp) hword
  exact ⟨φ, fun w p Rr bt vt hin hg i j => hφ w Rr bt vt ⟨p, hin⟩ hg i j⟩

end HodgeAtoms
