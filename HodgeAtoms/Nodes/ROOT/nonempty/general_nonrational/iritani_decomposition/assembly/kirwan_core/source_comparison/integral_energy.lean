module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.def.ample_numerical_divisor_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- An injective additive map carries a submonoid of an additive commutative group to its
image in the target. If an additive homomorphism into the integers is nonnegative on the
submonoid, then its restriction to the image submonoid, viewed as a monoid, is an additive
map into the natural numbers, sending `f m` to `Int.toNat (g m)`. -/
theorem intNonnegImageAddMonoidHom
    {G L : Type*} [AddCommGroup G] [AddCommGroup L]
    (f : G →+ L) (hf : Function.Injective f)
    (M : AddSubmonoid G) (g : G →+ ℤ) (hg : ∀ m ∈ M, 0 ≤ g m) :
    ∃ e : M.map f →+ ℕ, ∀ m (hm : m ∈ M),
      e ⟨f m, AddSubmonoid.mem_map_of_mem f hm⟩ = Int.toNat (g m) := by
  classical
  have hmap : ∀ v : M.map f, ∃ m ∈ M, f m = v.1 := fun v => AddSubmonoid.mem_map.mp v.2
  choose δ hδ using hmap
  have hδM : ∀ v, δ v ∈ M := fun v => (hδ v).1
  have hδf : ∀ v, f (δ v) = v.1 := fun v => (hδ v).2
  have hδ_unique : ∀ (v : M.map f) (m : G), m ∈ M → f m = v.1 → m = δ v := fun v m hm hfm =>
    hf (hfm.trans (hδf v).symm)
  have h0 : δ 0 = 0 :=
    (hδ_unique 0 0 M.zero_mem (by rw [map_zero]; rfl)).symm
  have hadd : ∀ v w : M.map f, Int.toNat (g (δ (v + w))) =
      Int.toNat (g (δ v)) + Int.toNat (g (δ w)) := by
    intro v w
    have h : f (δ v + δ w) = (v + w).1 := by
      rw [map_add, hδf v, hδf w]
      rfl
    have hmem : δ v + δ w ∈ M := M.add_mem (hδM v) (hδM w)
    have huniq : δ v + δ w = δ (v + w) := hδ_unique (v + w) (δ v + δ w) hmem h
    rw [← huniq, map_add, Int.toNat_add (hg _ (hδM v)) (hg _ (hδM w))]
  let he : M.map f →+ ℕ :=
    { toFun := fun v => Int.toNat (g (δ v)),
      map_zero' := by simp [h0],
      map_add' := hadd }
  exact ⟨he, fun m hm => by
    show Int.toNat (g (δ ⟨f m, AddSubmonoid.mem_map_of_mem f hm⟩)) = Int.toNat (g m)
    rw [← hδ_unique _ m hm (rfl : f m = (⟨f m, AddSubmonoid.mem_map_of_mem f hm⟩ : M.map f).1)]⟩

/-- There is an ample sheaf on the master blowup whose energy, a natural number on each effective
curve class, is positive off zero and has finite sublevel sets on the curve lattice. -/
theorem exists_master_integralEnergy
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ (ample : InvertibleSheaf (W[X.over,I]).left) (_ : IsAmple (W[X.over,I]).left ample)
      (energy : lat.2.1.1 →+ ℕ),
      (∀ (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (curve : lat.2.1.1),
        curve.val = lat.1.2.1 (masterBlowupCurveEquiv X.over I β.val) →
        (energy curve : ℝ) = energyOnEffectiveNumericalClasses (W[X.over,I]).hom ample β) ∧
      (∀ β, β ≠ 0 → 0 < energy β) ∧
      ∀ b : ℕ, {β | energy β < b}.Finite := by
  intro lat
  classical
  have hWproj : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProjective (W[X.over,I]).hom := hWproj
  haveI : IsProper (W[X.over,I]).hom := inferInstance
  letI : (W[X.over,I]).left.Over S := ⟨(W[X.over,I]).hom⟩
  letI hGP : AlgebraicGeometry.IsGrothendieckProjective ((W[X.over,I]).left ↘ S) :=
    HodgeAtoms.projectiveToGrothendieckProjective (W[X.over,I]).hom
  obtain ⟨H, hH⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ (W[X.over,I]).left
  -- the blowup presentation, with its effective monoid and coordinate map
  let w := (masterBlowupCentre X.over I).blowUpπ ≫
    (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom
  letI hBl : IsProper w := HodgeAtoms.masterBlowup_blowUpπ_comp_hom_isProper X.over I
  let MW : AddSubmonoid (oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
      (⨅ A : InvertibleSheaf (masterBlowupCentre X.over I).blowUp,
        (oneCyclePairing w A).ker)) :=
    effectiveNumericalCurveClasses w
  let coordR := lat.1.2.1
  have hcoord_eq : lat.1.2.1 =
      (equivariantCurveLattice (K := ℂ) ℝ X.over I r hr codimension
        ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1 := rfl
  have hinj : Function.Injective lat.1.2.1 := hcoord_eq.symm ▸
    HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective
      (K := ℂ) ℝ X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  -- the degree of `H` on the curve classes of `W`, pulled back to the blowup
  let degW : (oneCycleGroup (W[X.over,I]).left ⧸
      (⨅ A : InvertibleSheaf (W[X.over,I]).left,
        (oneCyclePairing (W[X.over,I]).hom A).ker)) →+ ℤ :=
    degreeOnNumericalQuotient (W[X.over,I]).hom H
  let deg : (oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
      (⨅ A : InvertibleSheaf (masterBlowupCentre X.over I).blowUp,
        (oneCyclePairing w A).ker)) →+ ℤ :=
    degW.comp (masterBlowupCurveEquiv X.over I).symm.toAddMonoidHom
  -- bundling `W` as a smooth projective complex variety, for positivity of `H`
  let Vw : SmoothProjectiveComplexVariety :=
    { scheme := (W[X.over,I]).left
      isIntegral := (masterBlowupStableMapTarget X I).1
      structureMap := (W[X.over,I]).hom
      smooth := (masterBlowupStableMapTarget X I).2.1
      projective := (masterBlowupStableMapTarget X I).2.2 }
  haveI : IsProjective Vw.structureMap := Vw.projective
  have hVW_proj : AlgebraicGeometry.IsGrothendieckProjective Vw.structureMap :=
    HodgeAtoms.projectiveToGrothendieckProjective Vw.structureMap
  have hnn : ∀ γ' : effectiveNumericalCurveClasses (W[X.over,I]).hom,
      0 ≤ degreeOnNumericalQuotient (W[X.over,I]).hom H γ'.1 := by
    intro γ'
    by_cases h0 : γ' = 0
    · rw [h0]; simp
    · have hpos := positiveEnergyOnEffectiveNumericalClasses Vw H hVW_proj hH γ' h0
      have happ := energyOnEffectiveNumericalClasses_apply Vw.structureMap H γ'
      rw [happ] at hpos
      have hcast : (0 : ℤ) < degreeOnNumericalQuotient Vw.structureMap H γ'.1 := by
        exact_mod_cast hpos
      exact hcast.le
  have hdeg_nonneg : ∀ m ∈ MW, 0 ≤ deg m := by
    intro m hm
    have hmem : (masterBlowupCurveEquiv X.over I).symm m ∈
        effectiveNumericalCurveClasses (W[X.over,I]).hom :=
      masterBlowupCurveEquiv_symm_mem_effective X.over I hm
    exact hnn ⟨(masterBlowupCurveEquiv X.over I).symm m, hmem⟩
  obtain ⟨energy, henergy_prop⟩ := intNonnegImageAddMonoidHom coordR hinj MW deg hdeg_nonneg
  have henergy_prop' : ∀ m (hm : m ∈ MW),
      energy (⟨coordR m, AddSubmonoid.mem_map_of_mem coordR hm⟩ : lat.2.1.1) = Int.toNat (deg m) :=
    henergy_prop
  refine ⟨H, hH, energy, ?_, ?_, ?_⟩
  · intro β curve hcurve
    obtain ⟨δ, hδM, hδeq⟩ := AddSubmonoid.mem_map.mp curve.2
    have hdeq : curve = (⟨coordR δ, AddSubmonoid.mem_map_of_mem coordR hδM⟩ : lat.2.1.1) :=
      Subtype.ext hδeq.symm
    have hcoordδ : lat.1.2.1 (masterBlowupCurveEquiv X.over I β.val) = coordR δ :=
      hcurve.symm.trans hδeq.symm
    have hδeqw : masterBlowupCurveEquiv X.over I β.val = δ := hinj hcoordδ
    have hsymm : (masterBlowupCurveEquiv X.over I).symm δ = β.val := by
      rw [← hδeqw]
      exact AddEquiv.symm_apply_apply _ _
    rw [hdeq]
    have hdegδ : deg δ = degreeOnNumericalQuotient (W[X.over,I]).hom H β.val := by
      show degreeOnNumericalQuotient (W[X.over,I]).hom H
          ((masterBlowupCurveEquiv X.over I).symm δ) = _
      rw [hsymm]
    have h0 : 0 ≤ degreeOnNumericalQuotient (W[X.over,I]).hom H β.val := hnn β
    have hcast : ((Int.toNat (degreeOnNumericalQuotient (W[X.over,I]).hom H β.val) : ℕ) : ℝ) =
        ((degreeOnNumericalQuotient (W[X.over,I]).hom H β.val : ℤ) : ℝ) := by
      have h1 : ((Int.toNat (degreeOnNumericalQuotient (W[X.over,I]).hom H β.val) : ℕ) : ℤ) =
          degreeOnNumericalQuotient (W[X.over,I]).hom H β.val := Int.toNat_of_nonneg h0
      exact_mod_cast h1
    have h0' : ((Int.toNat (deg δ) : ℕ) : ℝ) =
        (energyOnEffectiveNumericalClasses (W[X.over,I]).hom H) β := by
      rw [hdegδ, energyOnEffectiveNumericalClasses_apply (W[X.over,I]).hom H β]
      exact hcast
    exact (congrArg (fun n : ℕ => (n : ℝ)) (henergy_prop' δ hδM)).trans h0'
  · intro β hβ0
    obtain ⟨δ, hδM, hδeq⟩ := AddSubmonoid.mem_map.mp β.2
    have hdeq : β = (⟨coordR δ, AddSubmonoid.mem_map_of_mem coordR hδM⟩ : lat.2.1.1) :=
      Subtype.ext hδeq.symm
    have hδne : δ ≠ 0 := by
      intro hδ0
      subst hδ0
      apply hβ0
      rw [hdeq]
      apply Subtype.ext
      exact map_zero coordR
    have hsymmne : (masterBlowupCurveEquiv X.over I).symm δ ≠ 0 := by
      intro h0
      apply hδne
      have h1 : (masterBlowupCurveEquiv X.over I).symm δ =
          (masterBlowupCurveEquiv X.over I).symm 0 := by rw [h0]; simp
      exact (masterBlowupCurveEquiv X.over I).symm.injective h1
    have hγne : (⟨(masterBlowupCurveEquiv X.over I).symm δ,
        masterBlowupCurveEquiv_symm_mem_effective X.over I hδM⟩ :
          effectiveNumericalCurveClasses (W[X.over,I]).hom) ≠ 0 := by
      intro h
      exact hsymmne (congrArg Subtype.val h)
    have hpos := positiveEnergyOnEffectiveNumericalClasses Vw H hVW_proj hH _ hγne
    have happ := energyOnEffectiveNumericalClasses_apply Vw.structureMap H
      ⟨(masterBlowupCurveEquiv X.over I).symm δ,
        masterBlowupCurveEquiv_symm_mem_effective X.over I hδM⟩
    rw [happ] at hpos
    have hzpos : (0 : ℤ) < degreeOnNumericalQuotient (W[X.over,I]).hom H
        ((masterBlowupCurveEquiv X.over I).symm δ) := by
      exact_mod_cast hpos
    rw [hdeq]
    have hdegδ : deg δ = degreeOnNumericalQuotient (W[X.over,I]).hom H
        ((masterBlowupCurveEquiv X.over I).symm δ) := rfl
    have hZ : (0 : ℤ) < ((Int.toNat (deg δ) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hdeg_nonneg δ hδM), hdegδ]
      exact hzpos
    suffices h : (0 : ℕ) < Int.toNat (deg δ) by
      rw [← henergy_prop' δ hδM] at h
      exact h
    exact_mod_cast hZ
  · intro b
    classical
    have hmap : ∀ β : lat.2.1.1, ∃ m ∈ MW, coordR m = β.val := fun β =>
      AddSubmonoid.mem_map.mp β.2
    choose δ hδ using hmap
    have hδM : ∀ β, δ β ∈ MW := fun β => (hδ β).1
    have hδf : ∀ β, coordR (δ β) = β.val := fun β => (hδ β).2
    have hfin := (HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      (W[X.over,I]).hom
      { count := 1
        count_pos := Nat.one_pos
        lineBundle := fun _ => H
        lineBundle_ample := fun _ => hH
        coefficient := fun _ => 1
        coefficient_pos := fun _ => one_pos }).2 (b : ℝ)
    have henergy : ∀ β : lat.2.1.1, energy β = Int.toNat (deg (δ β)) := by
      intro β
      have h1 := henergy_prop' (δ β) (hδM β)
      have h2 : (⟨coordR (δ β), AddSubmonoid.mem_map_of_mem coordR (hδM β)⟩ : lat.2.1.1) = β :=
        Subtype.ext (hδf β)
      rw [h2] at h1
      exact h1
    refine Set.Finite.of_injOn
      (f := fun β : lat.2.1.1 =>
        (⟨(masterBlowupCurveEquiv X.over I).symm (δ β),
          masterBlowupCurveEquiv_symm_mem_effective X.over I (hδM β)⟩ :
          effectiveNumericalCurveClasses (W[X.over,I]).hom))
      (t := {m : effectiveNumericalCurveClasses (W[X.over,I]).hom |
        ampleCurveEnergy (W[X.over,I]).hom
          { count := 1
            count_pos := Nat.one_pos
            lineBundle := fun _ => H
            lineBundle_ample := fun _ => hH
            coefficient := fun _ => 1
            coefficient_pos := fun _ => one_pos } m.1 < (b : ℝ)})
      ?_ ?_ hfin
    · intro β hβ
      have hlt : deg (δ β) < (b : ℤ) := by
        have h1 : Int.toNat (deg (δ β)) < b := by
          rw [← henergy β]
          exact hβ
        exact (Int.toNat_lt (hdeg_nonneg (δ β) (hδM β))).mp h1
      show ampleCurveEnergy (W[X.over,I]).hom
          { count := 1
            count_pos := Nat.one_pos
            lineBundle := fun _ => H
            lineBundle_ample := fun _ => hH
            coefficient := fun _ => 1
            coefficient_pos := fun _ => one_pos }
          (⟨(masterBlowupCurveEquiv X.over I).symm (δ β),
            masterBlowupCurveEquiv_symm_mem_effective X.over I (hδM β)⟩ :
            effectiveNumericalCurveClasses (W[X.over,I]).hom).1 < (b : ℝ)
      have hACE : ampleCurveEnergy (W[X.over,I]).hom
          { count := 1
            count_pos := Nat.one_pos
            lineBundle := fun _ => H
            lineBundle_ample := fun _ => hH
            coefficient := fun _ => 1
            coefficient_pos := fun _ => one_pos }
          (⟨(masterBlowupCurveEquiv X.over I).symm (δ β),
            masterBlowupCurveEquiv_symm_mem_effective X.over I (hδM β)⟩ :
            effectiveNumericalCurveClasses (W[X.over,I]).hom).1 =
          ((degreeOnNumericalQuotient (W[X.over,I]).hom H
            ((masterBlowupCurveEquiv X.over I).symm (δ β)) : ℤ) : ℝ) := by
        show (∑ i : Fin 1, (1 : ℝ) *
            ((degreeOnNumericalQuotient (W[X.over,I]).hom H
              ((masterBlowupCurveEquiv X.over I).symm (δ β)) : ℤ) : ℝ)) = _
        rw [Fin.sum_univ_one, one_mul]
      rw [hACE]
      have hdegδ : deg (δ β) = degreeOnNumericalQuotient (W[X.over,I]).hom H
          ((masterBlowupCurveEquiv X.over I).symm (δ β)) := rfl
      rw [← hdegδ]
      exact_mod_cast hlt
    · intro β₁ hβ₁ β₂ hβ₂ h
      have h1 : (masterBlowupCurveEquiv X.over I).symm (δ β₁) =
          (masterBlowupCurveEquiv X.over I).symm (δ β₂) := congrArg Subtype.val h
      have h2 : δ β₁ = δ β₂ := (masterBlowupCurveEquiv X.over I).symm.injective h1
      apply Subtype.ext
      rw [← hδf β₁, ← hδf β₂, h2]

end HodgeAtoms
