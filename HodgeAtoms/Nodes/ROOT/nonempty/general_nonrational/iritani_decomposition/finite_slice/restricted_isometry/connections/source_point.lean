module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.exponent_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.reindexed_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.point_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api

/-!
The source chart of the master gives a point of the cohomology over the exponents of the master
completion, and a regular quantum product with the curve monomials and the coordinates read from it.
-/

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.over Y).hom
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of
  (ComplexPoint (SmoothProjectiveComplexVariety.over Y))) n
local notation "betti[" Y "]" => DirectSum.congrLinearEquiv fun n =>
  (cochainModelComparison ℂ (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y)))
    n).toLinearEquiv

attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp

set_option backward.defeqAttrib.useBackward true in
/-- The source chart of the master gives a point of the cohomology over the exponents of the master
completion, and a regular quantum product with the curve monomials and the coordinates read from it. -/
theorem finiteSlice_source_point :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Ct := lat.2.1.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates NX s
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let toCenter : HZ →ₐ[ℂ] HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HC := toCenter (DirectSum.of _ i.1 (bZ i.1 i.2))
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (columnDegree : K → ℕ) (column : K → H),
      (∀ i : IX, columnDegree (.inl i) = i.1) →
      (∀ (j : Fin (r - 1)) (i : IZ), columnDegree (.inr ⟨i.1, (j, i.2)⟩) = 2 * j.val + i.1 + 2) →
      (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ (j : Fin (r - 1)) (i : IZ), column (.inr ⟨i.1, (j, i.2)⟩) =
        DirectSum.of _ (2 * j.val + i.1 + 2) (c.2.1 i.1 j i.2)) →
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = DirectSum.of _ (columnDegree i)
            (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
              ((column i) (columnDegree i)))) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (enum : {n : ℕ // 0 < n} ≃ J)
            (τIndex : K ↪ {n : ℕ // 0 < n}),
            StrictMono τIndex →
            ∀ (dτ : {n : ℕ // 0 < n} → ℕ), (∀ i, dτ (τIndex i) = columnDegree i) →
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = ⟨D, degD, wtD, data⟩ →
              ∀ (wtDτ : D →+ ℝ)
                (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtDτ dτ),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ = ⟨D, degD, wtDτ, dataτ⟩ →
              let R := coneBulkCompletedAlgebra data
              let Rτ := coneBulkCompletedAlgebra dataτ
              let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
              let energy := masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
              let VSeries := TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
                D energy
              let mirror := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b one degree hb1 hbdeg P hP bXt ω
              let T := mirror.1
              let generator (i : K) : VSeries :=
                TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
                    ∀ (gr₀ : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr₀]
                      [SupercommutativeAlgebra R gr₀] (U₀ : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U₀] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ U₀ F₀ →
  ∀ (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over)))),
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let C := productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm
    ∃ (pt : Λ × ℤ → (J →₀ ℕ) → HX) (c : Multiplicative Cur[X] → R)
      (u : Fin (LX + 1) → R)
      (star : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X])),
      FourierCoefficientReindex la P.source.primary (fun l m => pt l m) ∧
      (∀ l m, pt (la l) m = P.source.primary l m) ∧
      (∀ l m, l ∉ Set.range la → pt l m = 0) ∧
      (∀ β n l m, C n l m (c β) = if n = 0 ∧ l = la (ex.1 β.toAdd) ∧ m = 0 then 1 else 0) ∧
      finiteSliceRegularProduct R gr₀ U₀ F₀ X φXq eXq hφXq c u star ∧
      (∀ i n l m, C n l m (u i) =
        if n = 0 then ((quantumPoincareBasis X φXq).1.map betti[X]).repr (pt l m) i else 0) ∧
      ∀ l m, ∑ i, C 0 l m (u i) • betti[X] ((quantumPoincareBasis X φXq).1 i) = pt l m := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column hcd1 hcd2 hcol1 hcol2 parity b one degree hb1 hbdeg P hP bXt hbXt ω
    enum τIndex hmono dτ hdτ d degD wtD data hdata wtDτ dataτ hdataτ R Rτ Aτ energy VSeries mirror
    T generator gr₀ _ _ U₀ _ F₀ hG LX φXq eXq hφXq hunitXq ex la C
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hspos : 0 < (s : ℤ) := by
    exact_mod_cast ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have hfib := blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hprop := blowupSubstitutionProperties s hspos lat.2.1.1
    (fun q hq => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hq)
    hfib.1 hfib.2
  have hcones := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have hinj : Function.Injective la := hprop.1
  have hcone : ∀ l ∈ (↑lat.2.1.2.1 : Set Λ), (la l).1 ∈ D := by
    intro l hl
    rw [hcones.1] at hl
    exact hprop.2.1 l hl
  have hdegla : ∀ l ∈ (↑lat.2.1.2.1 : Set Λ),
      lat.1.2.2.2 ((la l).1) + (la l).2 * du = lat.1.2.2.2 l := by
    intro l _
    exact weight_blowupSubstitution_of_model ℂ X.over I r hr codimension _ g l
  have heven : ∀ l ∈ (↑lat.2.1.2.1 : Set Λ), Even (lat.1.2.2.2 l) := fun l _ =>
    equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g l
  have hodd : ∀ a, Odd (d (enum.symm a)) → Odd (bulk degree a) := by
    intro a ha
    obtain ⟨k, hk⟩ := ha
    refine ⟨-k, ?_⟩
    have hd1 : d (enum.symm a) = degree a.1 + 2 * a.2 := by
      show degree (enum (enum.symm a)).1 + 2 * (enum (enum.symm a)).2 = _
      rw [Equiv.apply_symm_apply]
    have hk' : (d (enum.symm a) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    rw [hd1] at hk'
    push_cast at hk'
    show 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) = 2 * (-k) + 1
    omega
  have hwtkey : ∀ tc, blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = tc →
      (∀ β : tc.1, β ≠ 0 → 0 < tc.2.2.1 β) ∧
        (∀ B : ℝ, {β : tc.1 | tc.2.2.1 β < B}.Finite) := by
    rintro _ rfl
    exact blowupTargetCompletion_weight_bounds ℂ X.over I r hr codimension _ g ω d
  have hwt := hwtkey _ hdata
  have hexp := finiteSlice_source_exponent_data X I r hr codimension g
  revert hexp
  rintro ⟨hmemx, hdegx, hfinx⟩
  have hpt := @finiteSlice_reindexed_point _ _ _ _ _ _ _ _ _ P.source la hinj D hcone
    lat.1.2.2.2 du hdegla heven (fun a => Odd (d (enum.symm a))) hodd 0
    (fun l m hv => (hv rfl).elim) (fun l m n hv => (hv rfl).elim)
  revert hpt
  rintro ⟨pt, hpt1, hpt2, hpt3, hptsupp, hptdeg⟩
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0
    split_ifs <;> norm_num
  have hdegM : ∀ b : D, degD b = lat.1.2.2.2 b.1 := fun b => rfl
  have hbulk : ∀ n, bulk degree (enum n) = 2 - (d n : ℤ) := by
    intro n
    show 2 - (degree (enum n).1 : ℤ) - 2 * ((enum n).2 : ℤ) =
      2 - ((degree (enum n).1 + 2 * (enum n).2 : ℕ) : ℤ)
    push_cast
    ring
  have hpd := @finiteSlice_point_data du hdu laur Λ _ D lat.1.2.2.2 degD hdegM wtD d data
    hwt.1 hwt.2 R _ _ (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ _ _ U₀ _ F₀ hG J _ enum
    (bulk degree) hbulk X LX φXq eXq hφXq hunitXq (fun β => la (ex.1 β))
    (fun β => hmemx β) (fun β => hdegx β) pt hptsupp hptdeg (Or.inl (hfinx wtD hwt.2))
  revert hpd
  rintro ⟨c', u, star, hc, hreg, -, hu1, hu2⟩
  refine ⟨pt, c', u, star, ?_, ?_, ?_, ?_, hreg, hu1, hu2⟩
  · simpa using hpt1
  · intro l m
    simpa using hpt2 l m
  · intro l m hl
    simpa using hpt3 l m hl
  · intro β n l m
    by_cases h : n = 0 ∧ l = la (ex.1 β.toAdd) ∧ m = 0
    · rw [ite_eq_left h]
      exact (hc β n l m).trans (ite_eq_left h)
    · rw [ite_eq_right h]
      exact (hc β n l m).trans (ite_eq_right h)

end HodgeAtoms
