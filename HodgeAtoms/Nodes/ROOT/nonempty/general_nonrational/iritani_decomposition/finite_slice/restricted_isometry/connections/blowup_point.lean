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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.empty_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api

/-!
The blowup chart of the master gives a point of the cohomology over the exponents of the master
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
/-- The blowup chart of the master gives a point of the cohomology over the exponents of the master
completion, and a regular quantum product with the curve monomials and the coordinates read from it. -/
theorem finiteSlice_blowup_point :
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
  ∀ (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over)))),
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let C := productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm
    ∃ (pt : Λ × ℤ → (J →₀ ℕ) → HT) (c : Multiplicative Cur[Xt] → R)
      (u : Fin (LXt + 1) → R)
      (star : (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt])),
      FourierCoefficientReindex la P.blowup.primary (fun l m => pt l m) ∧
      (∀ l m, pt (la l) m = P.blowup.primary l m) ∧
      (∀ l m, l ∉ Set.range la → pt l m = 0) ∧
      (∀ β n l m, C n l m (c β) = if n = 0 ∧ l = la (ex.2.1 β.toAdd) ∧ m = 0 then 1 else 0) ∧
      finiteSliceRegularProduct R gr₀ U₀ F₀ Xt φXtq eXtq hφXtq c u star ∧
      (∀ i n l m, C n l m (u i) =
        if n = 0 then ((quantumPoincareBasis Xt φXtq).1.map betti[Xt]).repr (pt l m) i else 0) ∧
      ∀ l m, ∑ i, C 0 l m (u i) • betti[Xt] ((quantumPoincareBasis Xt φXtq).1 i) = pt l m := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column hcd1 hcd2 hcol1 hcol2 parity b one degree hb1 hbdeg P hP bXt hbXt ω
    enum τIndex hmono dτ hdτ d degD wtD data hdata wtDτ dataτ hdataτ R Rτ Aτ energy VSeries mirror
    T generator gr₀ _ _ U₀ _ F₀ hG LXt φXtq eXtq hφXtq hunitXtq ex la C
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hsposZ : 0 < (s : ℤ) := by
    exact_mod_cast ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have hfib := blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hprop := blowupSubstitutionProperties s hsposZ lat.2.1.1
    (fun q hq => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hq)
    hfib.1 hfib.2
  have hcones := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have hinj : Function.Injective la :=
    blowupSubstitution_pair_injective s (by exact_mod_cast hsposZ.ne')
  have hcone : ∀ l ∈ (↑lat.2.1.2.2 : Set Λ), (la l).1 ∈ D := by
    intro l hl
    rw [hcones.2] at hl
    exact hprop.2.2 l hl
  have hdegla : ∀ l ∈ (↑lat.2.1.2.2 : Set Λ),
      lat.1.2.2.2 ((la l).1) + (la l).2 * du = lat.1.2.2.2 l := by
    intro l _
    exact weight_blowupSubstitution_of_model ℂ X.over I r hr codimension _ g l
  have heven : ∀ l ∈ (↑lat.2.1.2.2 : Set Λ), Even (lat.1.2.2.2 l) := fun l _ =>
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
  have hexp := finiteSlice_blowup_exponent_data X I r hr codimension g
  revert hexp
  rintro ⟨hmemx, hdegx, hfinx⟩
  have hpt := @finiteSlice_reindexed_point _ _ _ _ _ _ _ _ _ P.blowup la hinj D hcone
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
  have hdeg02 : ∀ k n, (pt (0, k) 0) n ≠ 0 → n = 0 ∨ n = 2 := by
    intro k n hn
    have hptne : pt (0, k) 0 ≠ 0 := fun h0 => hn (by simp [h0])
    obtain ⟨v, hv⟩ : (0, k) ∈ Set.range la := by
      by_contra hcon
      exact hptne (by simpa using hpt3 (0, k) 0 hcon)
    have hprim : P.blowup.primary v 0 = pt (0, k) 0 := by
      rw [← hv]
      simpa using (hpt2 v 0).symm
    have hn' : (P.blowup.primary v 0) n ≠ 0 := by
      rw [hprim]
      exact hn
    have hmemv : v ∈ lat.2.1.2.2 := by
      by_contra hv2
      have h0 := (P.blowup.support v 0 (Or.inl hv2)).1
      exact hn' (by simp [h0])
    have hsub1 : (blowupSubstitutionCoordinates NX s).1 v = 0 := by
      have h1 : (la v).1 = 0 := by rw [hv]
      exact h1
    have hsub1' := hsub1
    rw [blowupSubstitution_fst_apply] at hsub1'
    have hv1 : v.1 = 0 := congrArg Prod.fst hsub1'
    have hv20 : v.2 0 = 0 := by
      have h := congrFun (congrArg Prod.snd hsub1') 0
      simpa using h
    have hv12 : v.2 1 + v.2 2 = 0 := by
      have h := congrFun (congrArg Prod.snd hsub1') 1
      simpa using h
    have ht : 0 ≤ v.2 1 := by
      rw [hcones.2] at hmemv
      obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.mp hmemv
      obtain ⟨dd, hdd, w, hw, hdw⟩ := AddSubmonoid.mem_sup.mp hy
      obtain ⟨α, hα⟩ := AddSubmonoid.mem_closure_singleton.mp hw
      obtain ⟨β, hβ⟩ := AddSubmonoid.mem_closure_singleton.mp hz
      have hv_eq : v = dd + α • ((0, ![0, 1, -1]) : Λ) + β • ((0, ![0, 0, 1]) : Λ) := by
        rw [← hyz, ← hdw, ← hα, ← hβ]
      have hcoord : ∀ i : Fin 3, v.2 i = dd.2 i + (α : ℤ) * ((![0, 1, -1] : Fin 3 → ℤ) i) +
          (β : ℤ) * ((![0, 0, 1] : Fin 3 → ℤ) i) := by
        intro i
        have h : v.2 i = dd.2 i + α • ((![0, 1, -1] : Fin 3 → ℤ) i) +
            β • ((![0, 0, 1] : Fin 3 → ℤ) i) := congrFun (congrArg Prod.snd hv_eq) i
        simpa [nsmul_eq_mul] using h
      have hd22 : dd.2 2 = 0 :=
        equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hdd
      have hdd20 : dd.2 0 = 0 := by
        have h := hcoord 0
        simp at h
        rw [hv20] at h
        exact h.symm
      have hdd1 : dd.1 = 0 := by
        have h : v.1 = dd.1 + α • (0 : NX) + β • (0 : NX) := congrArg Prod.fst hv_eq
        simp only [smul_zero, add_zero] at h
        rw [hv1] at h
        exact h.symm
      have hdd21 : dd.2 1 + (β : ℤ) = 0 := by
        have h1 := hcoord 1
        have h2 := hcoord 2
        simp at h1 h2
        omega
      have he : ((0, ![0, 1, 0]) : Λ) ∈ D := hfib.2
      have hsubdd : sub.1 dd ∈ D :=
        hprop.2.2 dd (AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hdd))
      have hsum : (⟨sub.1 dd, hsubdd⟩ : D) + β • ⟨((0, ![0, 1, 0]) : Λ), he⟩ = 0 := by
        apply Subtype.ext
        show (blowupSubstitutionCoordinates NX s).1 dd + β • ((0, ![0, 1, 0]) : Λ) = 0
        rw [blowupSubstitution_fst_apply]
        apply Prod.ext
        · simp [hdd1]
        · funext i
          fin_cases i <;> simp [hdd20, hd22, hdd21]
      have he0 : (⟨((0, ![0, 1, 0]) : Λ), he⟩ : D) ≠ 0 := by
        intro h0
        have h1 := congrFun (congrArg Prod.snd (congrArg Subtype.val h0)) 1
        simp at h1
      have hw1 : 0 < wtD ⟨((0, ![0, 1, 0]) : Λ), he⟩ := hwt.1 _ he0
      have hw2 : 0 ≤ wtD ⟨sub.1 dd, hsubdd⟩ := by
        by_cases h0 : (⟨sub.1 dd, hsubdd⟩ : D) = 0
        · rw [h0]
          exact le_of_eq (map_zero wtD).symm
        · exact le_of_lt (hwt.1 _ h0)
      have h3 := congrArg wtD hsum
      simp only [map_add, map_nsmul, map_zero, nsmul_eq_mul] at h3
      have hβ0 : β = 0 := by
        by_contra hβ
        have hpos : (0 : ℝ) < (β : ℝ) * wtD ⟨((0, ![0, 1, 0]) : Λ), he⟩ :=
          mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hβ) hw1
        linarith
      have hv21 : v.2 1 = (α : ℤ) - (β : ℤ) := by
        have h := hcoord 1
        simp at h
        omega
      rw [hv21, hβ0]
      simp
    let energyHom : Λ →+ ℝ :=
      { toFun := fun v => ((v.2 1 : ℤ) : ℝ)
        map_zero' := by simp
        map_add' := fun v w => by
          show (((v + w).2 1 : ℤ) : ℝ) = ((v.2 1 : ℤ) : ℝ) + ((w.2 1 : ℤ) : ℝ)
          rw [show (v + w).2 1 = v.2 1 + w.2 1 from rfl]
          push_cast
          ring }
    have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
    have hwq : 0 ≤ lat.1.2.2.2 (0, ![0, 1, -1]) := by
      have hval : lat.1.2.2.2 ((0, ![0, 1, -1]) : Λ) = 2 * ((r : ℤ) - 1) := hgen.2.1
      have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      omega
    have hres : n = 0 ∨ (n : ℤ) = 2 := by
      refine blowupPrimary_empty_degree s enum.symm d (bulk degree) lat.1.2.2.2 energyHom ?_ hwq
        v 0 n ?_ (equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g v)
        (fun j _ => by simp) hsub1 ?_ (P.blowup.primary_degree v 0 n hn')
      · show (0 : ℝ) < (((![0, 1, -1] : Fin 3 → ℤ) 1 : ℤ) : ℝ)
        simp
      · show (0 : ℝ) ≤ ((v.2 1 : ℤ) : ℝ)
        exact_mod_cast ht
      · simp [embedBulkIndex_eq]
        ext ⟨j, hj⟩
        simp
    rcases hres with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by exact_mod_cast h2)
  have hpd := @finiteSlice_point_data du hdu laur Λ _ D lat.1.2.2.2 degD hdegM wtD d data
    hwt.1 hwt.2 R _ _ (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ _ _ U₀ _ F₀ hG J _ enum
    (bulk degree) hbulk Xt LXt φXtq eXtq hφXtq hunitXtq (fun β => la (ex.2.1 β))
    (fun β => hmemx β) (fun β => hdegx β) pt hptsupp hptdeg
    (Or.inr ⟨fun B n => hfinx wtD hwt.2 B n, hdeg02⟩)
  revert hpd
  rintro ⟨c', u, star, hc, hreg, -, hu1, hu2⟩
  refine ⟨pt, c', u, star, ?_, ?_, ?_, ?_, hreg, hu1, hu2⟩
  · simpa using hpt1
  · intro l m
    simpa using hpt2 l m
  · intro l m hl
    simpa using hpt3 l m hl
  · intro β n l m
    by_cases h : n = 0 ∧ l = la (ex.2.1 β.toAdd) ∧ m = 0
    · rw [ite_eq_left h]
      exact (hc β n l m).trans (ite_eq_left h)
    · rw [ite_eq_right h]
      exact (hc β n l m).trans (ite_eq_right h)

end HodgeAtoms
