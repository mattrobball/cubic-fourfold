module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.star_smul_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalars_mem_finite_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.structure_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.star_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.ambient_matrix_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.series_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.variable_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.variable_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.scalar_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.euler_entry_expansions

public section
open scoped DirectSum TensorProduct Classical
namespace HodgeAtoms
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
/-- The graph relates every entry of star multiplication by the pulled-back Euler
field to the translated entry of the chosen ambient matrix. -/
theorem novikovGraph_eulerEntry
    (W : SmoothProjectiveComplexVariety)
    (AW : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hAW : IsAmple W.scheme AW) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree W p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients W.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of W.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of W.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (hunitQ : φQ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint W.over))))
    (ret : Fin (s + 1) ↪ Fin (L + 1))
    (hret0 : ret 0 = 0)
    (hretDeg : ∀ i, eQ (ret i) = deg i)
    (hretPhi : ∀ i, (quantumPoincareBasis W φQ).1 (ret i) =
      complexPointULiftToBetti W.over (φ i).val)
    (A : AlgCat.{0} ℂ)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal A)
    (parityPieces : ZMod 2 → Submodule ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n))
    (parityDecomposition : DirectSum.Decomposition parityPieces)
    (pairingExtension : ((A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+ A))
    (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} →
      Multiplicative (effectiveNumericalCurveClasses W.over.hom) → ℂ)
    (cY : Multiplicative (effectiveNumericalCurveClasses W.over.hom) → A)
    (red : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
      Multiplicative (effectiveNumericalCurveClasses W.over.hom) →
      ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) → ℂ)
    (u : Fin (L + 1) → A)
    (h : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} → ℂ)
    (v : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} → A)
    (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → A)
    (expV : Multiplicative (effectiveNumericalCurveClasses W.over.hom) → A)
    (cEval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
    (star : (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)))
    (hfil : letI : DirectSum.Decomposition parityPieces := parityDecomposition
      letI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n) :=
        Module.Finite.of_basis (quantumPoincareBasis W φQ).1
      filteredActualQuantumCoefficientSubstitution grading 𝒜 parityPieces F
        (quantumPoincareBasis W φQ).1 0 (fun j => (eQ j : ℤ))
        (quantumPoincareBasis W φQ).2.2 (quantumPoincareBasis W φQ).2.1
        pairingExtension pair cY red u h v u' expV cEval star)
    (pairing : Fin m → ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℂ)
    (hpair : ∀ (l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2}) (j : Fin m)
        (c : Multiplicative (effectiveNumericalCurveClasses W.over.hom)),
        l.1 = ret ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩ →
          pair l c = pairing j (Multiplicative.toAdd c))
    (hred : ∀ (i j k : Fin (L + 1)) (c : Multiplicative (effectiveNumericalCurveClasses W.over.hom))
        (P : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ),
        red i j k c P =
          if ∀ t : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
              ((eQ t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
            bulkCorrelatorCoefficient W φQ eQ hQ i j k (Multiplicative.toAdd c)
              (fun t => if ht : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
          else 0)
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    {σ : Type}
    (G : Subalgebra ℂ
      (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hK : ∀ (I : σ →₀ ℕ) (β : MY), ∃ m₀ : ℕ, ∀ x s, (x, s) ∈ G → x ∈ F m₀ →
        (MvPowerSeries.coeff I s).coeff β = 0)
    (hL : ∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
        (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
      (x, s) ∈ G)
    (push : ↥(effectiveNumericalCurveClasses W.structureMap) →+ MY)
    (exponent : ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℤ)
    (cy : Fin m → ℂ)
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (ψ : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
        (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
      →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hCoeff : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses W.structureMap AW) energy
        (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
          (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
        push exponent pairing (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i)) (tt ∘ (fun j : Fin m => ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩)) cy ψ)
    (hu1 : ∀ i : Fin (s + 1), (u (ret i), tt i) ∈ G)
    (hu2 : ∀ l : Fin (L + 1), l ∉ Set.range ret → (u l, 0) ∈ G)
    (hq : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
        (cY (Multiplicative.ofAdd δ),
          MvPowerSeries.C (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) 1))) ∈ G) :
    let e := (quantumPoincareBasis W φQ).1
    let c₁ := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)
      2 (complexifiedTangentChernClass W)
    let M := translatedEulerAmbientMatrixChosen W AW hAW s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
    ∀ l j, ((e.baseChange A).repr
      (star (TensorProduct.comm ℂ _ A (pullbackEulerField A c₁ e eQ u)) ((1 : A) ⊗ₜ[ℂ] e j)) l,
        ψ (M l j)) ∈ G := by
  intro e c₁ M l j
  let d := TopologicalSpace.dim W.scheme
  let : IsProper (W.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper W.structureMap)
  let : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d W.structureMap)
  let k : {i : Fin (s + 1) // m < i.val} → ℕ := fun i => (hdeg i.1 i.2).choose
  have hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i := fun i => (hdeg i.1 i.2).choose_spec
  let V := Option {i : Fin (s + 1) // m < i.val}
  let ω := energyOnEffectiveNumericalClasses W.structureMap AW
  let R := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
    (↥(effectiveNumericalCurveClasses W.structureMap)) ω
  let rings := coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms k (fun i => (hk i).1)
  let P : Subring R := rings.finiteHomogeneous
  let g := (2 : ℕ) • numericalTangentFirstChernDegree (k := ℂ) (X := W.over.left) d
  let w : V → ℤ := fun | none => 2 | some i => 2 - 2 * (k i : ℤ)
  let x : V → R := fun v => TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
  have hmem (y : R) (hy : y ∈ (finite_homogeneous_subring _ V ℂ ω g w).choose) : y ∈ P := by
    refine (rings.finiteHomogeneous_mem_iff y).mpr ?_
    obtain ⟨n, a, b, ha, he⟩ :=
      ((finite_homogeneous_subring _ V ℂ ω g w).choose_spec.1 y).mp hy
    refine ⟨n, a, b, fun j => ⟨(ha j).1, ?_⟩, he⟩
    intro β J hne
    refine Eq.trans ?_ ((ha j).2 β J hne)
    refine congrArg (g β + ·) ?_
    apply Finset.sum_congr rfl
    intro v _
    cases v <;> rfl
  have hconst (b : ℂ) : algebraMap ℂ R b ∈ P :=
    hmem _ (algebraMap_mem_finiteHomogeneousSubring _ V ℂ ω g w b)
  have hx (v : V) : x v ∈ P :=
    hmem _ (variable_mem_finiteHomogeneousSubring _ V ℂ ω g w v)
  have hseries := restrictedCorrelatorSeries_finiteHomogeneous W AW hAW s m hms φ deg hφ hdeg
    L e eQ (quantumPoincareBasis_homogeneous W φQ eQ hQ)
  have hgraph := novikovGraph_structureConstant W AW hAW s m hms φ deg hφ hunit hdeg2 hdeg
    L φQ eQ hQ hunitQ ret hret0 hretDeg hretPhi grading 𝒜 F parityPieces parityDecomposition
    pairingExtension pair cY red u h v u' expV cEval star hfil pairing hpair hred energy hpos
    G hK hL push exponent cy tt ψ hCoeff hu1 hu2 hq
  let _ := parityDecomposition
  have : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n) :=
    Module.Finite.of_basis e
  have hf : filteredActualQuantumCoefficientSubstitution grading 𝒜 parityPieces F
      e 0 (fun j => (eQ j : ℤ)) (quantumPoincareBasis W φQ).2.2
      (quantumPoincareBasis W φQ).2.1 pairingExtension pair cY red u h v u' expV cEval star := hfil
  obtain ⟨-, -, -, -, hzero, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hprod, -⟩ :=
    unfolding hf
  have hd0 : eQ (ret 0) = 0 := by rw [hret0]; exact_mod_cast hzero
  have hd2 : ∀ i : Fin (s+1), 1 ≤ i.val → i.val ≤ m → eQ (ret i) = 2 :=
    fun i h1 h2 => (hretDeg i).trans (hdeg2 i h1 h2)
  let dual := (quantumPoincareBasis W φQ).2.1
  have hleft := translatedEulerStarEntry A e c₁ eQ u dual cEval star (star_smul_left hf) hprod l j
  have hright := translatedEulerAmbientMatrixChosen_entry W AW hAW s m hms φ deg hφ hunit
    hdeg2 hdeg L φQ eQ hQ ret hretPhi k hk l j
  let C (i t : Fin (L+1)) : R := restrictedCorrelatorSeries W AW hAW s m φ (e i) (e j) (e t)
  refine novikovGraph_eulerEntry_of_expansions G P ψ ret eQ hd0 hd2 k
    (fun i => (hretDeg i.1).trans (hk i).2) u tt hu1 hu2 x ?_ ?_
    (fun i => e.repr c₁ i) (fun t => e.repr (dual t) l) (fun i t => cEval i j t) C
    ?_ _ (M l j) hleft hright
  · intro v
    exact ⟨⟨x v, hx v⟩, rfl, translatedEulerCoefficientMap_variable ω energy P push exponent
      pairing _ _ cy ψ hCoeff ⟨x v, hx v⟩ v rfl⟩
  · intro b
    exact translatedEulerCoefficientMap_algebraMap ω energy P push exponent pairing _ _ cy ψ
      hCoeff b (hconst b)
  · intro i t
    let y : P := ⟨C i t, hseries i j t⟩
    exact ⟨y, rfl, hgraph i j t y rfl⟩

end HodgeAtoms
