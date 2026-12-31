module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Mathlib.RingTheory.PowerSeries.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_product_coeff_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_series_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.chamber_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- For every smooth connected projective complex variety `X`, smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, degeneration data `(g, h)` of `masterData`,
finite-slice cohomology basis data `(bX, bZ)` of `finiteSliceBasis`, and normalized
factorization witness `P` of `normalizedConeFactorization`, the actual normalized base
mirror map `t = P.source.primary` has a unique coefficientwise specialization
`t₀(ϑ) = t(ϑ)|_{Q_W = 0}` retaining `𝔮` in `H*(X; ℂ)[𝔮⁻¹][[ϑ]]`:
all `Q_W = 0` coefficients with positive `𝔮`-exponent vanish, the finite-slice restriction
sum and the `𝔮⁻¹`-support are finite for every even-coordinate multi-index `e`, and
`t₀` is uniquely characterized by `IsBaseMapTaylorSpecialization`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child1"]
theorem baseMapTaylor_child1
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let sub := blowupSubstitutionCoordinates N₁[X.over] 1
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk frame.degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P →
        (∀ l m, sub.1 l = 0 → sub.2 l < 0 → P.source.primary l m = 0) ∧
        (∀ (k : ℕ) (e : EvenIdx →₀ ℕ),
          (Function.support
            (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e)).Finite) ∧
        (∀ e : EvenIdx →₀ ℕ,
          {k : ℕ | ∑ᶠ m,
            baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m ≠ 0}.Finite) ∧
        ∃! t₀ : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg),
          IsBaseMapTaylorSpecialization X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P t₀ := by
  dsimp only
  intro frame one hframe P hP
  classical
  -- Local abbreviations matching the statement lets.
  let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
  let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
  let EvenIdx := {α : Index // Even (wSlice α)}
  let OddIdx := {α : Index // Odd (wSlice α)}
  let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let J := Fin N ×ₗ ℕ
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  haveI : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X.over bX
  haveI : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : ConnectedSpace (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (ConnectedSpace I.subscheme)
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := by
    obtain ⟨P⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := I.subschemeι ≫ P.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ P.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, P.immersion_toBase]
        rfl
    }⟩⟩
  haveI : Finite (Σ q, ιZ q) :=
    cohomologyBasisIndexFinite (Over.mk (I.subschemeι ≫ X.over.hom)) bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : Finite Index := inferInstance
  haveI : Fintype Index := Fintype.ofFinite _
  haveI : Fintype OddIdx := Fintype.ofFinite _
  haveI : LinearOrder OddIdx :=
    LinearOrder.lift' (Fintype.equivFin OddIdx) (Fintype.equivFin OddIdx).injective
  haveI : ∀ q, Finite (ιX q) := fun q =>
    Finite.of_injective (fun i : ιX q => (⟨q, i⟩ : (Σ q, ιX q)))
      (fun a b h => by injection h with h3)
  -- The slice-linear forms and their basic finiteness properties.
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ)
      (BorelCohomologyRing (ComplexPoint W[X.over, I]) ℂ) :=
    Module.compHom _
      (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W[X.over, I]) ℂ)).toRingHom
  let sliceLinear : J → BulkSuperPolynomialAlgebra ℂ wSlice := fun j =>
    ∑ᶠ α : Index, (((frame.basis.repr (slice.1 α).val) j.1).coeff j.2) •
      bulkGenerator ℂ wSlice α
  have hLspan : ∀ j, sliceLinear j ∈ Submodule.span ℂ (Set.range (bulkGenerator ℂ wSlice)) := by
    intro j
    show (∑ᶠ α : Index, (((frame.basis.repr (slice.1 α).val) j.1).coeff j.2) •
        bulkGenerator ℂ wSlice α) ∈ Submodule.span ℂ (Set.range (bulkGenerator ℂ wSlice))
    rw [finsum_eq_sum_of_fintype]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hLfin : {j : J | sliceLinear j ≠ 0}.Finite := by
    have hfiber : ∀ α : Index,
        {j : J | ((frame.basis.repr (slice.1 α).val) j.1).coeff j.2 ≠ 0}.Finite := by
      intro α
      apply Set.Finite.subset
        (s := ⋃ i : Fin N, {j : J | j.1 = i ∧
          j.2 ∈ (frame.basis.repr (slice.1 α).val i).support}) ?_ ?_
      · rw [← Set.biUnion_univ]
        apply Set.Finite.biUnion Set.finite_univ
        intro i _
        apply Set.Finite.subset
          (s := (fun q : Fin N × ℕ => ((q.1, q.2) : J)) ''
            (Set.univ ×ˢ ↑(frame.basis.repr (slice.1 α).val i).support)) ?_ ?_
        · exact (Set.Finite.prod Set.finite_univ (Finset.finite_toSet _)).image _
        · intro j hj
          obtain ⟨rfl, hj2⟩ := hj
          exact ⟨(j.1, j.2), ⟨Set.mem_univ _, hj2⟩, rfl⟩
      · intro j hj
        exact Set.mem_iUnion.mpr ⟨j.1, rfl, Polynomial.mem_support_iff.mpr hj⟩
    apply Set.Finite.subset
      (s := ⋃ α : Index, {j : J | ((frame.basis.repr (slice.1 α).val) j.1).coeff j.2 ≠ 0}) ?_ ?_
    · rw [← Set.biUnion_univ]
      exact Set.Finite.biUnion Set.finite_univ (fun α _ => hfiber α)
    · intro j hj
      have hex : ∃ α : Index, ((frame.basis.repr (slice.1 α).val) j.1).coeff j.2 ≠ 0 := by
        by_contra hc
        push_neg at hc
        apply hj
        simp [sliceLinear, hc]
      obtain ⟨α, hα⟩ := hex
      exact Set.mem_iUnion.mpr ⟨α, hα⟩
  -- A nonzero summand has nonzero even-coefficient factor.
  have heval : ∀ (k : ℕ) (e : EvenIdx →₀ ℕ) (m : J →₀ ℕ),
      baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m ≠ 0 →
      superEvenCoeffMap ℂ wSlice e
        (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod) ≠ 0 := by
    intro k e m hm h0
    apply hm
    rw [superEvenCoeffMap_apply] at h0
    have h0' : (TensorProduct.lid ℂ (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
        (((MvPolynomial.lcoeff ℂ e).rTensor (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
          (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) = 0 := h0
    calc baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m
        = P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m ⊗ₜ[ℂ]
            (TensorProduct.lid ℂ (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
              (((MvPolynomial.lcoeff ℂ e).rTensor (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
                (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) :=
          baseMapTaylorSpecTerm_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m
      _ = 0 := by rw [h0']; simp
  -- Component (ii): finiteness in `m`.
  have hB : ∀ (k : ℕ) (e : EvenIdx →₀ ℕ),
      (Function.support
        (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e)).Finite := by
    intro k e
    apply Set.Finite.subset (superProdCoeff_finsupp_finite sliceLinear hLspan hLfin e)
    intro m hm
    exact heval k e m hm
  haveI : Fintype (Σ q, ιX q) := Fintype.ofFinite _
  -- Uniform vanishing of high cohomology components of `HX`.
  have hcompBound : ∃ B : ℕ, ∀ (x : HX) (n : ℕ), B < n → x n = 0 := by
    let B := Finset.univ.sup (fun p : (Σ q, ιX q) => p.1)
    refine ⟨B, fun x n hn => ?_⟩
    have hempty : IsEmpty (ιX n) :=
      ⟨fun i => not_le.mpr hn (Finset.le_sup (f := fun p : (Σ q, ιX q) => p.1)
        (Finset.mem_univ (⟨n, i⟩ : (Σ q, ιX q))))⟩
    have hz : ∀ y : Hℂ (TopCat.of (ComplexPoint X.over)) n, y = 0 := by
      intro y
      have h0 : (bX n).repr y = 0 := Finsupp.ext fun i => (hempty.false i).elim
      exact (bX n).repr.injective (by simp [h0])
    exact hz (x n)
  -- `HX` is finite-dimensional.
  haveI : Module.Finite ℂ HX := by
    obtain ⟨B, hB⟩ := hcompBound
    haveI : ∀ q, Fintype (ιX q) := fun q => Fintype.ofFinite _
    let Sfin : Finset HX := (Finset.range (B + 1)).biUnion
      (fun q => Finset.univ.image (fun i : ιX q => DirectSum.lof ℂ ℕ _ q (bX q i)))
    refine ⟨⟨Sfin, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx1 : x = ∑ q ∈ Finset.range (B + 1), DirectSum.lof ℂ ℕ _ q (x q) := by
      have hsupp : x.support ⊆ Finset.range (B + 1) := by
        intro q hq
        rw [Finset.mem_range]
        by_contra hgt
        push_neg at hgt
        have hxq : x q = 0 := hB x q (by omega)
        exact DFinsupp.mem_support_iff.mp hq hxq
      calc x = ∑ q ∈ x.support, DirectSum.lof ℂ ℕ _ q (x q) :=
            (DirectSum.sum_support_of x).symm
        _ = ∑ q ∈ Finset.range (B + 1), DirectSum.lof ℂ ℕ _ q (x q) := by
            apply Finset.sum_subset hsupp
            intro q _ hq
            rw [DFinsupp.notMem_support_iff.mp hq]
            simp
    rw [hx1]
    apply Submodule.sum_mem
    intro q hq
    have hxq : x q = ∑ i, (bX q).repr (x q) i • bX q i := ((bX q).sum_repr (x q)).symm
    rw [hxq, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  -- Weight of `-k • q`.
  have hqeq : qExponent N₁[X.over] = (0, ![0, 1, -1]) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [qExponent]
  have hwt : ∀ k : ℕ, (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (-(k : ℤ) • qExponent N₁[X.over]) = -(2 * (k : ℤ) * ((r : ℤ) - 1)) := by
    intro k
    have hw : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
        (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) :=
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_chamber_generators
        ℂ X.over I r hr codimension ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1
    simp only [hqeq, map_neg, map_zsmul, hw, zsmul_eq_mul]
    push_cast
    ring
  -- Component (iii): finiteness in `k`.
  have hC : ∀ e : EvenIdx →₀ ℕ,
      {k : ℕ | ∑ᶠ m, baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ
        N frame P k e m ≠ 0}.Finite := by
    intro e
    obtain ⟨B, hB⟩ := hcompBound
    set Sfin : Finset (J →₀ ℕ) :=
      (superProdCoeff_finsupp_finite sliceLinear hLspan hLfin e).toFinset with hSfin
    obtain ⟨W, hW⟩ : ∃ W : ℤ, ∀ m ∈ Sfin,
        m.sum (fun a c => (c : ℤ) * (2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) ≤ W := by
      by_cases hne : Sfin.Nonempty
      · refine ⟨(Sfin.image (fun m => m.sum (fun a c => (c : ℤ) *
          (2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))))).max'
          (hne.image _), fun m hm => ?_⟩
        have hmem : m.sum (fun a c => (c : ℤ) * (2 - (frame.degree a.1 : ℤ) -
            2 * (a.2 : ℤ))) ∈ Sfin.image (fun m => m.sum (fun a c => (c : ℤ) *
            (2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))) :=
          Finset.mem_image.mpr ⟨m, hm, rfl⟩
        exact Finset.le_max' _ _ hmem
      · exact ⟨0, fun m hm => (hne ⟨m, hm⟩).elim⟩
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range ((B + W).toNat + 1)))
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    obtain ⟨m, hm⟩ : ∃ m, baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ
        N frame P k e m ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hk (finsum_eq_zero_of_forall_eq_zero hc)
    have hmS : m ∈ Sfin := (Set.Finite.mem_toFinset _).mpr (heval k e m hm)
    have hprim : P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m ≠ 0 := by
      intro h0
      apply hm
      have h0' : P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m = 0 := h0
      calc baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m
          = P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m ⊗ₜ[ℂ]
              (TensorProduct.lid ℂ (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
                (((MvPolynomial.lcoeff ℂ e).rTensor (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
                  (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) :=
            baseMapTaylorSpecTerm_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m
        _ = 0 := by rw [h0']; simp
    obtain ⟨n, hnB, hn⟩ : ∃ n, n ≤ B ∧
        (P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m) n ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hprim
      ext q
      by_cases hqB : q ≤ B
      · rw [hc q hqB]
        simp
      · rw [hB _ q (not_le.mp hqB)]
        simp
    have hdeg := P.source.primary_degree (-(k : ℤ) • qExponent N₁[X.over]) m n hn
    have hdeg2 : (n : ℤ) + (-(2 * (k : ℤ) * ((r : ℤ) - 1))) +
        m.sum (fun a c => (c : ℤ) * (2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) = 2 := by
      rw [hwt k] at hdeg
      exact hdeg
    have hwtB := hW m hmS
    have hk2 : (k : ℤ) ≤ 2 * (k : ℤ) * ((r : ℤ) - 1) := by
      have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      nlinarith [mul_nonneg (Int.natCast_nonneg k) (show (0 : ℤ) ≤ 2 * (r : ℤ) - 3 by omega)]
    have hkbound : (k : ℤ) ≤ B + W := by
      have hnB' : (n : ℤ) ≤ B := by exact_mod_cast hnB
      linarith [hdeg2, hk2, hnB', hwtB]
    omega
  -- Component (i): chamber vanishing.
  have hQ2 : ∀ q ∈ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      q.2 2 = 0 := by
    intro q hq
    have hlat1 := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).2
    simp only [hlat1] at hq
    obtain ⟨δ, -, rfl⟩ := AddSubmonoid.mem_map.mp hq
    have hmap1 := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1
    have happ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
      ℂ X.over I r hr codimension _ g δ
    simp only [hmap1, happ]
    simp
  have hA : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : J →₀ ℕ),
      (blowupSubstitutionCoordinates N₁[X.over] 1).1 l = 0 →
      (blowupSubstitutionCoordinates N₁[X.over] 1).2 l < 0 → P.source.primary l m = 0 := by
    intro l m hl1 hl2
    have hl2' : l.2 2 < 0 := by simpa [blowupSubstitutionCoordinates] using hl2
    have hl0 : l.2 0 = 0 := by
      have h := congrArg (fun v : N₁[X.over] × (Fin 3 → ℤ) => v.2 0) hl1
      simpa [blowupSubstitutionCoordinates] using h
    have hnotmem : l ∉ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
      have hcone : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 =
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ⊔
          AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
          AddSubmonoid.closure {(0, ![0, -1, 1])} :=
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1
      rw [hcone]
      exact sourceCone_not_mem hQ2
        (fun q hq => qwCoordZero_nonneg X.over I r hr codimension g q hq) hl0 hl2'
    exact (P.source.support l m (Or.inl hnotmem)).1
  refine ⟨hA, hB, hC, ?_⟩
  -- Component (iv): existence and uniqueness of `t₀`.
  let hbV := Module.finBasis ℂ HX
  let bΩ : Module.Basis (Finset OddIdx) ℂ OddAlg := Finsupp.basisSingleOne.ExteriorAlgebra
  obtain ⟨t0, ht0, htuniq⟩ := superPolySeriesCoeffMap_existsUnique wSlice hbV bΩ
    (fun k e => ∑ᶠ m, baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ
      N frame P k e m) hC
  refine ⟨t0, ?_, ?_⟩
  · have hiff := isBaseMapTaylorSpecialization_iff X I r hr codimension g h bX bZ hUnitX hUnitZ
      N frame P t0
    exact hiff.mpr ht0
  · intro y hy
    apply htuniq y
    intro k e
    have hiff := isBaseMapTaylorSpecialization_iff X I r hr codimension g h bX bZ hUnitX hUnitZ
      N frame P y
    exact hiff.mp hy k e

end HodgeAtoms
