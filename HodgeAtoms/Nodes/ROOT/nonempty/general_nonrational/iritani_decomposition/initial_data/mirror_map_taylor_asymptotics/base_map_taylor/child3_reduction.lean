module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.zero_survives
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3_evalEvenCoeff_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.chamber_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_unsplit
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The `(1, 0)` coefficient of the `Q_W = 0` specialization `t₀` of the base mirror map is the
`𝔮⁻¹`-coefficient at the empty bulk monomial of the source primary family. -/
theorem baseMapTaylor_eval_qInv_eq_source_primary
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
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk frame.degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P →
        ∀ t₀ : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg),
          IsBaseMapTaylorSpecialization X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P t₀ →
          TensorProduct.rid ℂ HX
            ((ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
              (superPolySeriesCoeffMap ℂ HX wSlice 1 0 t₀)) =
            P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) 0 := by
  dsimp only
  intro frame one hframe P hP t₀ hspec
  classical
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
    obtain ⟨Pf⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion Pf.immersion := Pf.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := Pf.ambientDimension
      immersion := I.subschemeι ≫ Pf.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ Pf.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, Pf.immersion_toBase]
        rfl }⟩⟩
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over, I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over, I]) ℂ)).toRingHom
  haveI : Finite (Σ q, ιZ q) :=
    cohomologyBasisIndexFinite (Over.mk (I.subschemeι ≫ X.over.hom)) bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : Finite Index := inferInstance
  have : Fintype Index := Fintype.ofFinite _
  have hspec' := (isBaseMapTaylorSpecialization_iff X I r hr codimension g h bX bZ hUnitX hUnitZ N
    frame P t₀).mp hspec
  have hfin : (Function.support
      (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0)).Finite :=
    (baseMapTaylor_child1 X I r hr codimension g h bX bZ hUnitX hUnitZ N frame one hframe
      P hP).2.1 1 0
  let c : J → Index → ℂ := fun j α =>
    (((frame.basis.repr (slice.1 α).val) (ofLex j).1).coeff (ofLex j).2)
  let sliceLinear (j : J) : BulkSuperPolynomialAlgebra ℂ wSlice :=
    ∑ᶠ α : Index, c j α • bulkGenerator ℂ wSlice α
  have hli (j : J) :
      ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)
        (∑ᶠ α : Index, if h : Odd (wSlice α) then
          c j α • ExteriorAlgebra.ι ℂ (Finsupp.single (⟨α, h⟩ : OddIdx) (1 : ℂ)) else 0) = 0 := by
    rw [finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · rw [map_smul, ExteriorAlgebra.algebraMapInv_ι, smul_zero]
    · simp
  have hprod_ker : ∀ (ℓ : List OddAlg),
      (∃ x ∈ ℓ, ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ) x = 0) →
      ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ) ℓ.prod = 0 := by
    intro ℓ hℓ
    induction ℓ with
    | nil => rcases hℓ with ⟨x, hx, -⟩; simp at hx
    | cons y ys ih =>
      rcases hℓ with ⟨x, hx, hx0⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [List.prod_cons, map_mul, hx0, zero_mul]
      · rw [List.prod_cons, map_mul, ih ⟨x, hmem, hx0⟩, mul_zero]
  have hevalzero (m : J →₀ ℕ) (hm : m ≠ 0) :
      ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)
        (superEvenCoeffMap ℂ wSlice 0
          (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) = 0 := by
    rw [superEvenCoeffMap_zero_prod_linear wSlice c (m.toMultiset.sort (· ≤ ·))]
    have hℓne : ((m.toMultiset.sort (· ≤ ·)).map (fun j : J =>
        ∑ᶠ α : Index, if h : Odd (wSlice α) then
          c j α • ExteriorAlgebra.ι ℂ (Finsupp.single (⟨α, h⟩ : OddIdx) (1 : ℂ)) else 0)) ≠ [] := by
      intro hnil
      have hs : m.toMultiset.sort (· ≤ ·) = [] := List.map_eq_nil_iff.mp hnil
      have h1 : (m.toMultiset.sort (· ≤ ·) : Multiset J) = 0 := by
        simpa using congrArg (fun l : List J => (l : Multiset J)) hs
      have h2 : m.toMultiset = 0 :=
        (Multiset.sort_eq (s := m.toMultiset) (r := (· ≤ ·))).symm.trans h1
      apply hm
      have h3 := (Finsupp.toMultiset_eq_iff (f := m) (s := 0)).mp h2
      simpa using h3
    obtain ⟨x, hxmem⟩ := List.exists_mem_of_ne_nil _ hℓne
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hxmem
    exact hprod_ker _ ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, hli j⟩
  have hevalone :
      ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)
        (superEvenCoeffMap ℂ wSlice 0
          ((((0 : J →₀ ℕ)).toMultiset.sort (· ≤ ·)).map sliceLinear).prod) = 1 := by
    have h0 : ((((0 : J →₀ ℕ)).toMultiset.sort (· ≤ ·)).map sliceLinear) = [] := by simp
    rw [h0, List.prod_nil, superEvenCoeffMap_apply, Algebra.TensorProduct.one_def,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rw [show (MvPolynomial.lcoeff ℂ (0 : EvenIdx →₀ ℕ)) (1 : MvPolynomial EvenIdx ℂ) = 1 by
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_one, if_pos rfl]]
    simp
  have hterm0 :
      TensorProduct.rid ℂ HX
        ((ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
          (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 0)) =
        P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) 0 := by
    rw [baseMapTaylorSpecTerm_apply, ← superEvenCoeffMap_apply, LinearMap.lTensor_tmul]
    change TensorProduct.rid ℂ HX
      (P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) 0 ⊗ₜ[ℂ]
        ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)
          (superEvenCoeffMap ℂ wSlice 0 ((((0 : J →₀ ℕ)).toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) =
      P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) 0
    rw [hevalone, TensorProduct.rid_tmul, one_smul]
  have htermne (m : J →₀ ℕ) (hm : m ≠ 0) :
      TensorProduct.rid ℂ HX
        ((ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
          (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)) = 0 := by
    rw [baseMapTaylorSpecTerm_apply, ← superEvenCoeffMap_apply, LinearMap.lTensor_tmul]
    change TensorProduct.rid ℂ HX
      (P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) m ⊗ₜ[ℂ]
        ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)
          (superEvenCoeffMap ℂ wSlice 0 ((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) = 0
    rw [hevalzero m hm, TensorProduct.tmul_zero, map_zero]
  let L := (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
  have hmapfin : (Function.support
      (fun m : J →₀ ℕ =>
        baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)).Finite := hfin
  calc TensorProduct.rid ℂ HX (L (superPolySeriesCoeffMap ℂ HX wSlice 1 0 t₀))
      = TensorProduct.rid ℂ HX (L (∑ᶠ m : J →₀ ℕ,
          baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)) := by
            rw [hspec' 1 0]
    _ = TensorProduct.rid ℂ HX (∑ᶠ m : J →₀ ℕ,
          L (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)) := by
            rw [map_finsum L hmapfin]
    _ = ∑ᶠ m : J →₀ ℕ, TensorProduct.rid ℂ HX
          (L (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)) := by
            exact ((TensorProduct.rid ℂ HX).toAddEquiv).map_finsum _
    _ = TensorProduct.rid ℂ HX (L
          (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 0)) := by
            refine finsum_eq_single (fun m : J →₀ ℕ => TensorProduct.rid ℂ HX
              (L (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 1 0 m)))
              (0 : J →₀ ℕ) ?_
            intro m hm
            exact htermne m hm
    _ = P.source.primary (-(1 : ℤ) • qExponent N₁[X.over]) 0 := hterm0

/-- Conditional reduction of the `𝔮⁻¹` source primary coefficient at the empty bulk monomial to
the Fourier-image values at the exponent `(0, ![0, -1, 1])`: vanishing at all nonnegative loop
degrees gives vanishing of the source regular part, and the `z⁻¹`-coefficient is the source
primary coefficient. -/
theorem source_primary_neg_q_eq_of_fourier_values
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hframe : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (bx : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue X
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
      P.source.primary P.source.regular bx)
    (hbx_zero : ∀ p : ℕ, bx ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) 0 (p : ℤ) = 0)
    (hbx_neg : bx ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) 0 (-1) = zClass) :
    P.source.primary ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) 0 = zClass := by
  classical
  let q : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
  let J := Fin N ×ₗ ℕ
  let bulk (a : J) : ℤ := 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let CX := lat.2.1.2.1
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  have hconesCX : CX = QW ⊔ AddSubmonoid.closure {((0, ![1, 0, -1]) : (N₁[X.over] × (Fin 3 → ℤ)))} ⊔
      AddSubmonoid.closure {((0, ![0, -1, 1]) : (N₁[X.over] × (Fin 3 → ℤ)))} :=
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1
  have hC0 : ∀ a ∈ CX, ∀ b ∈ CX, a + b = 0 → a = 0 ∧ b = 0 := by
    have hRaw := masterSourceCone_add_eq_zero X I r hr codimension g ampleW
    exact hRaw
  have hQWCX : ∀ a ∈ QW, a ∈ CX := by
    intro a ha
    rw [hconesCX]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left ha)
  have hQadd : ∀ a ∈ QW, ∀ b ∈ QW, a + b = 0 → b = 0 :=
    fun a ha b hb hab => (hC0 a (hQWCX a ha) b (hQWCX b hb) hab).2
  have hQsnd : ∀ a ∈ QW, a.2 2 = 0 :=
    masterFourierBaseOrder_qw_snd_two X I r hr codimension g
  have hQ0 : ∀ a ∈ QW, 0 ≤ a.2 0 :=
    qwCoordZero_nonneg X.over I r hr codimension g
  have hzero_surv := source_chamber_zero_survives QW hQsnd hQ0 hQadd
  have hsurv0 : (0 : (N₁[X.over] × (Fin 3 → ℤ))) ∈ CX ∧ (0 : (N₁[X.over] × (Fin 3 → ℤ))) - q ∉ CX ∧
      ∀ d ∈ QW, d ≠ 0 → (0 : (N₁[X.over] × (Fin 3 → ℤ))) - d ∉ CX := by
    refine ⟨AddSubmonoid.zero_mem CX, ?_, ?_⟩
    · intro hmem
      rw [hconesCX] at hmem
      exact hzero_surv.1 hmem
    · intro d hd hne hmem
      rw [hconesCX] at hmem
      exact hzero_surv.2 d hd hne hmem
  have hv0 : P.source.regular 0 0 = 1 := by
    have hnorm := (geometricFourierUnitFactorization_source_norm X I r hr codimension g frame one P hP 0 hsurv0).2
    simpa using hnorm
  have hτ0 : P.source.primary 0 0 = 0 :=
    (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP).1
  have hqne : q ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg Prod.snd h0) 2
    simp [q] at h1
  have hprim : ∀ a ∈ CX, ∀ b ∈ CX, a + b = q → a = 0 ∨ b = 0 := by
    intro a ha b hb hab
    let g1 : (N₁[X.over] × (Fin 3 → ℤ)) := (0, ![1, 0, -1])
    let g2 : (N₁[X.over] × (Fin 3 → ℤ)) := (0, ![0, -1, 1])
    have hag : a ∈ QW ⊔ AddSubmonoid.closure {g1} ⊔ AddSubmonoid.closure {g2} := by
      rw [← hconesCX]; exact ha
    have hbg : b ∈ QW ⊔ AddSubmonoid.closure {g1} ⊔ AddSubmonoid.closure {g2} := by
      rw [← hconesCX]; exact hb
    obtain ⟨q1, hq1, n1, m1, haeq⟩ := mem_sup_two_closures (Q := QW) (g := g1) (h := g2) hag
    obtain ⟨q2, hq2, n2, m2, hbeq⟩ := mem_sup_two_closures (Q := QW) (g := g1) (h := g2) hbg
    have hsum := hab
    rw [← haeq, ← hbeq] at hsum
    have hq1_0 : 0 ≤ q1.2 0 := hQ0 q1 hq1
    have hq2_0 : 0 ≤ q2.2 0 := hQ0 q2 hq2
    have hq1_2 : q1.2 2 = 0 := hQsnd q1 hq1
    have hq2_2 : q2.2 2 = 0 := hQsnd q2 hq2
    have hcoord0 : q1.2 0 + n1 • (1 : ℤ) + m1 • (0 : ℤ) +
        (q2.2 0 + n2 • (1 : ℤ) + m2 • (0 : ℤ)) = 0 := by
      have h := congrFun (congrArg Prod.snd hsum) 0
      dsimp only [g1, g2, q, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at h
      change q1.2 0 + n1 • (1 : ℤ) + m1 • (0 : ℤ) +
        (q2.2 0 + n2 • (1 : ℤ) + m2 • (0 : ℤ)) = 0 at h
      exact h
    have hcoord2 : q1.2 2 + n1 • (-1 : ℤ) + m1 • (1 : ℤ) +
        (q2.2 2 + n2 • (-1 : ℤ) + m2 • (1 : ℤ)) = 1 := by
      have h := congrFun (congrArg Prod.snd hsum) 2
      dsimp only [g1, g2, q, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at h
      change q1.2 2 + n1 • (-1 : ℤ) + m1 • (1 : ℤ) +
        (q2.2 2 + n2 • (-1 : ℤ) + m2 • (1 : ℤ)) = 1 at h
      exact h
    simp only [nsmul_eq_mul, mul_one, mul_zero, mul_neg] at hcoord0 hcoord2
    have hn1 : n1 = 0 := by omega
    have hn2 : n2 = 0 := by omega
    have hq10 : q1.2 0 = 0 := by omega
    have hq20 : q2.2 0 = 0 := by omega
    have hm12z : (m1 : ℤ) + (m2 : ℤ) = 1 := by omega
    have hm12 : m1 + m2 = 1 := by exact_mod_cast hm12z
    have hcases : (m1 = 0 ∧ m2 = 1) ∨ (m1 = 1 ∧ m2 = 0) := by omega
    rcases hcases with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · left
      have ha_q1 : a = q1 := by
        rw [← haeq, hn1, hm1]
        simp
      have hb_c : b = q2 + g2 := by
        rw [← hbeq, hn2, hm2]
        simp
      have hzero : q1 + q2 = 0 := by
        have h := hab
        rw [ha_q1, hb_c] at h
        have hqg2 : q = g2 := rfl
        rw [hqg2] at h
        have h0' : q1 + (q2 + g2) = g2 := h
        have h' : q1 + q2 + g2 = (0 : (N₁[X.over] × (Fin 3 → ℤ))) + g2 := by
          rw [zero_add, add_assoc]
          exact h0'
        exact add_right_cancel h'
      have hq1zero := (hC0 q1 (hQWCX q1 hq1) q2 (hQWCX q2 hq2) hzero).1
      rw [ha_q1, hq1zero]
    · right
      have hb_q2 : b = q2 := by
        rw [← hbeq, hn2, hm2]
        simp
      have ha_c : a = q1 + g2 := by
        rw [← haeq, hn1, hm1]
        simp
      have hzero : q1 + q2 = 0 := by
        have h := hab
        rw [ha_c, hb_q2] at h
        have hqg2 : q = g2 := rfl
        rw [hqg2] at h
        have h1 : q1 + (g2 + q2) = g2 := by
          rw [← add_assoc]
          exact h
        rw [add_comm g2 q2] at h1
        have h' : q1 + q2 + g2 = (0 : (N₁[X.over] × (Fin 3 → ℤ))) + g2 := by
          rw [zero_add, add_assoc]
          exact h1
        exact add_right_cancel h'
      have hq2zero := (hC0 q1 (hQWCX q1 hq1) q2 (hQWCX q2 hq2) hzero).2
      rw [hb_q2, hq2zero]
  have hexC : ∀ d, ex.1 d ∈ CX :=
    (masterFourierNovikovExponents_mem_cones X I r hr codimension g).1
  have hex0 : ∀ d, ex.1 d = 0 → d = 0 := by
    intro d hd
    rw [masterFourierNovikovExponents_fst_apply X I r hr codimension g d] at hd
    exact Subtype.ext (by simpa using congrArg Prod.fst hd)
  have hex00 : ex.1 0 = 0 := by
    rw [masterFourierNovikovExponents_fst_apply X I r hr codimension g 0]
    simp
  have hτsupp : ∀ l m, l ∉ CX → P.source.primary l m = 0 :=
    fun l m hl => (P.source.support l m (Or.inl hl)).1
  have hvsupp : ∀ l m, l ∉ CX → P.source.regular l m = 0 :=
    fun l m hl => (P.source.support l m (Or.inl hl)).2
  have hpoly : ∀ p : ℕ, bx q 0 (p : ℤ) = (P.source.regular q 0).coeff p := by
    intro p
    obtain ⟨B, cor, hIn, hall⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm X bulk ex.1 (fun _ => 1)
        P.source.primary P.source.regular bx).mp hVal
    obtain ⟨M, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing X
    rw [(hall M b deg hdeg q 0 (p : ℤ)).2]
    let Sidx := ((oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)) × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ)
    let emb : Fin M → effectiveNumericalCurveClasses X.structureMap × ℕ × Fin M × Sidx ×
        List (Fin M × Sidx) := fun a => (0, p, a, (q, 0), [])
    have hinj : Function.Injective emb := fun _ _ heq => congrArg (fun t => t.2.2.1) heq
    have hlead : ∀ t, ordinaryFourierSolutionRawTerm bulk ex.1 (fun _ => 1) b deg B cor
        P.source.primary P.source.regular q 0 (p : ℤ) t ≠ 0 → ∃ a, emb a = t := by
      rintro ⟨d, k, a, w, factors⟩ ht
      have hguard : ¬ (ex.1 d + ((w :: factors.map Prod.snd).map Prod.fst).sum ≠ q ∨
          ((w :: factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
          (k : ℤ) < (p : ℤ) ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (bulk j) ∧ 1 < (0 : (Fin N ×ₗ ℕ) →₀ ℕ) j)) := by
        intro hg
        apply ht
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        exact ite_eq_left hg
      push Not at hguard
      obtain ⟨hl, hm, hkz, -, -⟩ := hguard
      have hl' : ex.1 d + w.1 + (factors.map fun x => x.2.1).sum = q := by
        simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
          using hl
      have hm' : w.2 + (factors.map fun x => x.2.2).sum = 0 := by
        simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm
      have hw2 : w.2 = 0 := (add_eq_zero.mp hm').1
      have hfacm : ∀ y ∈ factors, y.2.2 = 0 := fun y hy =>
        List.sum_eq_zero_iff.mp (add_eq_zero.mp hm').2 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have hwC : w.1 ∈ CX := by
        by_contra hw
        apply ht
        have hvzero : P.source.regular w.1 w.2 = 0 := hvsupp w.1 w.2 hw
        have hvzero0 : P.source.regular w.1 0 = 0 := by
          rw [← hw2]; exact hvzero
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        split_ifs
        · rfl
        · simp [hw2, hvzero0]
      have hfacC : ∀ x ∈ factors, x.2.1 ∈ CX := by
        intro x hx
        by_contra hxC
        apply ht
        have hτx : P.source.primary x.2.1 x.2.2 = 0 := hτsupp x.2.1 x.2.2 hxC
        have hprod0 : (factors.map fun y => b.repr (P.source.primary y.2.1 y.2.2) y.1).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [hτx]⟩)
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        split_ifs
        · rfl
        · simp [hprod0]
      let Lfac := factors.map fun x => x.2.1
      have hLfacC : ∀ z ∈ Lfac, z ∈ CX := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact hfacC x hx
      have hl'' : ex.1 d + (w.1 :: Lfac).sum = q := by
        simpa [Lfac, List.sum_cons, add_assoc] using hl'
      have hconsC : ∀ z ∈ w.1 :: Lfac, z ∈ CX := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hwC
        · exact hLfacC z hz
      rcases unsplittable_sum_cases CX hC0 q hprim (ex.1 d) (hexC d) (w.1 :: Lfac) hconsC hl''
        with ⟨hdq, -⟩ | ⟨hd0, h0⟩
      · exfalso
        have hc := congrFun (congrArg Prod.snd hdq) 2
        rw [masterFourierNovikovExponents_fst_apply X I r hr codimension g d] at hc
        simp [q] at hc
      · have hd_eq : d = 0 := hex0 d hd0
        have h0' : w.1 + Lfac.sum = q := h0
        rcases unsplittable_sum_cases CX hC0 q hprim w.1 hwC Lfac hLfacC h0'
          with ⟨hwq, hLzero⟩ | ⟨hw0, hLsum⟩
        · have hfacl : ∀ y ∈ factors, y.2.1 = 0 := by
            intro y hy
            exact hLzero y.2.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)
          have hFnil : factors = [] := by
            by_contra hFne
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil factors hFne
            have hτy : P.source.primary y.2.1 y.2.2 = 0 := by
              rw [hfacl y hy, hfacm y hy, hτ0]
            apply ht
            have hprod0 : (factors.map fun x => b.repr (P.source.primary x.2.1 x.2.2) x.1).prod = 0 :=
              List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by simp [hτy]⟩)
            rw [ordinaryFourierSolutionRawTerm_def]
            dsimp only
            split_ifs
            · rfl
            · simp [hprod0]
          have hkp : k = p := by
            have hplek : p ≤ k := by exact_mod_cast hkz
            by_contra hkne
            obtain ⟨s, hs⟩ : ∃ s : ℕ, ((k : ℤ) - (p : ℤ)).toNat = s + 1 := ⟨k - p - 1, by omega⟩
            apply ht
            have hdp : d = 0 ∧
                (((factors.map Prod.fst : List (Fin M)) : Multiset (Fin M)).toFinsupp = 0) :=
              ⟨hd_eq, by simp [hFnil]⟩
            rw [ordinaryFourierSolutionRawTerm_def]
            dsimp only
            split_ifs
            · rfl
            · rw [hs]
              unfold genusZeroFundamentalSolution
              dsimp only
              rw [hd_eq, hFnil]
              simp
          refine ⟨a, ?_⟩
          rw [hd_eq, hkp, hFnil, show w = (q, (0 : (Fin N ×ₗ ℕ) →₀ ℕ)) from Prod.ext hwq hw2]
        · exfalso
          have hwzero : w = (0, (0 : (Fin N ×ₗ ℕ) →₀ ℕ)) := Prod.ext hw0 hw2
          have hcoeffzero : k = 0 := by
            by_contra hkne
            apply ht
            have hv1 : P.source.regular 0 0 = 1 := hv0
            have hcoeff0 : (P.source.regular w.1 w.2).coeff k = 0 := by
              rw [hwzero, hv1, Polynomial.coeff_one, if_neg hkne]
            rw [ordinaryFourierSolutionRawTerm_def]
            dsimp only
            split_ifs
            · rfl
            · simp [hcoeff0]
          have hplek : p ≤ k := by exact_mod_cast hkz
          have hp0 : p = 0 := by omega
          have hd_eq : d = 0 := hex0 d hd0
          by_cases hF : factors = []
          · have hL0 : Lfac.sum = 0 := by simp [Lfac, hF]
            exact hqne (hLsum.symm.trans hL0)
          · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil factors hF
            have hpowne : ((factors.map Prod.fst : List (Fin M)) : Multiset (Fin M)).toFinsupp ≠ 0 := by
              intro hz
              have hmlt : ((factors.map Prod.fst : List (Fin M)) : Multiset (Fin M)) = 0 :=
                Multiset.toFinsupp.injective (hz.trans (map_zero _).symm)
              have hfl : factors.map Prod.fst = [] := by simpa using hmlt
              have hfe : factors = [] := List.map_eq_nil_iff.mp hfl
              exact hF hfe
            apply ht
            rw [ordinaryFourierSolutionRawTerm_def]
            dsimp only
            split_ifs
            · rfl
            · rw [show ((k : ℤ) - (p : ℤ)).toNat = 0 by omega, hd_eq, hcoeffzero]
              simp
              rw [genusZeroFundamentalSolution_zero]
              have hpne : ¬((0 : effectiveNumericalCurveClasses X.structureMap) = 0 ∧
                  (((factors.map Prod.fst : List (Fin M)) : Multiset (Fin M)).toFinsupp = 0)) := by
                intro h; exact hpowne h.2
              rw [ite_eq_right hpne]
              simp
    have hsub : Function.support (ordinaryFourierSolutionRawTerm bulk ex.1 (fun _ => 1) b deg
        B cor P.source.primary P.source.regular q 0 (p : ℤ)) ⊆
        ↑(Finset.univ.image emb : Finset _) := by
      intro t ht
      obtain ⟨a, rfl⟩ := hlead t ht
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hterm : ∀ a : Fin M, ordinaryFourierSolutionRawTerm bulk ex.1 (fun _ => 1) b deg
        B cor P.source.primary P.source.regular q 0 (p : ℤ) (emb a) =
        (b.repr ((P.source.regular q 0).coeff p) a) • b a := by
      intro a
      have hguard : ¬ (ex.1 (0 : effectiveNumericalCurveClasses X.structureMap) +
            ((((q, 0) : Sidx) :: ([] : List (Fin M × Sidx)).map Prod.snd).map Prod.fst).sum ≠ q ∨
          ((((q, 0) : Sidx) :: ([] : List (Fin M × Sidx)).map Prod.snd).map Prod.snd).sum ≠ 0 ∨
          (p : ℤ) < (p : ℤ) ∨
          ¬ (([] : List (Fin M × Sidx)).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (bulk j) ∧ 1 < (0 : (Fin N ×ₗ ℕ) →₀ ℕ) j)) := by
        simp [hex00]
      dsimp only [emb]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right hguard]
      have hword : ((((q, 0) : Sidx) :: ([] : List (Fin M × Sidx)).map Prod.snd).flatMap
          fun x : Sidx => x.2.toMultiset.sort (· ≤ ·)) = [] := by simp
      have hsign : bulkKoszulSign bulk (([] : List (Fin N ×ₗ ℕ)).get) = 1 := by
        unfold bulkKoszulSign
        simp
      rw [hword, hsign]
      simp only [List.map_nil, Int.cast_one, one_mul, List.prod_nil, mul_one, sub_self,
        Int.toNat_zero, Multiset.coe_nil, map_zero]
      have : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor
          (b a) (decide (deg a % 2 = 1)) 0 0 0 = b a := by
        rw [genusZeroFundamentalSolution_zero]
        simp
      rw [this]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image emb) hsub, Finset.sum_image fun _ _ _ _ h => hinj h,
      Finset.sum_congr rfl fun a _ => hterm a]
    exact b.sum_repr ((P.source.regular q 0).coeff p)
  have hvq : P.source.regular q 0 = 0 := by
    apply Polynomial.ext
    intro n
    have hn := hpoly n
    rw [hbx_zero n] at hn
    exact hn.symm
  have hmain := ordinaryFourierSolutionValue_unsplittable X bulk ex.1 (fun _ => 1)
    P.source.primary P.source.regular bx hVal CX hC0 q hqne hprim hexC hex0 hex00 rfl
    (fun l hl => hτsupp l 0 hl) (fun l hl => hvsupp l 0 hl) hτ0 hv0 hvq
  exact hmain.symm.trans hbx_neg

end HodgeAtoms
