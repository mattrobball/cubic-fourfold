module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.bulk_generator_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child2_kappa_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.frame_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.source_primary_class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_product_coeff_bound
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Mathlib.RingTheory.PowerSeries.Ideal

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

/-- With the same actual data and `t₀` from `baseMapTaylor_child1`, the coefficient of
`𝔮⁰` in `t₀(ϑ)` equals `κ_X(ϑ)`, where `κ_X` is the native restriction map
`kirwanMapX` applied to the finite-slice coordinate series `ϑ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child2"]
theorem baseMapTaylor_child2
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
    let F := ComplexPoint (masterEquivariantTarget X I).over
    let H := BorelCohomologyRing F ℂ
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
    let kappaTotal : H →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ k).comp (kirwanMapX g k).hom
    let kappaAlpha : Index → HX := fun α => kappaTotal (slice.1 α).1
    let kappaSeries : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg) :=
      (∑ᶠ α : EvenIdx, kappaAlpha α.val ⊗ₜ[ℂ]
        ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) +
      (∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
        ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))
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
          IsBaseMapTaylorSpecialization X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P t₀ ∧
          (∀ (e : EvenIdx →₀ ℕ),
            superPolySeriesCoeffMap ℂ HX wSlice 0 e t₀ =
              superPolySeriesCoeffMap ℂ HX wSlice 0 e kappaSeries) := by
  dsimp only
  intro frame one hframe P hP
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
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  let F := ComplexPoint (masterEquivariantTarget X I).over
  let H := BorelCohomologyRing F ℂ
  let kappaTotal : H →ₗ[ℂ] HX :=
    DirectSum.toModule ℂ ℕ _ fun k =>
      (DirectSum.lof ℂ ℕ _ k).comp (kirwanMapX g k).hom
  let kappaAlpha : Index → HX := fun α => kappaTotal (slice.1 α).1
  let kappaSeries : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg) :=
    (∑ᶠ α : EvenIdx, kappaAlpha α.val ⊗ₜ[ℂ]
      ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) +
    (∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
      ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))
  -- The three finiteness/vanishing components and the specialized series from `child1`.
  obtain ⟨hA, hB, hC, t₀, ht0spec, htuniq⟩ := baseMapTaylor_child1 X I r hr codimension g h
    bX bZ hUnitX hUnitZ N frame one hframe P hP
  -- The coefficient identity at `𝔮⁰`: Iritani, Quantum cohomology of blowups,
  -- arXiv:2307.13555v3, Lemma 5.15, second line of (5.31). At exponent zero the source
  -- parameter is linear in the bulk variables, with coefficients the Kirwan images of the frame.
  letI : IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (IsIntegral I.subscheme)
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
  haveI : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X.over bX
  haveI : Finite (Σ q, ιZ q) :=
    cohomologyBasisIndexFinite (Over.mk (I.subschemeι ≫ X.over.hom)) bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : Finite Index := inferInstance
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  haveI : IsScalarTower ℂ (Polynomial ℂ) H :=
    IsScalarTower.of_algebraMap_smul fun s x => by
      change Polynomial.aeval (borelLambda F ℂ) (Polynomial.C s) * x = _
      rw [Polynomial.aeval_C, ← Algebra.smul_def]
  let b : Module.Basis (Fin N) (Polynomial ℂ) H := frame.basis
  obtain ⟨hp1, hp0⟩ := masterFourierSource_primary_class_zero X I r hr codimension g h bX bZ
    hUnitX hUnitZ frame one hframe P hP
  have hE : ∀ e : EvenIdx →₀ ℕ,
      (∑ᶠ m : J →₀ ℕ,
        baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 0 e m) =
        superPolySeriesCoeffMap ℂ HX wSlice 0 e kappaSeries := by
    intro e
    have h0 : -((0 : ℕ) : ℤ) • qExponent N₁[X.over] = 0 := by simp
    have hterm (m : J →₀ ℕ) :
        baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 0 e m =
          P.source.primary 0 m ⊗ₜ[ℂ] superEvenCoeffMap ℂ wSlice e
            (((m.toMultiset.sort (· ≤ ·)).map fun j : J =>
              ∑ᶠ α : Index, ((b.repr (slice.1 α).val j.1).coeff j.2) •
                bulkGenerator ℂ wSlice α).prod) := by
      refine (baseMapTaylorSpecTerm_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P
        0 e m).trans ?_
      rw [h0]
      exact congrArg (fun z => P.source.primary 0 m ⊗ₜ[ℂ] z) (superEvenCoeffMap_apply _ _ _).symm
    have hoff : ∀ m ∉ Set.range (fun a : J => (Finsupp.single a 1 : J →₀ ℕ)),
        baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 0 e m =
          0 := fun m hm => by
      rw [hterm m, hp0 m fun a ha => hm ⟨a, ha.symm⟩, TensorProduct.zero_tmul]
    have hsingle (a : J) :
        baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P 0 e
            (Finsupp.single a 1) =
          kappaTotal ((Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1) ⊗ₜ[ℂ]
            superEvenCoeffMap ℂ wSlice e
              (∑ᶠ α : Index, ((b.repr (slice.1 α).val a.1).coeff a.2) •
                bulkGenerator ℂ wSlice α) := by
      rw [hterm, Finsupp.toMultiset_single, one_smul, Multiset.sort_singleton,
        List.map_singleton, List.prod_singleton]
      exact congrArg (fun z => z ⊗ₜ[ℂ] _) (hp1 a)
    refine (TauCeti.finsum_comp_eq_of_injective
      (Finsupp.single_left_injective one_ne_zero) _ hoff).symm.trans ?_
    refine (finsum_congr hsingle).trans ?_
    refine (finsum_polynomialFrame_tmul b kappaTotal (superEvenCoeffMap ℂ wSlice e)
      (fun α => (slice.1 α).val) (bulkGenerator ℂ wSlice)).trans ?_
    refine Eq.trans ?_ (superPolySeriesCoeffMap_zero_kappaSeries X I r hr codimension g h bX bZ
      hUnitX hUnitZ N e).symm
    refine (finsum_tmul_superEvenCoeffMap_bulkGenerator wSlice kappaAlpha e).trans ?_
    refine congrArg₂ (· + ·) rfl (finsum_congr fun α => ?_)
    by_cases hα : e = Finsupp.single α 1
    · exact (ite_eq_left hα).trans (ite_eq_left hα).symm
    · exact (ite_eq_right hα).trans (ite_eq_right hα).symm
  have ht0 := (isBaseMapTaylorSpecialization_iff X I r hr codimension g h bX bZ hUnitX
    hUnitZ N frame P t₀).mp ht0spec
  refine ⟨hA, hB, hC, t₀, ⟨ht0spec, ?_⟩, ?_⟩
  · intro e
    rw [ht0 0 e]
    exact hE e
  · intro y hy
    exact htuniq y hy.1

end HodgeAtoms
