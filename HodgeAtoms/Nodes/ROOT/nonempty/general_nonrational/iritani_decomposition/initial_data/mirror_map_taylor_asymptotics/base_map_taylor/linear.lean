module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.frame_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Hironaka.Algebra.Local.PowerSeriesRegular

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- **The base mirror map to first order.** At zero curve class the derivative of the normalized
base map in the slice direction `c_β` is `κ_X(c_β) + O(𝔮⁻¹)`: its coefficient at `𝔮^(-k)` is zero
for `k < 0`, and for `k = 0` it is `φ_i` if `c_β` is the class of the member `φ_i` of the basis of
the cohomology of `X`, and zero for an exceptional class. -/
theorem baseMapTaylor_linear
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := masterTarget_continuousSMul g
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (β : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) (k : ℤ), k ≤ 0 →
          ((b.repr (slice.1 β).val).sum fun i p => p.sum fun n a =>
            a • P.source.primary ((-k) • qExponent N₁[X.over]) (Finsupp.single (toLex (i, n)) 1)) =
          if k = 0 then
            Sum.elim (fun i : Σ q, ιX q => DirectSum.of (fun q =>
              (Hℂ (TopCat.of (ComplexPoint X.over)) q : Type)) i.1 (bX i.1 i.2)) (fun _ => 0) β
          else 0 := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := masterTarget_continuousSMul g
  intro F A H
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) := linearOrderOfSTO WellOrderingRel
  intro J bulk slice b one degree hb hdeg P hP β k hk
  have hUX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)) :=
    hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  have hUZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])) :=
    hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  haveI : AlgebraicGeometry.IsIntegral Z[X.over,I].left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : ConnectedSpace Z[X.over,I].left := inferInstanceAs (ConnectedSpace I.subscheme)
  haveI : Smooth Z[X.over,I].hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProjective Z[X.over,I].hom := by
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
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI hfinX : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X.over bX
  haveI hfinZ : Finite (Σ q, ιZ q) := cohomologyBasisIndexFinite Z[X.over,I] bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rcases lt_or_eq_of_le hk with h0 | rfl
  · rw [ite_eq_right (by omega)]
    have hz (m) : P.source.primary ((-k) • qExponent N₁[X.over]) m = 0 := by
      refine (baseMapTaylor_child2 X I r hr codimension g h bX bZ hUX hUZ N
        { basis := b, degree := degree, homogeneous := hdeg } one hb P hP).1 _ _ ?_ ?_
      · rw [map_zsmul]
        have h1 : (blowupSubstitutionCoordinates N₁[X.over] 1).1 (qExponent N₁[X.over]) = 0 :=
          Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
        rw [h1, smul_zero]
      · rw [map_zsmul]
        show (-k) * ((1 : ℕ) * (-1 : ℤ)) < 0
        push_cast
        linarith
    refine Finset.sum_eq_zero fun i _ => (Polynomial.sum_def _ _).trans
      (Finset.sum_eq_zero fun n _ => ?_)
    rw [hz, smul_zero]
  · rw [ite_eq_left rfl]
    obtain ⟨zClass, hz⟩ := iritaniBlowupInitialClasses_exists X I r hr codimension g h bX bZ
      hUnitX hUnitZ
    obtain ⟨t₀, ⟨hsum, hlin, -⟩, -⟩ := baseMapTaylor X I r hr codimension g h bX bZ hUnitX hUnitZ N
      zClass hz b one degree hb hdeg P hP
    obtain ⟨ν, hν1, hν2⟩ := bulkSubstitution_linear (fun α => (slice.2.2.2 α).1) β
    have h1 := (((hsum 0 ν).trans (hν1 _ _)).symm.trans (hlin ν)).trans (hν2 _)
    refine ((finsum_polynomialFrame _ _).symm.trans h1).trans ?_
    have hs := finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ β
    have hK := baseKirwanImages X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    refine (congrArg _ hs).trans ?_
    cases β with
    | inl i =>
      refine (DirectSum.toModule_lof ℂ _ _).trans ?_
      exact congrArg (DirectSum.lof ℂ ℕ _ i.1) (hK.1 i.1 i.2)
    | inr i =>
      refine (DirectSum.toModule_lof ℂ _ _).trans ?_
      exact (congrArg (DirectSum.lof ℂ ℕ _ _) (hK.2 i.1 i.2.1 i.2.2)).trans (map_zero _)

end HodgeAtoms
