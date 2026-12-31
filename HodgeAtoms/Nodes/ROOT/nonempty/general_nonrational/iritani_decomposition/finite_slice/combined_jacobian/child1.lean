module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.linear
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.base_linear
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.center_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.Order.Sum.Lattice

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The coordinates of a basis class of a graded vector space with homogeneous bases. -/
private theorem gradedBasis_repr_of {G : ℕ → Type} [∀ q, AddCommGroup (G q)]
    [∀ q, Module ℂ (G q)] {κ : ℕ → Type} (b : ∀ q, Module.Basis (κ q) ℂ (G q))
    (i' i : Σ q, κ q) {inst : Decidable (i' = i)} :
    (b i'.1).repr ((DirectSum.of G i.1 (b i.1 i.2)) i'.1) i'.2 = if i' = i then 1 else 0 := by
  obtain ⟨q', x'⟩ := i'
  obtain ⟨q, x⟩ := i
  by_cases hq : q' = q
  · subst hq
    refine (congrArg (fun y => (b q').repr y x') (DirectSum.of_eq_same _ _)).trans ?_
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl]
      exact (congrArg (fun f => f x') ((b q').repr_self x')).trans Finsupp.single_eq_same
    · rw [ite_eq_right fun h => hx (by cases h; rfl)]
      exact (congrArg (fun f => f x') ((b q').repr_self x)).trans (Finsupp.single_eq_of_ne hx)
  · rw [ite_eq_right fun h => hq (congrArg Sigma.fst h)]
    refine (congrArg (fun y => (b q').repr y x') (DirectSum.of_eq_of_ne _ _ _ hq)).trans ?_
    exact congrArg (fun f => f x') (map_zero (b q').repr)

/-- A class of degree `q` has zero coordinates in the other degrees. -/
private theorem gradedBasis_repr_of_ne {G : ℕ → Type} [∀ q, AddCommGroup (G q)]
    [∀ q, Module ℂ (G q)] {κ : ℕ → Type} (b : ∀ q, Module.Basis (κ q) ℂ (G q))
    (i' : Σ q, κ q) {q : ℕ} (x : G q) (h : i'.1 ≠ q) :
    (b i'.1).repr ((DirectSum.of G q x) i'.1) i'.2 = 0 :=
  (congrArg (fun y => (b i'.1).repr y i'.2) (DirectSum.of_eq_of_ne _ _ _ h)).trans
    (congrArg (fun f => f i'.2) (map_zero (b i'.1).repr))

/-- The coordinates of a multiple of a basis class of a graded vector space. -/
private theorem gradedBasis_repr_smul_of {G : ℕ → Type} [∀ q, AddCommGroup (G q)]
    [∀ q, Module ℂ (G q)] {κ : ℕ → Type} (b : ∀ q, Module.Basis (κ q) ℂ (G q))
    (i' i : Σ q, κ q) (c : ℂ) {inst : Decidable (i' = i)} :
    (b i'.1).repr ((c • DirectSum.of G i.1 (b i.1 i.2)) i'.1) i'.2 =
      c * if i' = i then 1 else 0 := by
  refine (congrArg (fun y => (b i'.1).repr y i'.2) (DirectSum.smul_apply _ _ _)).trans ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (c * ·) (gradedBasis_repr_of b i' i)

/-- The Jacobian columns of the composed normalized mirror maps
`(τ, ς₀, …, ς_{r-2})` at `Q_W = τ̃ = 0`, for the actual blowup datum
`X, Z, r, W` of `master_data` with `r ≥ 2`.

The normalized series are the sealed `finiteSliceNormalizedSeries` of the
geometric parameter `P` (`GeometricFourierUnitFactorization … P`): its first
component is `T`, the second `t`, the third `η_j`, with coefficients in the
common root `w = 𝔮^(-1/(r-1))` (Laurent exponent `k`), Novikov exponent `d`
(`d = 0` is `Q_W = 0`) and coordinate multi-index `n`.  The blowup basis
`bXt` is the Kirwan basis `κ_X̃(c_α)` (`finiteSliceKirwanClasses`), so the
`τ̃` coordinates dual to `κ_X̃(c_α)` are indexed by the same
`K = (Σ q, ιX q) ⊕ (Σ q, Fin (r-1) × ιZ q)` as the `ϑ` coordinates dual to
`c_α`.  `V` is the formal inverse of `T` by `NovikovSuperSubstitution` in
both directions against the coordinate series, `τc`/`ςc` are the composed
series `t(V(τ̃))` and `η_j(V(τ̃))` by the same substitution, and a Jacobian
entry is the coefficient at `d = 0`, `n = single α 1`, Laurent exponent
`k`.  The four clauses are exactly the node's entries: for `c_i`, top
`φ_X,i + O(𝔮⁻¹)` (`k < r-1`, leading `k = 0`) and center-`j`
`ι*φ_X,i + O(𝔮^(-1/(r-1)))` (`k < 1`, leading `k = 0`, in degree `i.1`, and
`0` in other degrees); for `c_{l,m}`, top `O(𝔮⁻¹)` and center-`j`
`(-1)^l λ_j^(l+1) (φ_Z,m + O(𝔮^(-1/(r-1))))` with
`λ_j = lambdaPhase r j * w^(-1)`, so the leading coefficient is at
`k = -(l+1)` with scalar `(-1)^l * lambdaPhase r j^(l+1)`, and every
`k < -l` is `0` except that leading coefficient. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.combined_jacobian.child1"]
theorem iritaniFiniteSliceCombinedJacobianChild1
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
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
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
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
          (OrdinaryCohomologyRing
            (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)),
          (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
            hUnitX hUnitZ α) →
          ∀ (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp),
            let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
            let D := lattice.2.1.1
            let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
              (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
            let parity : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2 :=
              Sum.elim (fun i => i.1) (fun i => i.1)
            let R := TauCeti.NovikovSeries
              (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
            let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b one degree hb1 hbdeg P hP bXt ω
            ∀ (V : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → R),
              (∀ α, NovikovSuperSubstitution parity energy V (maps.1 α)
                (TauCeti.NovikovSeries.single 0
                  (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α))) →
              (∀ α, NovikovSuperSubstitution parity energy (fun β => maps.1 β) (V α)
                (TauCeti.NovikovSeries.single 0
                  (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α))) →
              ∀ (τc : (Σ q, ιX q) → R) (ςc : Fin (r - 1) → (Σ q, ιZ q) → R),
                (∀ i, NovikovSuperSubstitution parity energy V (maps.2.1 i) (τc i)) →
                (∀ j m, NovikovSuperSubstitution parity energy V (maps.2.2 j m) (ςc j m)) →
                (∀ (i' i : Σ q, ιX q) (k : ℤ), k < ((r - 1 : ℕ) : ℤ) →
                  (((τc i').coeff 0).coeff (Finsupp.single (Sum.inl i) 1)).coeff k =
                    if k = 0 then (if i' = i then (1 : ℂ) else 0) else 0) ∧
                (∀ (j : Fin (r - 1)) (i : Σ q, ιX q) (m' : ιZ i.1) (k : ℤ), k < 1 →
                  (((ςc j ⟨i.1, m'⟩).coeff 0).coeff (Finsupp.single (Sum.inl i) 1)).coeff k =
                    if k = 0 then
                      (bZ i.1).repr
                        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                          (M := ModuleCat.of ℂ ℂ)
                          (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl :
                            Z[X.over,I] ⟶ X.over))) i.1).hom (bX i.1 i.2)) m'
                    else 0) ∧
                (∀ (j : Fin (r - 1)) (m' : Σ q, ιZ q) (i : Σ q, ιX q) (k : ℤ),
                  m'.1 ≠ i.1 → k < 1 →
                  (((ςc j m').coeff 0).coeff (Finsupp.single (Sum.inl i) 1)).coeff k = 0) ∧
                (∀ (i' : Σ q, ιX q) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q) (k : ℤ),
                  k < ((r - 1 : ℕ) : ℤ) →
                  (((τc i').coeff 0).coeff
                    (Finsupp.single (Sum.inr ⟨q, l, m⟩) 1)).coeff k = 0) ∧
                (∀ (j : Fin (r - 1)) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q)
                  (m' : Σ q, ιZ q) (k : ℤ), k < -(l.val : ℤ) →
                  (((ςc j m').coeff 0).coeff
                    (Finsupp.single (Sum.inr ⟨q, l, m⟩) 1)).coeff k =
                    if k = -((l.val : ℤ) + 1) then
                      (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1) *
                        (if m' = ⟨q, m⟩ then (1 : ℂ) else 0)
                    else 0) := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk b one degree hb1 hbdeg P hP bXt hbXt ω lattice D energy parity R maps V hV1 hV2
    τc ςc hτ hς
  obtain ⟨-, V0, -, huniq, hV0, -⟩ := finiteSliceNormalizedSeries_blowup_inverse
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain rfl : V = V0 := huniq V hV2
  have hT := (finiteSliceNormalizedSeries_blowup_initial
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω).2
  have hen := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
  have hlin {f out : R} (h1 : NovikovSuperSubstitution parity energy V f out)
      (β : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) :
      (out.coeff 0).coeff (Finsupp.single β 1) = (f.coeff 0).coeff (Finsupp.single β 1) :=
    novikovSuperSubstitution_linear_of_identity hen hV0
      (fun α β hαβ => (hT α β).trans (ite_eq_right hαβ))
      (fun α => (hT α α).trans (ite_eq_left rfl)) hV1 h1 β
  have hbase (i' : Σ q, ιX q) (β : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) (k : ℤ)
      (hk : k < ((r - 1 : ℕ) : ℤ)) :
      (((τc i').coeff 0).coeff (Finsupp.single β 1)).coeff k = if k = 0 then
        (bX i'.1).repr ((Sum.elim (fun i : Σ q, ιX q => DirectSum.of (fun q =>
              (Hℂ (TopCat.of (ComplexPoint X.over)) q : Type)) i.1 (bX i.1 i.2))
            (fun _ => 0) β) i'.1) i'.2 else 0 :=
    (congrArg (fun x : LaurentSeries ℂ => x.coeff k) (hlin (hτ i') β)).trans
      (finiteSliceNormalizedSeries_base_linear X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt hbXt ω i' β k hk)
  have hcenter (j : Fin (r - 1)) (m : Σ q, ιZ q)
      (β : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) (k : ℤ) :
      (((ςc j m).coeff 0).coeff (Finsupp.single β 1)).coeff k =
        (bZ m.1).repr ((centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP j β k) m.1) m.2 :=
    (congrArg (fun x : LaurentSeries ℂ => x.coeff k) (hlin (hς j m) β)).trans
      (finiteSliceNormalizedSeries_center_linear X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt hbXt ω j m β k)
  have hJ := centerMapJacobian X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP
  have hzero (m : Σ q, ιZ q) (x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)
      (hx : x = 0) : (bZ m.1).repr (x m.1) m.2 = 0 := by
    rw [hx]
    exact congrArg (fun f => f m.2) (map_zero (bZ m.1).repr)
  refine ⟨fun i' i k hk => ?_, fun j i m' k hk => ?_, fun j m' i k hm hk => ?_,
    fun i' q l m k hk => ?_, fun j q l m m' k hk => ?_⟩
  · rw [hbase i' (Sum.inl i) k hk]
    refine congrArg (fun x : ℂ => if k = 0 then x else 0) ?_
    exact gradedBasis_repr_of bX i' i
  · rw [hcenter]
    obtain ⟨h1, h2⟩ := (hJ j (Sum.inl i)).2.1 i rfl
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl, h2]
      exact congrArg (fun x => (bZ i.1).repr x m') (DirectSum.of_eq_same _ _)
    · rw [ite_eq_right hk0]
      exact hzero _ _ (h1 k (by omega))
  · rw [hcenter]
    obtain ⟨h1, h2⟩ := (hJ j (Sum.inl i)).2.1 i rfl
    by_cases hk0 : k = 0
    · subst hk0
      rw [h2]
      exact gradedBasis_repr_of_ne bZ m' _ hm
    · exact hzero _ _ (h1 k (by omega))
  · rw [hbase i' _ k hk]
    refine ite_eq_right_iff.mpr fun _ => ?_
    exact congrArg (fun f => f i'.2) (map_zero (bX i'.1).repr)
  · rw [hcenter]
    obtain ⟨h1, h2⟩ := (hJ j (Sum.inr ⟨q, l, m⟩)).2.2 q l m rfl
    by_cases hk0 : k = -((l.val : ℤ) + 1)
    · subst hk0
      rw [ite_eq_left rfl, h2]
      exact gradedBasis_repr_smul_of bZ m' ⟨q, m⟩ _
    · rw [ite_eq_right hk0]
      exact hzero _ _ (h1 k (by omega))

end HodgeAtoms
