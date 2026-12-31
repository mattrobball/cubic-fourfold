module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.parameter_degree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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

/-- The base and center parameters obtained by inverse mirror substitution have no z
dependence and have the weight complementary to their row degree. -/
theorem finiteSlice_mirror_parameter_weights :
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
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    ∀ (columnDegree : K → ℕ),
      (∀ i : IX, columnDegree (.inl i) = i.1) →
      (∀ (j : Fin (r - 1)) (i : IZ), columnDegree (.inr ⟨i.1, (j, i.2)⟩) = 2 * j.val + i.1 + 2) →
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ i) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (τIndex : K ↪ {n : ℕ // 0 < n}),
            ∀ (dτ : {n : ℕ // 0 < n} → ℕ), (∀ i, dτ (τIndex i) = columnDegree i) →
              ∀ (wt : D →+ ℝ)
                (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
                  D _ (lat.1.2.2.2.comp D.subtype) wt dτ),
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
              ∀ (V : K → VSeries),
                (∀ i, NovikovSuperSubstitution parity energy T (V i) (generator i)) →
                    let EvenIndexτ := {n : {n : ℕ // 0 < n} // Even (dτ n)}
                    let OddIndexτ := {n : {n : ℕ // 0 < n} // Odd (dτ n)}
                    let Bulkτ := (EvenIndexτ →₀ ℕ) × Finset OddIndexτ
                    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
                      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
                    -- `y` has the coefficients of the series `u` (no `z`, exponents scaled by `stride`)
                    let hasSeries (u : VSeries) (y : Rτ) : Prop :=
                      ∀ (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
                        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
                        let n' := Finsupp.mapDomain τIndex n
                        coeffτ y β
                            (n'.subtypeDomain (fun j => Even (dτ j)),
                              n'.support.subtype (fun j => Odd (dτ j))) z k =
                          if z = 0 ∧ stride ∣ k then
                            ((u.coeff β).coeff n).coeff (k / stride) else 0
                    ∀ (uSeriesX : IX → VSeries) (uSeriesZ : Fin (r - 1) → IZ → VSeries)
                        (tX : IX → Rτ) (tZ : Fin (r - 1) → IZ → Rτ),
                        (∀ i, NovikovSuperSubstitution parity energy V (mirror.2.1 i)
                          (uSeriesX i)) →
                        (∀ j i, NovikovSuperSubstitution parity energy V (mirror.2.2 j i)
                          (uSeriesZ j i)) →
                        (∀ i, tX i ∈ Aτ ∧ hasSeries (uSeriesX i) (tX i)) →
                        (∀ j i, tZ j i ∈ Aτ ∧ hasSeries (uSeriesZ j i) (tZ j i)) →
                        let graded (t : Rτ) (q : ℕ) := ∀ β ν z k, coeffτ t β ν z k ≠ 0 →
                          z = 0 ∧ lat.1.2.2.2 β.val + k * du +
                            (CountableSuperPolynomialAlgebra.monomialBidegree dτ ν).1 =
                              2 - (q : ℤ)
                        (∀ i, graded (tX i) i.1) ∧ ∀ j i, graded (tZ j i) i.1 := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk lat D s stride du laur IX IZ K Xt HT columnDegree hcl hcr
    parity b one degree hb1 hbdeg P hP bXt hbXt ω τIndex dτ hdτ wt dataτ Rτ Aτ
    energy VSeries mirror T generator V hTV EvenIndexτ OddIndexτ Bulkτ coeffτ hasSeries
    uX uZ tX tZ hx hz htx htz graded
  obtain ⟨_, hbase, hcenter⟩ := finiteSliceNormalizedSeries_homogeneous X I r hr codimension
    g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain ⟨_, V', _, huniq, _, _, _, hsub⟩ := finiteSliceNormalizedSeries_blowup_inverse
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  have heq : V = V' := huniq V hTV
  subst V'
  let sliceDeg : K → ℤ := Sum.elim (fun i => (i.1 : ℤ))
    (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hs : (fun j => (columnDegree j : ℤ)) = sliceDeg := by
    funext j
    rcases j with i | ⟨q, j, i⟩
    · exact congrArg Nat.cast (hcl i)
    · have he : columnDegree (.inr ⟨q, j, i⟩) = 2 * j.val + q + 2 := hcr j ⟨q, i⟩
      change (columnDegree _ : ℤ) = (q : ℤ) + 2 * (j.val : ℤ) + 2
      rw [he]
      push_cast
      ring
  have transfer (u : VSeries) (t : Rτ) (q : ℕ) (ht : t ∈ Aτ ∧ hasSeries u t)
      (hw : ∀ (β : D) (n : K →₀ ℕ) (k : ℤ),
        lat.1.2.2.2 β.val - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - sliceDeg j)) ≠
          2 - (q : ℤ) → ((u.coeff β).coeff n).coeff k = 0) : graded t q := by
    refine finiteSlice_parameter_degree laur dataτ hdτ (du_mul_stride r hr) (2 - (q : ℤ))
      (fun β n k => ((u.coeff β).coeff n).coeff k) ?_ t ht.1 ht.2
    intro β n k
    simp only [← hs] at hw
    exact hw β n k
  exact ⟨fun i => transfer _ _ _ (htx i) (hsub _ _ _ (hbase i) (hx i)),
    fun j i => transfer _ _ _ (htz j i) (hsub _ _ _ (hcenter j i) (hz j i))⟩

end HodgeAtoms
