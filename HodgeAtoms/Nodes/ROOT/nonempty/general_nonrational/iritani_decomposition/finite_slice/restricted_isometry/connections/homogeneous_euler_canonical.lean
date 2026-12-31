module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler_direction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler_pair_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.parameter_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.pullback_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_rows
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target.dimensions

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

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback coneBulkCoefficient
/-- Rewrite the coefficient family in a sum of pure tensors. -/
private theorem finiteSlice_tensor_sum_congr {M H A : Type} [Fintype M] [AddCommGroup H]
    [Module ℂ H] [Ring A] [Algebra ℂ A] (v : M → H) {c c' : M → A} {y : H ⊗[ℂ] A} (hc : c = c')
    (h : ∑ l, v l ⊗ₜ[ℂ] c l = y) : ∑ l, v l ⊗ₜ[ℂ] c' l = y := by
  subst hc
  exact h

/-- Homogeneous parameters and columns give the Euler formulas independently of how
the mirror series were produced. -/
theorem finiteSlice_homogeneousEuler_canonical :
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
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    {K : Type} [Fintype K] [Nonempty K],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    ∀ (columnDegree : K → ℕ) (bXt : Module.Basis K ℂ HT),
      (∀ k, ∃ a, bXt k = DirectSum.of _ (columnDegree k) a) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (τIndex : K ↪ {n : ℕ // 0 < n}),
            ∀ (dτ : {n : ℕ // 0 < n} → ℕ), (∀ i, dτ (τIndex i) = columnDegree i) →
              let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
              let dataτ := target.2.2.2
              let Rτ := coneBulkCompletedAlgebra dataτ
              let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
                let laurentDegree (β : D) (k : ℤ) := lat.1.2.2.2 β.val + k * du
                    let targetGenerators := laurentConeBulkGenerators du laur target.1
                      target.2.1 target.2.2.1 dτ dataτ
                    let EvenIndexτ := {n : {n : ℕ // 0 < n} // Even (dτ n)}
                    let OddIndexτ := {n : {n : ℕ // 0 < n} // Odd (dτ n)}
                    let Bulkτ := (EvenIndexτ →₀ ℕ) × Finset OddIndexτ
                    -- the degree of a monomial in the coordinates `b_n` of degree `2 - dτ n`
                    let weightτ (ν : Bulkτ) : ℤ :=
                      ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) +
                        ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))
                    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
                      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
                    let graded (t : Rτ) (q : ℕ) := ∀ β ν z k, coeffτ t β ν z k ≠ 0 →
                      z = 0 ∧ lat.1.2.2.2 β.val + k * du +
                        (CountableSuperPolynomialAlgebra.monomialBidegree dτ ν).1 =
                          2 - (q : ℤ)
                    ∀ (base : IX → K → Rτ) (center : Fin (r - 1) → IZ → K → Rτ),
                      (∀ i k, base i k ∈ Aτ) → (∀ j i k, center j i k ∈ Aτ) →
                      ((∀ (inp : K) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) (i : IX),
                        coeffτ (base i inp) β ν z k ≠ 0 →
                        laurentDegree β k +
                            weightτ ν +
                            2 * (z : ℤ) + (i.1 : ℤ) = (columnDegree inp : ℤ)) ∧
                      ∀ (inp : K) (j : Fin (r - 1)) (β : D) (ν : Bulkτ) (z : ℕ)
                        (k : ℤ) (i : IZ),
                        coeffτ (center j i inp)
                            β ν z k ≠ 0 →
                        laurentDegree β k +
                            weightτ ν +
                            2 * (z : ℤ) + (i.1 : ℤ) =
                          (columnDegree inp : ℤ) - (r : ℤ)) →
                      ∀ [TopologicalSpace Rτ]
                        (opsτ : LaurentConeBulkOperators Rτ D dτ targetGenerators.1
                          targetGenerators.2.1 targetGenerators.2.2.1 targetGenerators.2.2.2)
                        (tX : IX → Rτ) (tZ : Fin (r - 1) → IZ → Rτ),
                        (∀ i, tX i ∈ Aτ ∧ graded (tX i) i.1) →
                        (∀ j i, tZ j i ∈ Aτ ∧ graded (tZ j i) i.1) →
                        finiteSlicePresentedAlong (fun _ _ e => (eqToIso e).toAlgEquiv)
                          finiteSliceEulerColumns
                          X I r hr codimension g h bX bZ
                          τIndex dτ ω bXt Rτ targetGenerators.1 targetGenerators.2.1
                          targetGenerators.2.2.1 targetGenerators.2.2.2 opsτ
                          base center tX tZ := by
  intro X I intI smI r hr codimension g h ιX ιZ bX bZ ftX ftZ K ftK neK
    lat D du laur IX IZ Xt HT columnDegree bXt hbXt ω τIndex dτ hdτ
  intro target dataτ Rτ Aτ laurentDegree targetGenerators EvenIndexτ OddIndexτ Bulkτ weightτ
    coeffτ graded base center hmX hmZ hd top opsτ tX tZ htX htZ
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  let Qτ : D → Rτ := targetGenerators.2.2.1
  with_reducible_and_instances
    refine (@finiteSlicePresentedAlong_iff (fun A B : AlgCat.{0} ℂ => A = B)
      (fun _ _ e => (eqToIso e).toAlgEquiv) finiteSliceEulerColumns X I intI smI r hr codimension
      g h ιX ιZ bX bZ ftX ftZ K ftK τIndex dτ ω bXt Rτ top targetGenerators.1
      targetGenerators.2.1 Qτ targetGenerators.2.2.2 opsτ base center tX tZ).mpr ?_
  intro NX Λ lat' D' IX' IZ' Xt' cn Ξ basisX basisZ basisT g₀ hg lat₀
    ℓX hℓX hiX ℓXt hℓXt hiXt A gr igr isc par ipar Fil AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdX LT φT eT hφT hunitT jT hjT hdT
    AZ hAZ LZ φZ eZ hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hbgrade
    pT pX pZ m w4 χ wgt hε hz ha hQ hb hB hD hp hrfl hE hpt hpx hpz pull
  let ε : A ≃ₐ[ℂ] Rτ := (eqToIso m).toAlgEquiv
  let _ : TopologicalSpace A := τA
  have dim := masterBlowup_dimensions X I r hr codimension
  have hdir := finiteSlice_euler_direction X I r hr codimension g h g₀ hg
  obtain ⟨ξ, hx, ht, hz', hχ, hw⟩ := hdir
  obtain ⟨-, hQW, -, -, hdegW⟩ := equivariantCurveLattice_independent X I r hr codimension g₀ g
  have hw' : w4.2.2 ξ = (du : ℂ) / 2 := hw
  have hχ₀ : ∀ c, w4.2.1 ξ c = (lat₀.1.2.2.2 c.val : ℂ) / 2 := by
    intro c
    have h21 : w4.2.1 ξ c = w4.1 ξ c.val := by
      rw [(divisorChild4Weights_chi_w X I r hr codimension g₀ g ξ).1,
        divisorChild4Weights_fst X I r hr codimension g₀ g ξ]
      rfl
    rw [h21, hdegW]
    exact hχ ⟨c.val, hQW ▸ c.2⟩
  obtain ⟨hcentral, hpar, hent⟩ := finiteSlice_presented_rows g hpres ops (w4.2.1 ξ) (w4.2.2 ξ)
    hw' hχ₀ τIndex m
  have hsrc := finiteSlice_source_scalar ops (w4.2.1 ξ) (w4.2.2 ξ) τIndex columnDegree hdτ
  have prX := fun i : IX => hpar i.1 (tX i) (htX i).1 (htX i).2
  have prZ := fun (j : Fin (r - 1)) (i : IZ) => hpar i.1 (tZ j i) (htZ j i).1 (htZ j i).2
  have matX : ∀ (k : K) (i : IX),
      ops.zEuler (ε.symm (base i k)) +
          ops.curveDerivation (w4.2.1 ξ) (w4.2.2 ξ) (ε.symm (base i k)) +
          ∑ j, (1 - (dτ (τIndex j) : ℂ) / 2) •
            (b (τIndex j) * ops.bulkDerivative (τIndex j) (ε.symm (base i k))) =
        (((columnDegree k : ℂ) - (i.1 : ℂ)) / 2) • ε.symm (base i k) := by
    intro k i
    have e := hent (columnDegree k : ℤ) i.1 (base i k) (hmX i k)
      (fun β ν p n hn => hd.1 k β ν p n i hn)
    rwa [Int.cast_natCast] at e
  have matZ : ∀ (j : Fin (r - 1)) (k : K) (i : IZ),
      ops.zEuler (ε.symm (center j i k)) +
          ops.curveDerivation (w4.2.1 ξ) (w4.2.2 ξ) (ε.symm (center j i k)) +
          ∑ j', (1 - (dτ (τIndex j') : ℂ) / 2) •
            (b (τIndex j') * ops.bulkDerivative (τIndex j') (ε.symm (center j i k))) =
        (((columnDegree k : ℂ) - (r : ℂ) - (i.1 : ℂ)) / 2) • ε.symm (center j i k) := by
    intro j k i
    have e := hent ((columnDegree k : ℤ) - (r : ℤ)) i.1 (center j i k) (hmZ j i k)
      (fun β ν p n hn => hd.2 k j β ν p n i hn)
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at e
  let equiv := DFinsupp.mapRange.linearEquiv
    (fun q => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).symm.toLinearEquiv)
  let β := bXt.map equiv
  have hβ : ∀ k, β k = basisT k := fun _ => rfl
  have hbt : ∀ k, ∃ v, basisT k = DirectSum.of _ (columnDegree k) v := by
    intro k
    obtain ⟨v, hv⟩ := hbXt k
    refine ⟨(cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) _).inv.hom v, ?_⟩
    dsimp only [basisT]
    rw [hv]
    exact DFinsupp.mapRange_single
  let _ : ModObj (Ttor).X W[X.over,I] := g.action
  let _ : MulAction (𝟙_ (Over Base) ⟶ (Ttor).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let _ : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let Z := cn.1
  let N := cn.2.2.2.2.2.2.1
  let κX (ξ : Ξ) : Hℂ[X] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapX g 2) ξ))
  let κXt (ξ : Ξ) : Hℂ[Xt] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapXTilde h 2) ξ))
  let dZ := TopologicalSpace.dim Z.over.left
  let _ : SmoothOfRelativeDimension dZ Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  let _ : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρ := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over dZ r N)
  let iZ : Z.over ⟶ W[X.over,I] := cn.2.1.hom ≫ g.centerComponent
  let hfix (t : ℂˣ) (z : ComplexPoint Z.over) :
      t • Point.map iZ z = Point.map iZ z :=
    (masterFixedInclusion_equivariant g (cn.2.1.hom ≫ coprod.inr) (iF := iZ)
      (by simp only [iZ, Category.assoc, coprod.inr_desc]) t z).symm
  let κH := kappaZ Z.over W[X.over,I] iZ hfix ρ r hr
  let κZ (ξ : Ξ) : Hℂ[Z] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
      (ConcreteCategory.hom κH ξ))
  let q := fun k => (columnDegree k : ℂ)
  let qZ := fun k => (columnDegree k : ℂ) - r
  have dt : TopologicalSpace.dim Xt.over.left = TopologicalSpace.dim X.over.left := dim.2.1
  have dz : TopologicalSpace.dim Z.over.left + r = TopologicalSpace.dim X.over.left := dim.2.2
  have htx : ∀ k, q k - TopologicalSpace.dim Xt.over.left =
      q k - TopologicalSpace.dim X.over.left := by
    intro k
    rw [dt]
  have htz : ∀ k, q k - TopologicalSpace.dim Xt.over.left =
      qZ k - TopologicalSpace.dim Z.over.left := by
    intro k
    dsimp only [q, qZ]
    rw [dt, ← dz, Nat.cast_add, add_comm (TopologicalSpace.dim Z.over.left : ℂ), sub_add_eq_sub_sub]
  with_reducible_and_instances
    have pull_eq := admissibleParameterPullback_operators_of_eq X cn.1 I cn.2.1 r hr
      codimension g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ g gr par Fil h
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdX LT φT eT hφT hunitT jT hjT hdT
      AZ hAZ LZ φZ eZ hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hbgrade
      κX κXt κZ w4.2.1 w4.2.2 rfl rfl rfl
      (funext fun u => (divisorChild4Weights_chi_w X I r hr codimension g₀ g u).1)
      (funext fun u => (divisorChild4Weights_chi_w X I r hr codimension g₀ g u).2)
      pull rfl
    have oT := pull_eq.2.1 pT
    have oX := pull_eq.1 pX
    have oZ := fun j => pull_eq.2.2 (pZ j)
    have hpt' := finiteSlice_tensor_sum_congr (quantumPoincareBasis Xt φT).1
      (ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
        ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil _ pT) hpt
    have hpx' := finiteSlice_tensor_sum_congr (quantumPoincareBasis X φX).1
      (ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
        ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil _ pX) hpx
    have hpz' := fun j => finiteSlice_tensor_sum_congr (quantumPoincareBasis cn.1 φZ).1
      (ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
        ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil _ (pZ j)) (hpz j)
    have eT' := finiteSlice_parameter_euler X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
      ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil pT ops
      κXt w4.2.1 w4.2.2 ξ τIndex (fun k => (columnDegree k : ℂ)) hcentral ht
      basisT columnDegree hbt (fun k => b (τIndex k)) (fun k i => if i = k then 1 else 0)
      hpt' (fun k => ops.zEuler_b _) hsrc.1 hsrc.2
    have eX' := finiteSlice_parameter_euler X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
      ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil pX ops
      κX w4.2.1 w4.2.2 ξ τIndex (fun k => (columnDegree k : ℂ)) hcentral hx
      basisX (fun i : IX => i.1) (fun i => ⟨_, rfl⟩) (fun i => ε.symm (tX i))
      (fun k i => ε.symm (base i k)) hpx' (fun i => (prX i).1) (fun i => (prX i).2)
      matX
    have eZ' := fun j => finiteSlice_parameter_euler X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1
      ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr par Fil (pZ j) ops
      κZ w4.2.1 w4.2.2 ξ τIndex (fun k => (columnDegree k : ℂ) - r) hcentral hz'
      basisZ (fun i : IZ => i.1) (fun i => ⟨_, rfl⟩) (fun i => ε.symm (tZ j i))
      (fun k i => ε.symm (center j i k)) (hpz' j) (fun i => (prZ j i).1) (fun i => (prZ j i).2)
      (matZ j)
    let w := fun i : K => (1 - (dτ (τIndex i) : ℂ) / 2) • b (τIndex i)
    let δ := fun c : A => z * ops.zEuler c
    clear pull_eq
    constructor
    · exact finiteSlice_euler_pair_of_eq basisT basisX (fun i k => ε.symm (base i k))
        β hβ ξ τIndex w δ z q q (TopologicalSpace.dim Xt.over.left)
        (TopologicalSpace.dim X.over.left) htx (P := pull.2.1 pT) (R := pull.1 pX) oT oX eT' eX'
    · intro j
      exact finiteSlice_euler_pair_of_eq basisT basisZ (fun i k => ε.symm (center j i k))
        β hβ ξ τIndex w δ z q qZ (TopologicalSpace.dim Xt.over.left)
        (TopologicalSpace.dim Z.over.left) htz (P := pull.2.1 pT) (R := pull.2.2 (pZ j))
        oT (oZ j) eT' (eZ' j)

end HodgeAtoms
