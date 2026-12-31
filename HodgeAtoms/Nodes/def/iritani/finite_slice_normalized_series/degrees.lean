module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors.restriction_degree
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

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

/-- The degree of the exponent shift by which a power of the common root is read on the master
lattice. -/
theorem equivariantCurveLattice_grading_root_shift (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    ∀ (l : (oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
        (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)) (k : ℤ), ((r - 1 : ℕ) : ℤ) ∣ k →
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
        (l + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) =
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 l - 2 * k := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  intro l k hd
  have hgrade : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    show 2 * degreeOnNumericalQuotient X.over.hom _ (0 :
        oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
          (oneCyclePairing X.over.hom L).ker))
      + 4 * (0 : ℤ) + 2 * (r : ℤ) * (-1) + 2 * 1 = 2 - 2 * (r : ℤ)
    simp only [map_zero]
    ring
  have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  have hr1 : ((r - 1 : ℕ) : ℤ) ≠ 0 := by omega
  obtain ⟨m, hm⟩ := hd
  have hdiv : k / ((r - 1 : ℕ) : ℤ) = m := Int.ediv_eq_of_eq_mul_left hr1 (hm.trans (mul_comm _ _))
  rw [map_add, map_zsmul, hgrade, hdiv, hm, smul_eq_mul, hr_cast]
  ring

/-- The normalized blowup, base and center maps of the finite slice are homogeneous of degree
two: the component along a class of degree `q` is supported at monomials of degree `2 - q`. -/
theorem finiteSliceNormalizedSeries_homogeneous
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
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P),
        let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
        ∀ (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
          (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)),
        (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
        ∀ (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp),
        let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
        let D := lattice.2.1.1
        let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
        let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
        let R := TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
        let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP bXt ω
        let grading := lattice.1.2.2.2
        let sliceDeg : K → ℤ := Sum.elim (fun i => (i.1 : ℤ))
          (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
        let monomialDeg (d : D) (n : K →₀ ℕ) (k : ℤ) : ℤ :=
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
        (∀ (α : K) (d : D) (n : K →₀ ℕ) (k : ℤ), monomialDeg d n k ≠ 2 - sliceDeg α →
        (((maps.1 α).coeff d).coeff n).coeff k = 0) ∧
        (∀ (i : Σ q, ιX q) (d : D) (n : K →₀ ℕ) (k : ℤ), monomialDeg d n k ≠ 2 - (i.1 : ℤ) →
        (((maps.2.1 i).coeff d).coeff n).coeff k = 0) ∧
        (∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) (d : D) (n : K →₀ ℕ) (k : ℤ),
        monomialDeg d n k ≠ 2 - (i.1 : ℤ) → (((maps.2.2 j i).coeff d).coeff n).coeff k = 0) := by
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
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R maps
    grading sliceDeg monomialDeg
  have hc (α : K) (j : J) (hj : finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b α j ≠ 0) : bulk degree j = 2 - sliceDeg α := by
    have h1 := finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b degree hbdeg α j hj
    show 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ) = 2 - sliceDeg α
    cases α with
    | inl i =>
      have h2 : degree j.1 + 2 * j.2 = i.1 := h1
      show _ = 2 - (i.1 : ℤ)
      omega
    | inr i =>
      have h2 : degree j.1 + 2 * j.2 = 2 * i.2.1.val + i.1 + 2 := h1
      show _ = 2 - ((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro α d n k hne
    have hco : (((maps.1 α).coeff d).coeff n).coeff k = if ((r - 1 : ℕ) : ℤ) ∣ k then
        bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b degree P instK orderK (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
        else 0 := (finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).1 α d n k
    rw [hco]
    by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
    swap
    · rw [ite_eq_right hd]
    rw [ite_eq_left hd]
    have hg : grading (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) =
        grading d.val - 2 * k :=
      equivariantCurveLattice_grading_root_shift X I r hr codimension g d.val k hd
    by_contra h0
    have h1 := directSum_component_ne_zero_of_repr_ne_zero bXt
      (Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2))
      (fun β q hq => (congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint
        (smoothCenterBlowupVariety X I r hr codimension).over) ℂ => x q) (hbXt β)).trans
          (finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ hUnitX hUnitZ β q hq))
      _ α h0
    rw [finiteSliceBlowupMap_def] at h1
    have h2 := P.blowup.restriction_primary_degree parity _ (fun α => 2 - sliceDeg α) hc _ n _ h1
    refine hne ?_
    show grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - sliceDeg α
    have h3 : ((Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) α : ℕ) : ℤ) =
        sliceDeg α := by
      cases α with
      | inl i => rfl
      | inr i =>
        show ((2 * i.2.1.val + i.1 + 2 : ℕ) : ℤ) = (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2
        push_cast
        ring
    have h4 : ((Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) α : ℕ) : ℤ) +
        grading (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) +
        n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 := h2
    rw [h3, hg] at h4
    linarith
  · intro i d n k hne
    have hco : (((maps.2.1 i).coeff d).coeff n).coeff k = if ((r - 1 : ℕ) : ℤ) ∣ k then
        (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b degree P instK orderK (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
        else 0 := (finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).2.1 i d n k
    rw [hco]
    by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
    swap
    · rw [ite_eq_right hd]
    rw [ite_eq_left hd]
    have hg : grading (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) =
        grading d.val - 2 * k :=
      equivariantCurveLattice_grading_root_shift X I r hr codimension g d.val k hd
    rw [finiteSliceBaseMap_apply]
    by_cases h1 : (finiteSliceRestrictionCoefficient parity (finiteSliceMasterCoordinates X I r hr
        codimension g h bX bZ hUnitX hUnitZ N b) (P.source.primary (d.val +
          (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1]))) n) i.1 = 0
    · exact (congrArg (fun x => (bX i.1).repr x i.2) h1).trans (by rw [map_zero]; rfl)
    have h2 := P.source.restriction_primary_degree parity _ (fun α => 2 - sliceDeg α) hc _ n _ h1
    refine (hne ?_).elim
    show grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - (i.1 : ℤ)
    have h4 : (i.1 : ℤ) + grading (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) +
        n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 := h2
    rw [hg] at h4
    linarith
  · intro j i d n k hne
    refine ((finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).2.2 j i d n k).trans ?_
    have hzero (x : OrdinaryCohomologyRing (ComplexPoint
        (masterCenterNormalData X I r hr codimension).1.over) ℂ) (hx : x i.1 = 0) :
        (bZ i.1).repr ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
            (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom (x i.1)) i.2 = 0 := by
      rw [hx, map_zero, map_zero]
      rfl
    refine hzero _ ?_
    rw [finiteSliceCenterMap_def]
    dsimp only
    have h1 : (finiteSliceRestrictionCoefficient parity (finiteSliceMasterCoordinates X I r hr
        codimension g h bX bZ hUnitX hUnitZ N b) ((P.center j).primary (d.val, k)) n) i.1 = 0 := by
      by_contra h1
      have h2 := (P.center j).restriction_primary_degree parity _ (fun α => 2 - sliceDeg α) hc _ n _
        h1
      refine hne ?_
      show grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - (i.1 : ℤ)
      have h3 : (i.1 : ℤ) + (grading d.val - 2 * k) +
        n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 := h2
      linarith
    have hz (hd : d.val = 0) (hn : n = 0) : (-2 * k : ℤ) ≠ 2 - (i.1 : ℤ) := by
      intro h2
      refine hne ?_
      show grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - (i.1 : ℤ)
      rw [hd, hn, map_zero, Finsupp.sum_zero_index]
      linarith
    refine (DirectSum.sub_apply _ _ _).trans ?_
    refine (congrArg₂ (· - ·) ((DirectSum.add_apply _ _ _).trans
      (congrArg₂ (· + ·) h1 ?_)) ?_).trans ((sub_zero _).trans (add_zero _))
    · by_cases h2 : d.val = 0 ∧ k = 0 ∧ n = 0
      · rw [ite_eq_left h2]
        exact DirectSum.of_eq_of_ne _ _ _ fun h3 => hz h2.1 h2.2.2 (by rw [h2.2.1, h3]; rfl)
      · rw [ite_eq_right h2]
        rfl
    · by_cases h2 : d.val = 0 ∧ k = -1 ∧ n = 0
      · rw [ite_eq_left h2, one_ordinaryCohomologyRing]
        refine (DirectSum.smul_apply _ _ _).trans ?_
        refine (congrArg _ (DirectSum.of_eq_of_ne _ _ _ fun h3 => hz h2.1 h2.2.2
          (by rw [h2.2.1, h3]; rfl))).trans (smul_zero _)
      · rw [ite_eq_right h2]
        rfl


end HodgeAtoms
