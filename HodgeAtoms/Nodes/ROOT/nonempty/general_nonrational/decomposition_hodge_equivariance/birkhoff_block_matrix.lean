module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.initial_base_operator.unit_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Basis.Pi
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- The matrix of a linear equivalence in a basis is a unit. -/
theorem isUnit_toMatrix_of_linearEquiv
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {K : Type*} [Fintype K] [DecidableEq K]
    (b : Module.Basis K R M) (e : M ≃ₗ[R] M) :
    IsUnit (LinearMap.toMatrix b b e.toLinearMap) := by
  rw [LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
  exact e.bijective

/-- The matrix column of a basis vector fixed by a linear equivalence is the corresponding
standard basis vector. -/
theorem toMatrix_apply_eq_delta_of_fix
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {K : Type*} [Fintype K] [DecidableEq K]
    (b : Module.Basis K R M) (e : M ≃ₗ[R] M) (a₀ : K)
    (hfix : e (b a₀) = b a₀) :
    ∀ a, LinearMap.toMatrix b b e.toLinearMap a a₀ = if a = a₀ then 1 else 0 := by
  intro a
  rw [LinearMap.toMatrix_apply]
  have hfixL : e.toLinearMap (b a₀) = b a₀ := hfix
  rw [hfixL]
  have hself := congrArg (fun f : K →₀ R => f a) (b.repr_self a₀)
  rw [hself, Finsupp.single_apply]
  by_cases h : a = a₀
  · subst h
    simp
  · have h' : a₀ ≠ a := fun hh => h hh.symm
    simp [h, h']

/-- The matrix of a linear equivalence acts on a basis vector by its matrix column. -/
theorem toMatrix_basis_expansion
    {K M : Type*} [Fintype K] [DecidableEq K] [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis K ℂ M) (e : M ≃ₗ[ℂ] M) (a : K) :
    e (b a) = ∑ k : K, LinearMap.toMatrix b b e.toLinearMap k a • b k := by
  calc e (b a) = ∑ k : K, b.repr (e.toLinearMap (b a)) k • b k :=
      (b.sum_repr _).symm
    _ = ∑ k : K, LinearMap.toMatrix b b e.toLinearMap k a • b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [LinearMap.toMatrix_apply]

/-- A matrix entry of a degree-preserving endomorphism vanishes between different degrees. -/
theorem toMatrix_degree_preserving
    {K : Type} [Fintype K] [DecidableEq K]
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)]
    (b : Module.Basis K ℂ (ℂ ⊗[ℚ] DirectSum ℕ V))
    (delta : K → ℕ)
    (hb : ∀ i, b i ∈ LinearMap.range
      ((DirectSum.lof ℚ ℕ V (delta i)).baseChange ℂ))
    (phi : (ℂ ⊗[ℚ] DirectSum ℕ V) →ₗ[ℂ] (ℂ ⊗[ℚ] DirectSum ℕ V))
    (hphi : ∀ k : ℕ, (LinearMap.range
      ((DirectSum.lof ℚ ℕ V k).baseChange ℂ)).map phi =
        LinearMap.range ((DirectSum.lof ℚ ℕ V k).baseChange ℂ))
    (i j : K) (h : LinearMap.toMatrix b b phi i j ≠ 0) : delta i = delta j := by
  rw [LinearMap.toMatrix_apply] at h
  exact gradedAction_repr V b delta hb phi hphi j i h

/-- The unit column of a block matrix whose base block has the corresponding unit column. -/
theorem blockMatrix_unit_column
    {IX JZ : Type} [Fintype IX] [Fintype JZ] [DecidableEq IX] [DecidableEq JZ]
    (UX : Matrix IX IX ℂ) (a₀ : IX)
    (hUX : ∀ a, UX a a₀ = if a = a₀ then 1 else 0)
    (U : Matrix (IX ⊕ JZ) (IX ⊕ JZ) ℂ)
    (hLL : ∀ a b, U (.inl a) (.inl b) = UX a b)
    (hRL : ∀ b a, U (.inr b) (.inl a) = 0) :
    ∀ i : IX ⊕ JZ, U i (.inl a₀) = if i = .inl a₀ then 1 else 0 := by
  intro i
  cases i with
  | inl a =>
    rw [hLL a a₀, hUX a]
    by_cases h : a = a₀
    · subst h
      simp
    · have h' : (Sum.inl a : IX ⊕ JZ) ≠ Sum.inl a₀ := by simpa using h
      simp [h, h']
  | inr b =>
    rw [hRL b a₀]
    have h' : (Sum.inr b : IX ⊕ JZ) ≠ Sum.inl a₀ := by simp
    rw [if_neg h']

/-- The complex Betti-to-TauCeti comparison sends the degree-zero complex unit class to the
degree-zero TauCeti unit class. -/
theorem complexBettiToTauCeti_cohomologyUnitZero (X : SmoothProjectiveComplexVariety) :
    let T := TopCat.of (ComplexPoint X.over)
    complexBettiToTauCeti T
      (DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℂ T n) 0
        (AlgebraicTopology.Singular.cohomologyUnitZero ℂ T)) =
      DirectSum.of (fun n : ℕ => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n) 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
  intro T
  have hcbt0 : complexBettiCompare T 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) =
      AlgebraicTopology.Singular.cohomologyUnitZero ℂ T := by
    rw [complexBettiCompare.eq_def]
    exact cochainModelComparison_symm_singularCohomologyZeroOne ℂ T
  have hsymm : (complexBettiToTauCeti T).symm
      (DirectSum.of (fun n : ℕ => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n) 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T)) =
      DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℂ T n) 0
        (AlgebraicTopology.Singular.cohomologyUnitZero ℂ T) := by
    rw [HodgeAtoms.QRR.complexBettiToTauCeti_symm_of (F := X) 0
      (TopCat.singularCohomologyZeroOne (k := ℂ) T), hcbt0]
  rw [← hsymm, LinearEquiv.apply_symm_apply]

/-- Evaluating the bulk correlator insertion at the rational degree-zero unit class gives the
complex degree-zero unit class. -/
theorem complexBettiToTauCeti_eulerBettiComparison_unit
    (X : SmoothProjectiveComplexVariety) :
    let T := TopCat.of (ComplexPoint X.over)
    let u0 : AlgebraicTopology.Singular.Cohomology ℚ T 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) T))
    complexBettiToTauCeti T
      (eulerBettiComparison X ((1 : ℂ) ⊗ₜ[ℚ]
        (DirectSum.lof ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 0 u0))) =
      DirectSum.of (fun n : ℕ => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n) 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
  intro T u0
  have huvec_eq :
      DirectSum.lof ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 0 u0 =
      DirectSum.of (fun r : ℕ => AlgebraicTopology.Singular.Cohomology ℚ T r) 0 u0 :=
    DirectSum.lof_eq_of ℚ ℕ (fun r : ℕ => AlgebraicTopology.Singular.Cohomology ℚ T r) 0 u0
  rw [huvec_eq]
  rw [complexBettiToTauCeti_eulerBettiComparison_one_tmul X
    (fun _ : Fin 1 => DirectSum.of (fun r : ℕ =>
      AlgebraicTopology.Singular.Cohomology ℚ T r) 0 u0) 0]
  rw [bulkCorrelatorInsertion_eq_def, DirectSum.map_of]
  congr 1
  have hcoch : (cochainModelComparison ℚ T 0).hom.hom u0 =
      TopCat.singularCohomologyZeroOne (k := ℚ) T := by
    rw [cochainModelComparison_eq_homologyMapIso]
    let e := (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
      (bettiHcCochainIso ℚ T).symm
    change e.hom.hom u0 = TopCat.singularCohomologyZeroOne (k := ℚ) T
    change e.hom.hom (e.toLinearEquiv.symm (TopCat.singularCohomologyZeroOne (k := ℚ) T)) =
      TopCat.singularCohomologyZeroOne (k := ℚ) T
    exact e.toLinearEquiv.apply_symm_apply _
  have hcoeffHom : (rationalToComplexBettiCoefficients T).1.2.1 0 =
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 0 :=
    (rationalToComplexBettiCoefficients T).2.2.1 0
  have hF0 : (actualComplexPointSingularCohomologyULiftIso X.over ℂ 0).hom.hom
      (((rationalToComplexBettiCoefficients T).1.2.1 0).hom
        ((actualComplexPointSingularCohomologyULiftIso X.over ℚ 0).inv.hom
          ((cochainModelComparison ℚ T 0).hom.hom u0))) =
      rationalToComplexCohomology T 0 (TopCat.singularCohomologyZeroOne (k := ℚ) T) := by
    rw [hcoch, hcoeffHom, rationalToComplexCohomology_apply T 0,
      actualComplexPointSingularCohomologyULiftIso_eq_mapIso X.over ℂ 0,
      actualComplexPointSingularCohomologyULiftIso_eq_mapIso X.over ℚ 0]
    simp only [AddMonoidHom.comp_apply, ModuleCat.comp_apply, LinearMap.comp_apply,
      Functor.mapIso_inv, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
      ModuleCat.restrictScalars.map_apply]
    rfl
  rw [show
    ((actualComplexPointSingularCohomologyULiftIso X.over ℂ 0).hom.hom.toAddMonoidHom.comp
      (((rationalToComplexBettiCoefficients T).1.2.1 0).hom.toAddMonoidHom.comp
        ((actualComplexPointSingularCohomologyULiftIso X.over ℚ 0).inv.hom.toAddMonoidHom.comp
          (cochainModelComparison ℚ T 0).hom.hom.toAddMonoidHom))) u0 =
    rationalToComplexCohomology T 0 (TopCat.singularCohomologyZeroOne (k := ℚ) T) from by
    change (actualComplexPointSingularCohomologyULiftIso X.over ℂ 0).hom.hom
      (((rationalToComplexBettiCoefficients T).1.2.1 0).hom
        ((actualComplexPointSingularCohomologyULiftIso X.over ℚ 0).inv.hom
          ((cochainModelComparison ℚ T 0).hom.hom u0))) = _
    exact hF0]
  rw [HodgeAtoms.ChernPairing.changeQC_zeroOne T]

/-- The Euler-Betti comparison sends the complexification of the rational degree-zero unit
class to HodgeConjecture's complex degree-zero unit class. -/
theorem eulerBettiComparison_cohomologyUnitZero (X : SmoothProjectiveComplexVariety) :
    let T := TopCat.of (ComplexPoint X.over)
    let u0 : AlgebraicTopology.Singular.Cohomology ℚ T 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) T))
    eulerBettiComparison X ((1 : ℂ) ⊗ₜ[ℚ]
        (DirectSum.lof ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 0 u0)) =
      DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℂ T n) 0
        (AlgebraicTopology.Singular.cohomologyUnitZero ℂ T) := by
  intro T u0
  apply (complexBettiToTauCeti T).injective
  rw [complexBettiToTauCeti_eulerBettiComparison_unit X,
    complexBettiToTauCeti_cohomologyUnitZero X]

/-- The Hodge action on the blowup cohomology, in the basis assembled from the bases of the
base and center cohomology, is represented by a block matrix with one base block `UX` and one
center block `UZ` repeated on every center copy, with the same cohomological-degree
preservation and unit-column condition. -/
theorem birkhoffBasis_block_action
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)] :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      ∃ (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ)
        (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ),
        IsUnit UX ∧ IsUnit UZ ∧
        (∀ i j, UX i j ≠ 0 → i.1 = j.1) ∧ (∀ i j, UZ i j ≠ 0 → i.1 = j.1) ∧
        (let U : Matrix K K ℂ := Matrix.of fun i j => match i, j with
          | .inl a, .inl b => UX a b
          | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then UZ ⟨d, a⟩ ⟨d', b⟩ else 0
          | _, _ => 0
         (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
         IsUnit U ∧ (∀ i j, U i j ≠ 0 → p i = p j) ∧
         (∀ iX₀, bX 0 iX₀ = unitClass (TopCat.of (ComplexPoint X.over)) →
           ∀ i, U i (.inl ⟨0, iX₀⟩) = if i = .inl ⟨0, iX₀⟩ then 1 else 0)) := by
  classical
  let K := Idx(ιX,ιZ,r)
  let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let cn := masterCenterNormalData X I r hr codimension
  let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
  letI : IsProjective X.over.hom := X.projective
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom :=
    cn.2.2.2.2.2.2.2.2.2.2.2.1
  let HB := smoothProjectiveBettiHodgeStructure YB
  let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
  let dec := blowupDecompositionMap X.over.hom n r I hr hrn
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let decX := dec ∘ₗ LinearMap.inl ℚ _ _
  let embedX (v : HX) :=
    decX.baseChange ℂ ((eulerBettiComparison X).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let TC := TopCat.of (ComplexPoint cn.1.over)
  let TZ := TopCat.of (ComplexPoint YZ)
  let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
  let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
  let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
  let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
  let decZ (l : Fin (r - 1)) :=
    dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
  let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let embedZ (l : Fin (r - 1)) (v : HC) :=
    (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
  let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
    (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
    (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
  let action := hodgeGroupComplexPointActionHom VB HB
  haveI : Fintype ((Σ q, Fin (r - 1) × ιZ q)) :=
    Fintype.ofInjective (Sum.inr : (Σ q, Fin (r - 1) × ιZ q) → K)
      (fun _ _ h => Sum.inr.inj h)
  change ∀ pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      ∃ (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ)
        (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ),
        IsUnit UX ∧ IsUnit UZ ∧
        (∀ i j, UX i j ≠ 0 → i.1 = j.1) ∧ (∀ i j, UZ i j ≠ 0 → i.1 = j.1) ∧
        (let U : Matrix K K ℂ := Matrix.of fun i j => match i, j with
          | .inl a, .inl b => UX a b
          | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then UZ ⟨d, a⟩ ⟨d', b⟩ else 0
          | _, _ => 0
         (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
         IsUnit U ∧ (∀ i j, U i j ≠ 0 → p i = p j) ∧
         (∀ iX₀, bX 0 iX₀ = unitClass (TopCat.of (ComplexPoint X.over)) →
           ∀ i, U i (.inl ⟨0, iX₀⟩) = if i = .inl ⟨0, iX₀⟩ then 1 else 0))
  intro pt
  have hBHA := blowupHodgeAction X.over.hom n r I hr hrn
  have hdecBij : Function.Bijective dec := hBHA.1
  obtain ⟨χX, χZ, -, -, hpresAll⟩ := hBHA.2.2
  let TCX := TopCat.of (ComplexPoint X.over)
  let HXf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let HZf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint YZ)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let HCf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let VXr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TCX d : Type)
  let VCr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TC d : Type)
  let VZr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TZ d : Type)
  let VXsum := DirectSum ℕ VXr
  let eX : HX ≃ₗ[ℂ] (ℂ ⊗[ℚ] VXsum) :=
    (complexBettiToTauCeti TCX).symm.trans (eulerBettiComparison X).symm
  let bCX : Module.Basis (Σ d, ιX d) ℂ (ℂ ⊗[ℚ] VXsum) := (DFinsupp.basis bX).map eX
  let isoTCZ : TC ≅ TZ := TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
  let hzHom : TC ⟶ TZ := isoTCZ.hom
  let hzInv : TZ ⟶ TC := isoTCZ.inv
  have hzc1 : hzHom ≫ hzInv = 𝟙 TC := isoTCZ.hom_inv_id
  have hzc2 : hzInv ≫ hzHom = 𝟙 TZ := isoTCZ.inv_hom_id
  let hdegZ : ∀ d : ℕ,
      (TopCat.of TZ).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
        (TopCat.of TC).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
    fun d => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzHom d).hom
  let hdegZInv : ∀ d : ℕ,
      (TopCat.of TC).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
        (TopCat.of TZ).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
    fun d => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzInv d).hom
  have hdegZ_left : ∀ d, hdegZInv d ∘ₗ hdegZ d = LinearMap.id := by
    intro d
    ext x
    have hcat := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzInv hzHom d
    rw [hzc2, TopCat.singularCohomologyMap_id] at hcat
    have hx := congrArg (fun φ => ModuleCat.Hom.hom φ x) hcat
    exact hx.symm
  have hdegZ_right : ∀ d, hdegZ d ∘ₗ hdegZInv d = LinearMap.id := by
    intro d
    ext x
    have hcat := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzHom hzInv d
    rw [hzc1, TopCat.singularCohomologyMap_id] at hcat
    have hx := congrArg (fun φ => ModuleCat.Hom.hom φ x) hcat
    exact hx.symm
  let pullYC : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
    LinearEquiv.ofLinearMap (DirectSum.lmap hdegZ) (DirectSum.lmap hdegZInv)
      (by rw [← DirectSum.lmap_comp, funext hdegZ_right, DirectSum.lmap_id])
      (by rw [← DirectSum.lmap_comp, funext hdegZ_left, DirectSum.lmap_id])
  have hpullYC : ∀ w : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ,
      pullYC w = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) w := by
    have hapi := ordinaryCohomologyPullback_toLinearMap (K := ℂ)
      (X := TopCat.of (ComplexPoint cn.1.over)) (Z := TopCat.of (ComplexPoint YZ))
      (f := hzHom)
    have hfmap : hzHom.hom = Point.continuousMap cn.2.1.hom := rfl
    rw [hfmap] at hapi
    have hto : pullYC.toLinearMap =
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)).toLinearMap := by
      rw [hapi]
      rfl
    intro w
    rw [show pullYC w = pullYC.toLinearMap w from rfl]
    rw [hto]
    rfl
  have hdegZ_left' : ∀ d, cohomologyMap ℚ d hzHom ∘ₗ cohomologyMap ℚ d isoZ =
      LinearMap.id := by
    intro d
    have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d hzHom hzInv
    rw [hzc1, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
    exact hcat.symm
  have hdegZ_right' : ∀ d, cohomologyMap ℚ d isoZ ∘ₗ cohomologyMap ℚ d hzHom =
      LinearMap.id := by
    intro d
    have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d hzInv hzHom
    rw [hzc2, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
    exact hcat.symm
  let pullZEquiv : VC ≃ₗ[ℚ] VZ := by
    refine LinearEquiv.ofLinearMap pullZ
      (DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom)) ?_ ?_
    · have this := funext hdegZ_left'
      change DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom) ∘ₗ
        DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) = LinearMap.id
      rw [← DirectSum.lmap_comp, this, DirectSum.lmap_id]
    · have this := funext hdegZ_right'
      change DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) ∘ₗ
        DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom) = LinearMap.id
      rw [← DirectSum.lmap_comp, this, DirectSum.lmap_id]
  let eCone : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ ≃ₗ[ℂ] (ℂ ⊗[ℚ] VC) :=
    (complexBettiToTauCeti TC).symm.trans (eulerBettiComparison cn.1).symm
  let pullZBase : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) := pullZEquiv.baseChange ℚ ℂ VC VZ
  have hpullZBase : ∀ y : ℂ ⊗[ℚ] VC, pullZBase y = pullZ.baseChange ℂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c v =>
        show (pullZEquiv.toLinearMap.baseChange ℂ) (c ⊗ₜ[ℚ] v) =
          pullZ.baseChange ℂ (c ⊗ₜ[ℚ] v)
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        congr 1
    | add x y hx hy => simp [map_add, hx, hy]
  let eZ : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    pullYC.trans (eCone.trans pullZBase)
  let bCZ : Module.Basis (Σ d, ιZ d) ℂ (ℂ ⊗[ℚ] VZ) := (DFinsupp.basis bZ).map eZ
  let decZn (l : Fin (r - 1)) := dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
    LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l
  have hdecZn : ∀ (l : Fin (r - 1)) (y : ℂ ⊗[ℚ] VZ),
      (decZn l).baseChange ℂ y = dec.baseChange ℂ
        ((LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
          LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ y) := by
    intro l y
    show ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
      LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ) y = _
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
  have hdecZnpull : ∀ (l : Fin (r - 1)) (y : ℂ ⊗[ℚ] VC),
      (decZ l).baseChange ℂ y = (decZn l).baseChange ℂ (pullZ.baseChange ℂ y) := by
    intro l y
    show ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
      LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l ∘ₗ pullZ).baseChange ℂ) y =
      ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ)
        (pullZ.baseChange ℂ y)
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hbCX : ∀ (d : ℕ) (j : ιX d), bCX ⟨d, j⟩ =
      eX (DirectSum.of HXf d (bX d j)) := by
    intro d j
    have hB : DFinsupp.basis bX ⟨d, j⟩ = DirectSum.of HXf d (bX d j) := by
      rw [DFinsupp.basis_apply]
      rfl
    show eX ((DFinsupp.basis bX) ⟨d, j⟩) = _
    rw [hB]
  have hbCZ : ∀ (d : ℕ) (j : ιZ d),
      bCZ ⟨d, j⟩ = pullZBase (eCone (ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.hom)
        (DirectSum.of HZf d (bZ d j)))) := by
    intro d j
    have hB : DFinsupp.basis bZ ⟨d, j⟩ = DirectSum.of HZf d (bZ d j) := by
      rw [DFinsupp.basis_apply]
      rfl
    show eZ ((DFinsupp.basis bZ) ⟨d, j⟩) = _
    rw [hB]
    show (pullYC.trans (eCone.trans pullZBase))
      (DirectSum.of HZf d (bZ d j)) = _
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hpullYC]
  letI : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  letI : FiniteDimensional ℚ VXsum := (componentwiseBettiHodgeFacts X.over).1
  letI : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  let gB : (ℂ ⊗[ℚ] VB) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VB) := hodgeGroupComplexPointActionHom VB HB pt
  let gX : (ℂ ⊗[ℚ] VXsum) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VXsum) :=
    hodgeGroupComplexPointActionHom VXsum (smoothProjectiveBettiHodgeStructure X.over)
      (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)
  let gZ : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    hodgeGroupComplexPointActionHom VZ (smoothProjectiveBettiHodgeStructure YZ)
      (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)
  have hgX : gB.toLinearMap.comp (decX.baseChange ℂ) =
      (decX.baseChange ℂ).comp gX.toLinearMap := (hpresAll pt).1
  have hgZ : ∀ l : Fin (r - 1),
      gB.toLinearMap.comp ((decZn l).baseChange ℂ) =
        ((decZn l).baseChange ℂ).comp gZ.toLinearMap := (hpresAll pt).2.1
  have hpresX := (hpresAll pt).2.2.2.1
  have hdegX : ∀ k : ℕ, (LinearMap.range
      ((DirectSum.lof ℚ ℕ VXr k).baseChange ℂ)).map gX.toLinearMap =
        LinearMap.range ((DirectSum.lof ℚ ℕ VXr k).baseChange ℂ) := hpresX.1
  have hpresZ := (hpresAll pt).2.2.2.2.1
  have hdegZ' : ∀ k : ℕ, (LinearMap.range
      ((DirectSum.lof ℚ ℕ VZr k).baseChange ℂ)).map gZ.toLinearMap =
        LinearMap.range ((DirectSum.lof ℚ ℕ VZr k).baseChange ℂ) := hpresZ.1
  let UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ :=
    LinearMap.toMatrix bCX bCX gX.toLinearMap
  let UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ :=
    LinearMap.toMatrix bCZ bCZ gZ.toLinearMap
  have hUX_repr : ∀ a : Σ q, ιX q,
      gX (bCX a) = ∑ b : Σ q, ιX q, UX b a • bCX b := by
    intro a
    dsimp [UX]
    exact toMatrix_basis_expansion bCX gX a
  have hUZ_repr : ∀ a : Σ q, ιZ q,
      gZ (bCZ a) = ∑ b : Σ q, ιZ q, UZ b a • bCZ b := by
    intro a
    dsimp [UZ]
    exact toMatrix_basis_expansion bCZ gZ a
  have hUX_unit : IsUnit UX := by
    dsimp [UX]
    exact isUnit_toMatrix_of_linearEquiv (R := ℂ) (M := ℂ ⊗[ℚ] VXsum)
      (K := Σ q, ιX q) bCX gX
  have hUZ_unit : IsUnit UZ := by
    dsimp [UZ]
    exact isUnit_toMatrix_of_linearEquiv (R := ℂ) (M := ℂ ⊗[ℚ] VZ)
      (K := Σ q, ιZ q) bCZ gZ
  let WX : ℕ → Submodule ℂ (ℂ ⊗[ℚ] VXsum) := fun k =>
    LinearMap.range ((DirectSum.lof ℚ ℕ VXr k).baseChange ℂ)
  let WZ : ℕ → Submodule ℂ (ℂ ⊗[ℚ] VZ) := fun k =>
    LinearMap.range ((DirectSum.lof ℚ ℕ VZr k).baseChange ℂ)
  have hmemX : ∀ (d : ℕ) (j : ιX d), bCX ⟨d, j⟩ ∈ WX d := by
    intro d j
    rw [hbCX d j]
    exact eulerBetti_symm_mem X d (bX d j)
  have hbc_apply : ∀ {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
      [Module ℚ M] [Module ℚ N] [Module ℚ P]
      (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] P) (u : ℂ ⊗[ℚ] M),
      g.baseChange ℂ (f.baseChange ℂ u) = (g ∘ₗ f).baseChange ℂ u := by
    intro M N P _ _ _ _ _ _ f g u
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have hpullZ_lof : ∀ (d : ℕ) (u : ℂ ⊗[ℚ] VCr d),
      pullZ.baseChange ℂ ((DirectSum.lof ℚ ℕ VCr d).baseChange ℂ u) =
        (DirectSum.lof ℚ ℕ VZr d).baseChange ℂ
          ((cohomologyMap ℚ d isoZ).baseChange ℂ u) := by
    intro d u
    have hlmap : pullZ ∘ₗ (DirectSum.lof ℚ ℕ VCr d) =
        (DirectSum.lof ℚ ℕ VZr d) ∘ₗ cohomologyMap ℚ d isoZ := by
      apply LinearMap.ext
      intro x
      change DirectSum.lmap (fun d : ℕ => cohomologyMap ℚ d isoZ)
        (DirectSum.lof ℚ ℕ VCr d x) = _
      exact DirectSum.lmap_lof (fun d : ℕ => cohomologyMap ℚ d isoZ) d x
    rw [hbc_apply (f := DirectSum.lof ℚ ℕ VCr d) (g := pullZ),
      hlmap, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hmemZ : ∀ (d : ℕ) (j : ιZ d), bCZ ⟨d, j⟩ ∈ WZ d := by
    intro d j
    rw [hbCZ d j]
    have hv_of : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of HZf d (bZ d j)) =
        DirectSum.of HCf d
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) hzHom d).hom (bZ d j)) := by
      exact ordinaryCohomologyPullback_of (Point.continuousMap cn.2.1.hom) d (bZ d j)
    let aZ : (TopCat.of (ComplexPoint cn.1.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) hzHom d).hom (bZ d j)
    have hmem : eCone (DirectSum.of HCf d aZ) ∈
        LinearMap.range ((DirectSum.lof ℚ ℕ VCr d).baseChange ℂ) :=
      eulerBetti_symm_mem cn.1 d aZ
    obtain ⟨u, hu⟩ := hmem
    rw [hv_of]
    show pullZBase (eCone (DirectSum.of HCf d aZ)) ∈ WZ d
    rw [hpullZBase, ← hu, hpullZ_lof d u]
    exact LinearMap.mem_range_self _ _
  have hUX_deg : ∀ i j : Σ q, ιX q, UX i j ≠ 0 → i.1 = j.1 := by
    intro i j hij
    dsimp [UX] at hij
    exact toMatrix_degree_preserving VXr bCX (fun a : Σ q, ιX q => a.1)
      (fun a => hmemX a.1 a.2) gX.toLinearMap hdegX i j hij
  have hUZ_deg : ∀ i j : Σ q, ιZ q, UZ i j ≠ 0 → i.1 = j.1 := by
    intro i j hij
    dsimp [UZ] at hij
    exact toMatrix_degree_preserving VZr bCZ (fun a : Σ q, ιZ q => a.1)
      (fun a => hmemZ a.1 a.2) gZ.toLinearMap hdegZ' i j hij
  let U : Matrix K K ℂ := Matrix.of fun i j => match i, j with
    | .inl a, .inl b => UX a b
    | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then UZ ⟨d, a⟩ ⟨d', b⟩ else 0
    | _, _ => 0
  have hembX : ∀ (d : ℕ) (j : ιX d),
      basisClass (.inl ⟨d, j⟩) = decX.baseChange ℂ (bCX ⟨d, j⟩) := by
    intro d j
    show embedX (DirectSum.of HXf d (bX d j)) = decX.baseChange ℂ (bCX ⟨d, j⟩)
    rw [hbCX d j]
    rfl
  have hembZ : ∀ (d : ℕ) (l : Fin (r - 1)) (j : ιZ d),
      basisClass (.inr ⟨d, l, j⟩) = (decZn l).baseChange ℂ (bCZ ⟨d, j⟩) := by
    intro d l j
    show embedZ l (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of HZf d (bZ d j))) = (decZn l).baseChange ℂ (bCZ ⟨d, j⟩)
    rw [hbCZ d j]
    show (decZ l).baseChange ℂ (eCone (ordinaryCohomologyPullback ℂ
      (Point.continuousMap cn.2.1.hom) (DirectSum.of HZf d (bZ d j)))) =
      (decZn l).baseChange ℂ (pullZBase (eCone (ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.hom) (DirectSum.of HZf d (bZ d j)))))
    rw [hpullZBase, hdecZnpull]
  have hvec : ∀ i : K, action pt (basisClass i) = ∑ j : K, U j i • basisClass j := by
    intro i
    cases i with
    | inl a =>
      rcases a with ⟨d, j⟩
      have hstep : action pt (basisClass (.inl ⟨d, j⟩)) =
          decX.baseChange ℂ (gX (bCX ⟨d, j⟩)) := by
        rw [hembX d j]
        have h := LinearMap.congr_fun hgX (bCX ⟨d, j⟩)
        simpa [gB, gX, action, LinearMap.comp_apply] using h
      rw [hstep, hUX_repr ⟨d, j⟩, map_sum]
      simp only [map_smul]
      have hLHS : (∑ b : Σ q, ιX q,
          UX b ⟨d, j⟩ • decX.baseChange ℂ (bCX b)) =
          ∑ b : Σ q, ιX q, UX b ⟨d, j⟩ • basisClass (.inl b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases b with ⟨q, a⟩
        rw [hembX q a]
      rw [hLHS]
      have hsum : (∑ k : K, U k (.inl ⟨d, j⟩) • basisClass k) =
          (∑ b : Σ q, ιX q, U (.inl b) (.inl ⟨d, j⟩) • basisClass (.inl b)) +
          (∑ b : Σ q, Fin (r - 1) × ιZ q,
            U (.inr b) (.inl ⟨d, j⟩) • basisClass (.inr b)) := by
        have huniv_eq : (Finset.univ : Finset K) =
            @Finset.univ K (instFintypeSum (Σ q, ιX q)
              (Σ q, Fin (r - 1) × ιZ q)) := by
          apply Finset.ext
          intro x
          simp
        change (Finset.univ : Finset K).sum
          (fun k => U k (.inl ⟨d, j⟩) • basisClass k) = _
        rw [huniv_eq]
        exact Fintype.sum_sum_type (fun x : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q) =>
          U x (.inl ⟨d, j⟩) • basisClass x)
      rw [hsum]
      have hzero : (∑ b : Σ q, Fin (r - 1) × ιZ q,
          U (.inr b) (.inl ⟨d, j⟩) • basisClass (.inr b)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        rw [show U (.inr b) (.inl ⟨d, j⟩) = 0 from rfl, zero_smul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show U (.inl b) (.inl ⟨d, j⟩) = UX b ⟨d, j⟩ from rfl]
    | inr a =>
      rcases a with ⟨d, l, j⟩
      have hstep : action pt (basisClass (.inr ⟨d, l, j⟩)) =
          (decZn l).baseChange ℂ (gZ (bCZ ⟨d, j⟩)) := by
        rw [hembZ d l j]
        have h := LinearMap.congr_fun (hgZ l) (bCZ ⟨d, j⟩)
        simpa [gB, gZ, action, LinearMap.comp_apply] using h
      rw [hstep, hUZ_repr ⟨d, j⟩, map_sum]
      simp only [map_smul]
      have hLHS : (∑ b : Σ q, ιZ q,
          UZ b ⟨d, j⟩ • (decZn l).baseChange ℂ (bCZ b)) =
          ∑ b : Σ q, ιZ q, UZ b ⟨d, j⟩ • basisClass (.inr ⟨b.1, l, b.2⟩) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases b with ⟨q, a⟩
        rw [hembZ q l a]
      rw [hLHS]
      have hsum : (∑ k : K, U k (.inr ⟨d, l, j⟩) • basisClass k) =
          (∑ b : Σ q, ιX q, U (.inl b) (.inr ⟨d, l, j⟩) • basisClass (.inl b)) +
          (∑ b : Σ q, Fin (r - 1) × ιZ q,
            U (.inr b) (.inr ⟨d, l, j⟩) • basisClass (.inr b)) := by
        have huniv_eq : (Finset.univ : Finset K) =
            @Finset.univ K (instFintypeSum (Σ q, ιX q)
              (Σ q, Fin (r - 1) × ιZ q)) := by
          apply Finset.ext
          intro x
          simp
        change (Finset.univ : Finset K).sum
          (fun k => U k (.inr ⟨d, l, j⟩) • basisClass k) = _
        rw [huniv_eq]
        exact Fintype.sum_sum_type (fun x : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q) =>
          U x (.inr ⟨d, l, j⟩) • basisClass x)
      rw [hsum]
      have hzero : (∑ b : Σ q, ιX q,
          U (.inl b) (.inr ⟨d, l, j⟩) • basisClass (.inl b)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        rw [show U (.inl b) (.inr ⟨d, l, j⟩) = 0 from rfl, zero_smul]
      rw [hzero, zero_add]
      have hright : (∑ x : Σ q, Fin (r - 1) × ιZ q,
          U (.inr x) (.inr ⟨d, l, j⟩) • basisClass (.inr x)) =
          ∑ b : Σ q, ιZ q, UZ b ⟨d, j⟩ • basisClass (.inr ⟨b.1, l, b.2⟩) := by
        let e : (Σ q, Fin (r - 1) × ιZ q) ≃ Fin (r - 1) × (Σ q, ιZ q) :=
          { toFun := fun x => (x.2.1, ⟨x.1, x.2.2⟩)
            invFun := fun y => ⟨y.2.1, (y.1, y.2.2)⟩
            left_inv := fun x => by rcases x with ⟨q, l', a⟩; rfl
            right_inv := fun y => by rcases y with ⟨l', q, a⟩; rfl }
        rw [Fintype.sum_equiv e
          (fun x : Σ q, Fin (r - 1) × ιZ q =>
            U (.inr x) (.inr ⟨d, l, j⟩) • basisClass (.inr x))
          (fun y : Fin (r - 1) × (Σ q, ιZ q) =>
            U (.inr ⟨y.2.1, y.1, y.2.2⟩) (.inr ⟨d, l, j⟩) •
              basisClass (.inr ⟨y.2.1, y.1, y.2.2⟩))
          (by intro x; rcases x with ⟨q, l', a⟩; rfl)]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single l]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [U]
        · intro l' _ hne
          apply Finset.sum_eq_zero
          intro b _
          simp [U, hne]
        · intro hl
          exact False.elim (hl (Finset.mem_univ l))
      rw [hright]
  obtain ⟨b, hb, -⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  have hb' : ∀ k : K, b k = basisClass k := by
    intro k
    exact hb k
  have hsum_basis : ∀ (U' : Matrix K K ℂ) (i j : K),
      (b.repr (∑ k : K, U' k i • basisClass k)) j = U' j i := by
    intro U' i j
    have h1 : b.repr (∑ k : K, U' k i • basisClass k) =
        ∑ k : K, U' k i • Finsupp.single k (1 : ℂ) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_smul, show basisClass k = b k from (hb k).symm, b.repr_self]
    rw [h1]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  have hU_matrix : ∀ i j : K, U j i =
      (LinearMap.toMatrix b b (action pt).toLinearMap) j i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have h := congrArg (fun x => (b.repr x) j) (hvec i)
    rw [hsum_basis U i j] at h
    rw [← hb' i] at h
    exact h.symm
  have hU_unit : IsUnit U := by
    have hUM : U = LinearMap.toMatrix b b (action pt).toLinearMap := by
      ext j i
      exact hU_matrix i j
    rw [hUM]
    exact isUnit_toMatrix_of_linearEquiv (R := ℂ) (M := ℂ ⊗[ℚ] VB) (K := K) b (action pt)
  have hU_par : ∀ i j : K, U i j ≠ 0 → p i = p j := by
    intro i j hij
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        change UX a b ≠ 0 at hij
        have hdeg := hUX_deg a b hij
        show (a.1 : ZMod 2) = (b.1 : ZMod 2)
        exact congrArg (fun n : ℕ => (n : ZMod 2)) hdeg
      | inr b =>
        change (0 : ℂ) ≠ 0 at hij
        exact (hij rfl).elim
    | inr a =>
      cases j with
      | inl b =>
        change (0 : ℂ) ≠ 0 at hij
        exact (hij rfl).elim
      | inr b =>
        rcases a with ⟨qa, la, aa⟩
        rcases b with ⟨qb, lb, ab⟩
        change (if la = lb then UZ ⟨qa, aa⟩ ⟨qb, ab⟩ else 0) ≠ 0 at hij
        by_cases hl : la = lb
        · rw [if_pos hl] at hij
          have hdeg := hUZ_deg ⟨qa, aa⟩ ⟨qb, ab⟩ hij
          show (qa : ZMod 2) = (qb : ZMod 2)
          exact congrArg (fun n : ℕ => (n : ZMod 2)) hdeg
        · rw [if_neg hl] at hij
          exact (hij rfl).elim
  have hunitColumn : ∀ iX₀ : ιX 0,
      bX 0 iX₀ = unitClass (TopCat.of (ComplexPoint X.over)) →
      ∀ i : K, U i (.inl ⟨0, iX₀⟩) =
        if i = .inl ⟨0, iX₀⟩ then 1 else 0 := by
    intro iX₀ hbX0
    let u0 : Cohomology ℚ TCX 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ TCX).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) TCX))
    let uvec : VXsum := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TCX k) 0 u0
    have hunit_eq : unitClass TCX = TopCat.singularCohomologyZeroOne (k := ℂ) TCX := by
      rw [TopCat.singularCohomologyZeroOne_def]
      rfl
    have hsymm_unit : (complexBettiToTauCeti TCX).symm
        (DirectSum.of HXf 0 (unitClass TCX)) =
        DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℂ TCX n) 0
          (AlgebraicTopology.Singular.cohomologyUnitZero ℂ TCX) := by
      apply (complexBettiToTauCeti TCX).injective
      rw [LinearEquiv.apply_symm_apply]
      simpa [TCX, hunit_eq] using
        (complexBettiToTauCeti_cohomologyUnitZero X).symm
    have hebc_unit : eulerBettiComparison X ((1 : ℂ) ⊗ₜ[ℚ] uvec) =
        DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℂ TCX n) 0
          (AlgebraicTopology.Singular.cohomologyUnitZero ℂ TCX) := by
      simpa [TCX, uvec, u0] using eulerBettiComparison_cohomologyUnitZero X
    have hbcx_unit : bCX ⟨0, iX₀⟩ = (1 : ℂ) ⊗ₜ[ℚ] uvec := by
      rw [hbCX 0 iX₀, hbX0]
      show (eulerBettiComparison X).symm ((complexBettiToTauCeti TCX).symm
        (DirectSum.of HXf 0 (unitClass TCX))) = (1 : ℂ) ⊗ₜ[ℚ] uvec
      rw [hsymm_unit, ← hebc_unit, LinearEquiv.symm_apply_apply]
    have hfixX : gX ((1 : ℂ) ⊗ₜ[ℚ] uvec) = (1 : ℂ) ⊗ₜ[ℚ] uvec := by
      let HXr := smoothProjectiveBettiHodgeStructure X.over
      have hu : (1 : ℂ) ⊗ₜ[ℚ] uvec ∈
          Offline.hodgeGroupComplexFixedSubspace VXsum HXr := by
        have hu0 : (1 : ℂ) ⊗ₜ[ℚ] uvec ∈ HXr.piece (0, 0) := by
          rw [smoothProjectiveBettiHodgeStructure_piece X.over]
          exact degreeZero_mem_componentwiseBettiHodgePiece X.over u0
        exact hodgeGroupDiagonalSpan_le_fixedSubspace VXsum HXr
          (Submodule.subset_span
            ⟨⟨uvec, (le_iSup (fun p : ℤ => HXr.piece (p, p)) 0) hu0⟩, rfl⟩)
      have hmem := (Offline.mem_hodgeGroupComplexFixedSubspace_iff VXsum HXr _).1 hu
        (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)
      simpa [gX, HXr] using hmem
    have hUX0 : ∀ a : Σ q, ιX q, UX a ⟨0, iX₀⟩ =
        if a = ⟨0, iX₀⟩ then 1 else 0 := by
      have hfix0 : gX (bCX ⟨0, iX₀⟩) = bCX ⟨0, iX₀⟩ := by
        rw [hbcx_unit, hfixX]
      dsimp [UX]
      exact toMatrix_apply_eq_delta_of_fix bCX gX ⟨0, iX₀⟩ hfix0
    exact blockMatrix_unit_column UX ⟨0, iX₀⟩ hUX0 U
      (fun a b => rfl) (fun b a => rfl)
  refine ⟨UX, UZ, hUX_unit, hUZ_unit, hUX_deg, hUZ_deg, ?_⟩
  exact ⟨hvec, hU_unit, hU_par, hunitColumn⟩

end HodgeAtoms
