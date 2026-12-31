module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.pairing_vanishing_of_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.transported_canonical_cup_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped CategoryTheory
open scoped TensorProduct
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A complex multilinear form is invariant under the weight action of a bigrading once it
vanishes on all tuples of homogeneous vectors of nonzero total weight. -/
private theorem multilinear_weight_invariant {W : Type*} [AddCommGroup W] [Module ℂ W]
    {cj : TauCeti.Hodge.Conjugation W} (D : CircleAction.Bigrading W cj) {m : ℕ}
    (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => W) ℂ)
    (h : ∀ (pq : Fin m → ℤ × ℤ) (x : Fin m → W), (∀ i, x i ∈ D.piece (pq i)) →
      ∑ i, ((pq i).1 - (pq i).2) ≠ 0 → F x = 0)
    (z : Circle) (α : Fin m → W) :
    F (fun i => D.complexWeightAction z (α i)) = F α := by
  classical
  let b := D.isInternal.collectedBasis
    (fun pq => Module.Basis.ofVectorSpace ℂ (D.piece pq))
  suffices hF : F.compLinearMap (fun _ => (D.complexWeightAction z).toLinearMap) = F from
    congrArg (fun G : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => W) ℂ => G α) hF
  refine Module.Basis.ext_multilinear (fun _ => b) fun v => ?_
  have hv : ∀ i, b (v i) ∈ D.piece (v i).1 :=
    fun i => D.isInternal.collectedBasis_mem _ (v i)
  change F (fun i => D.complexWeightAction z (b (v i))) = F (fun i => b (v i))
  have hact : (fun i => D.complexWeightAction z (b (v i))) =
      fun i => (z : ℂ) ^ ((v i).1.1 - (v i).1.2) • b (v i) :=
    funext fun i => CircleAction.Bigrading.complexWeightAction_apply_of_mem D z (hv i)
  rw [hact, MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  by_cases h0 : ∑ i, ((v i).1.1 - (v i).1.2) = 0
  · have hp : ∀ s : Finset (Fin m), ∏ i ∈ s, (z : ℂ) ^ ((v i).1.1 - (v i).1.2) =
        (z : ℂ) ^ (∑ i ∈ s, ((v i).1.1 - (v i).1.2)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (Circle.coe_ne_zero z)]
    rw [hp, h0, zpow_zero, one_smul]
  · rw [h (fun i => (v i).1) (fun i => b (v i)) hv h0, smul_zero]

/-- Rational-to-complex coefficient change is a ring homomorphism of total cohomology. -/
private theorem exists_totalCoefficientChange (T : TopCat.{0}) :
    ∃ J : OrdinaryCohomologyRing T ℚ →+* OrdinaryCohomologyRing T ℂ,
      ∀ (n : ℕ) (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
        J (DirectSum.of (fun k => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) k)) n x) =
          DirectSum.of (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) k)) n (rationalToComplexCohomology T n x) := by
  obtain ⟨-, hcup, hunit⟩ := rationalToComplex_pullback_cup_unit (𝟙 T)
  have hmul : ∀ (p q : ℕ)
      (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology T (p + q)
          (T.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
            (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
            (P := ModuleCat.of ℚ ℚ) (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b) =
        T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
          (rationalToComplexCohomology T p a) (rationalToComplexCohomology T q b) := by
    intro p q a b
    rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply,
      rationalToComplexCohomology_apply]
    exact hcup p q a b
  refine ⟨DirectSum.toSemiring
    (fun n => (DirectSum.of (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k)) n).comp (rationalToComplexCohomology T n)) ?_ ?_,
    fun n x => DirectSum.toSemiring_of _ _ _ _ _⟩
  · refine (congrArg (DirectSum.of (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k)) 0) ?_).trans (DirectSum.one_def _).symm
    exact (rationalToComplexCohomology_apply T 0 _).trans hunit
  · intro p q a b
    exact (congrArg (DirectSum.of (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k)) (p + q)) (hmul p q a b)).trans (DirectSum.of_mul_of _ _).symm

/-- A vector of the `(a, b)` piece of the canonical Hodge structure is zero, or `a` and `b`
are natural numbers and the vector is homogeneous of degree `a + b`. -/
private theorem canonicalPiece_homogeneous (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (ab : ℤ × ℤ)
    (x : ℂ ⊗[ℚ] (DirectSum ℕ fun d =>
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) d : Type)))
    (hx : x ∈ (canonicalRationalHodgeStructure X).piece ab) :
    x = 0 ∨ ∃ p q : ℕ, ab = ((p : ℤ), (q : ℤ)) ∧
      ∃ t : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint X)) (p + q) : Type),
        x = (DirectSum.lof ℚ ℕ
          (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint X)) d : Type)) (p + q)).baseChange ℂ t := by
  by_cases hab : 0 ≤ ab.1 ∧ 0 ≤ ab.2
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hab.1
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hab.2
    have hpq : ab = ((p : ℤ), (q : ℤ)) := Prod.ext hp hq
    refine Or.inr ⟨p, q, hpq, ?_⟩
    rw [hpq, canonicalRationalHodgeStructure_piece_nat] at hx
    obtain ⟨w, -, hw⟩ := hx
    have hmem : TwistInvariance.totalBettiToDeRham X x ∈
        LinearMap.range ((TwistInvariance.totalBettiToDeRham X).comp
          ((DirectSum.lof ℚ ℕ
            (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint X)) d : Type))
            (p + q)).baseChange ℂ)) := by
      rw [TwistInvariance.totalBettiToDeRham_degree_range]
      exact ⟨w, hw⟩
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, (TwistInvariance.totalBettiToDeRham_bijective X).1 ht.symm⟩
  · have hbot : (canonicalRationalHodgeStructure X).piece ab = ⊥ := ite_eq_right hab
    rw [hbot, Submodule.mem_bot] at hx
    exact Or.inl hx

/-- A form obtained by pairing an external cup product with a homology class that kills every
class vanishing on all `d`-dimensional smooth projective sources is invariant under the Hodge
circle action. -/
private theorem externalCupPairing_weight_invariant
    (Y P : SmoothProjectiveComplexVariety) (N m d : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom]
    (pr : Fin m → (P.over ⟶ Y.over))
    (c : Homology ℚ (TopCat.of (ComplexPoint P.over)) (2 * d))
    (hc : ∀ η : (TopCat.of (ComplexPoint P.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d),
      (∀ (Z : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Z.left]
        [SmoothOfRelativeDimension d Z.hom] [IsProjective Z.hom] (f : Z ⟶ P.over),
        TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * d) η = 0) →
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P.over)) (2 * d) η c = 0)
    [FiniteDimensional ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)]
    (D : RationalHodgeStructure (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (hD : D.piece = fun pq => ((canonicalRationalHodgeStructure Y.over).piece pq).map
      (LinearEquiv.baseChange ℚ ℂ _ _ (DirectSum.congrLinearEquiv fun d =>
        (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) d).toLinearEquiv)).toLinearMap)
    (φ : MultilinearMap (RingHom.id ℚ)
      (fun _ : Fin m => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) ℚ)
    (hφ : ∀ α, φ α =
      ((TopCat.of (ComplexPoint P.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
        (DirectSum.component ℚ ℕ (fun k => ↥((TopCat.of (ComplexPoint P.over)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) (2 * d)
          (externalCupProduct ℚ m (fun i => complexAnalytification.map (pr i)) α))).hom c)
    (z : Circle) (α : Fin m → ℂ ⊗[ℚ] OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    formStabilizerScalarExtension φ ℂ (fun i => D.complexWeightAction z (α i)) =
      formStabilizerScalarExtension φ ℂ α := by
  classical
  let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let TP : TopCat.{0} := TopCat.of (ComplexPoint P.over)
  let HQY : ℕ → Type := fun k =>
    ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
  let HCY : ℕ → Type := fun k =>
    ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
  let HQP : ℕ → Type := fun k =>
    ↥(TP.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
  let HCP : ℕ → Type := fun k =>
    ↥(TP.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
  let f : Fin m → (TP ⟶ TY) := fun i => complexAnalytification.map (pr i)
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y.over) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ (ComplexPoint Y.over))
  let nP := TopologicalSpace.dim P.over.left
  have : SmoothOfRelativeDimension nP P.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim P.over.left) P.over.hom)
  have : IsManifold 𝓘(ℝ, Fin nP → ℂ) ∞ (ComplexPoint P.over) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin nP → ℂ) ∞ (ComplexPoint P.over))
  obtain ⟨ψ, hψ, -, -, -, hψpiece, -⟩ := transportedCanonicalCupAdditive Y N
  obtain ⟨JP, hJP⟩ := exists_totalCoefficientChange TP
  have hpullQ : ∀ (i : Fin m) (k : ℕ) (x : HQY k),
      ordinaryCohomologyPullback ℚ (f i).hom (DirectSum.of HQY k x) =
        DirectSum.of HQP k (TopCat.singularCohomologyMap (f i) k x) := by
    intro i k x
    exact (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ (f i))
      (DirectSum.of HQY k x)).trans (DirectSum.lmap_of _ _ _)
  have hpullC : ∀ (i : Fin m) (k : ℕ) (x : HCY k),
      ordinaryCohomologyPullback ℂ (f i).hom (DirectSum.of HCY k x) =
        DirectSum.of HCP k (TopCat.singularCohomologyMap (f i) k x) := by
    intro i k x
    exact (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℂ (f i))
      (DirectSum.of HCY k x)).trans (DirectSum.lmap_of _ _ _)
  have hprod : ∀ (v : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      externalCupProduct ℂ m f v =
        (List.ofFn fun i => ordinaryCohomologyPullback ℂ (f i).hom (v i)).prod := by
    intro v
    rw [externalCupProduct_eq_def]
    rfl
  have hprodQ : ∀ (v : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
      externalCupProduct ℚ m f v =
        (List.ofFn fun i => ordinaryCohomologyPullback ℚ (f i).hom (v i)).prod := by
    intro v
    rw [externalCupProduct_eq_def]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : HCP (2 * d) →ₗ[ℂ] ℂ,
      ∀ ξ, E ξ = mixedKroneckerPairing ℂ TP (2 * d) ξ c :=
    ⟨{ toFun := fun ξ => mixedKroneckerPairing ℂ TP (2 * d) ξ c
       map_add' := fun a b => by rw [map_add, LinearMap.add_apply]
       map_smul' := fun r a => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] },
      fun _ => rfl⟩
  -- The complex form of the pairing on homogeneous insertions.
  have hbridge : ∀ (n : Fin m → ℕ) (y : ∀ i, ℂ ⊗[ℚ] HQY (n i)),
      formStabilizerScalarExtension φ ℂ
          (fun i => (DirectSum.lof ℚ ℕ HQY (n i)).baseChange ℂ (y i)) =
        E (DirectSum.component ℂ ℕ HCP (2 * d)
          (externalCupProduct ℂ m f
            (fun i => DirectSum.lof ℂ ℕ HCY (n i) (ψ (n i) (y i))))) := by
    intro n y
    let G : MultilinearMap (RingHom.id ℂ) (fun i => ℂ ⊗[ℚ] HQY (n i)) ℂ :=
      (E.comp (DirectSum.component ℂ ℕ HCP (2 * d))).compMultilinearMap
        ((externalCupProduct ℂ m f).compLinearMap
          (fun i => (DirectSum.lof ℂ ℕ HCY (n i)).comp (ψ (n i)).toLinearMap))
    let F' : MultilinearMap (RingHom.id ℂ) (fun i => ℂ ⊗[ℚ] HQY (n i)) ℂ :=
      (formStabilizerScalarExtension φ ℂ).compLinearMap
        (fun i => (DirectSum.lof ℚ ℕ HQY (n i)).baseChange ℂ)
    suffices hFG : F' = G from
      congrArg (fun M : MultilinearMap (RingHom.id ℂ) (fun i => ℂ ⊗[ℚ] HQY (n i)) ℂ => M y) hFG
    refine Module.Basis.ext_multilinear
      (fun i => (Module.Basis.ofVectorSpace ℚ (HQY (n i))).baseChange ℂ) fun v => ?_
    let h : ∀ i, HQY (n i) := fun i => Module.Basis.ofVectorSpace ℚ (HQY (n i)) (v i)
    simp only [Module.Basis.baseChange_apply]
    change formStabilizerScalarExtension φ ℂ
        (fun i => (DirectSum.lof ℚ ℕ HQY (n i)).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] h i)) =
      E (DirectSum.component ℂ ℕ HCP (2 * d)
        (externalCupProduct ℂ m f
          (fun i => DirectSum.lof ℂ ℕ HCY (n i) (ψ (n i) ((1 : ℂ) ⊗ₜ[ℚ] h i)))))
    have hl : (fun i => (DirectSum.lof ℚ ℕ HQY (n i)).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] h i)) =
        fun i => (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQY (n i) (h i) :=
      funext fun i => by rw [LinearMap.baseChange_tmul, DirectSum.lof_eq_of]
    have hψ1 : ∀ i, ψ (n i) ((1 : ℂ) ⊗ₜ[ℚ] h i) =
        rationalToComplexCohomology TY (n i) (h i) := by
      intro i
      rw [hψ, one_smul, rationalToComplexCohomology_apply]
    have hJ : externalCupProduct ℂ m f
          (fun i => DirectSum.lof ℂ ℕ HCY (n i) (ψ (n i) ((1 : ℂ) ⊗ₜ[ℚ] h i))) =
        JP (externalCupProduct ℚ m f (fun i => DirectSum.of HQY (n i) (h i))) := by
      rw [hprod, hprodQ, map_list_prod, List.map_ofFn]
      refine congrArg (fun w => (List.ofFn w).prod) (funext fun i => ?_)
      change ordinaryCohomologyPullback ℂ (f i).hom
          (DirectSum.lof ℂ ℕ HCY (n i) (ψ (n i) ((1 : ℂ) ⊗ₜ[ℚ] h i))) =
        JP (ordinaryCohomologyPullback ℚ (f i).hom (DirectSum.of HQY (n i) (h i)))
      rw [DirectSum.lof_eq_of, hψ1, hpullC, hpullQ, hJP,
        rationalToComplexCohomology_naturality]
    have hcomp : ∀ u : OrdinaryCohomologyRing (ComplexPoint P.over) ℚ,
        DirectSum.component ℂ ℕ HCP (2 * d) (JP u) =
          rationalToComplexCohomology TP (2 * d)
            (DirectSum.component ℚ ℕ HQP (2 * d) u) := by
      intro u
      induction u using DirectSum.induction_on with
      | zero =>
        rw [map_zero JP, map_zero, map_zero]
        exact (map_zero (rationalToComplexCohomology TP (2 * d))).symm
      | of k x =>
        rw [hJP]
        by_cases hk : k = 2 * d
        · subst hk
          have h1 : DirectSum.component ℂ ℕ HCP (2 * d)
              (DirectSum.of HCP (2 * d) (rationalToComplexCohomology TP (2 * d) x)) =
              rationalToComplexCohomology TP (2 * d) x := DirectSum.of_eq_same _ _
          have h2 : DirectSum.component ℚ ℕ HQP (2 * d) (DirectSum.of HQP (2 * d) x) = x :=
            DirectSum.of_eq_same _ _
          exact h1.trans (congrArg (rationalToComplexCohomology TP (2 * d)) h2.symm)
        · have h1 : DirectSum.component ℂ ℕ HCP (2 * d)
              (DirectSum.of HCP k (rationalToComplexCohomology TP k x)) = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)
          have h2 : DirectSum.component ℚ ℕ HQP (2 * d) (DirectSum.of HQP k x) = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)
          rw [h1, h2]
          exact (map_zero (rationalToComplexCohomology TP (2 * d))).symm
      | add a b ha hb =>
        rw [map_add JP, map_add, map_add, ha, hb]
        exact (map_add (rationalToComplexCohomology TP (2 * d)) _ _).symm
    rw [hl, formStabilizerScalarExtension_one_tmul, hJ, hcomp, hE,
      liebermanRationalStructurePairingCompatibility, mixedKroneckerPairing_rat_apply, hφ,
      eq_ratCast]
    rfl
  -- Homogeneous vectors of nonzero total weight pair to zero.
  refine multilinear_weight_invariant D (formStabilizerScalarExtension φ ℂ) ?_ z α
  intro ab x hx hw
  by_cases hx0 : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hx0
    exact (formStabilizerScalarExtension φ ℂ).map_coord_zero i hi
  have hdec : ∀ i, ∃ p q : ℕ, ab i = ((p : ℤ), (q : ℤ)) ∧
      ∃ y : ℂ ⊗[ℚ] HQY (p + q),
        x i = (DirectSum.lof ℚ ℕ HQY (p + q)).baseChange ℂ y ∧
        ψ (p + q) y ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint Y.over)).2 p q := by
    intro i
    have hxi := hx i
    rw [hD] at hxi
    obtain ⟨w, hw', hwx⟩ := hxi
    rcases canonicalPiece_homogeneous Y.over (ab i) w hw' with h0 | ⟨p, q, hab, t, ht⟩
    · exact absurd ⟨i, by rw [← hwx, h0, map_zero]⟩ hx0
    let cmp := (cochainModelComparison ℚ TY (p + q)).toLinearEquiv
    let y : ℂ ⊗[ℚ] HQY (p + q) := cmp.toLinearMap.baseChange ℂ t
    have hlin : (DirectSum.congrLinearEquiv fun d =>
          (cochainModelComparison ℚ TY d).toLinearEquiv).toLinearMap ∘ₗ
        DirectSum.lof ℚ ℕ (fun d => (Cohomology ℚ TY d : Type)) (p + q) =
        DirectSum.lof ℚ ℕ HQY (p + q) ∘ₗ cmp.toLinearMap := by
      refine LinearMap.ext fun a => ?_
      exact DirectSum.lmap_lof _ _ _
    have hxy : x i = (DirectSum.lof ℚ ℕ HQY (p + q)).baseChange ℂ y := by
      rw [← hwx, ht]
      change (LinearMap.baseChange ℂ (DirectSum.congrLinearEquiv fun d =>
          (cochainModelComparison ℚ TY d).toLinearEquiv).toLinearMap ∘ₗ
        LinearMap.baseChange ℂ
          (DirectSum.lof ℚ ℕ (fun d => (Cohomology ℚ TY d : Type)) (p + q))) t =
        (LinearMap.baseChange ℂ (DirectSum.lof ℚ ℕ HQY (p + q)) ∘ₗ
          LinearMap.baseChange ℂ cmp.toLinearMap) t
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hlin]
    refine ⟨p, q, hab, y, hxy, hψpiece p q y ?_⟩
    have hmem := hx i
    rw [hD, hxy] at hmem
    have hemb : (DirectSum.lof ℚ ℕ HQY (p + q)).baseChange ℂ y =
        TensorProduct.map LinearMap.id (DirectSum.lof ℚ ℕ HQY (p + q)) y := rfl
    rw [hemb, hab] at hmem
    exact hmem
  choose p q hab y hxy htype using hdec
  have hxfun : x = fun i => (DirectSum.lof ℚ ℕ HQY (p i + q i)).baseChange ℂ (y i) :=
    funext hxy
  rw [hxfun, hbridge (fun i => p i + q i) y]
  -- The product has Hodge type `(∑ p, ∑ q)`.
  let IsType : ℕ → ℕ → OrdinaryCohomologyRing (ComplexPoint P.over) ℂ → Prop := fun r s u =>
    ∃ η : HCP (r + s), η ∈ (deRhamClass (E := Fin nP → ℂ) (ComplexPoint P.over)).2 r s ∧
      u = DirectSum.of HCP (r + s) η
  have hcast : ∀ (a b : ℕ) (hab : a = b) (η : HCP a),
      DirectSum.of HCP b (hab ▸ η) = DirectSum.of HCP a η := by
    rintro a b rfl η
    rfl
  have hmul : ∀ (r s r' s' : ℕ) (u v : OrdinaryCohomologyRing (ComplexPoint P.over) ℂ),
      IsType r s u → IsType r' s' v → IsType (r + r') (s + s') (u * v) := by
    rintro r s r' s' u v ⟨η, hη, rfl⟩ ⟨η', hη', rfl⟩
    refine ⟨_, cup_mem_deRhamHodge (E := Fin nP → ℂ) (ComplexPoint P.over) r s r' s' η hη η' hη',
      ?_⟩
    exact (DirectSum.of_mul_of _ _).trans (hcast _ _ _ _).symm
  have hlist : ∀ (k : ℕ) (u : Fin k → OrdinaryCohomologyRing (ComplexPoint P.over) ℂ)
      (r s : Fin k → ℕ), (∀ i, IsType (r i) (s i) (u i)) →
      (∑ i, r i = 0 ∧ ∑ i, s i = 0 ∧ (List.ofFn u).prod = 1) ∨
        IsType (∑ i, r i) (∑ i, s i) (List.ofFn u).prod := by
    intro k
    induction k with
    | zero => intro u r s _; exact Or.inl ⟨by simp, by simp, by simp⟩
    | succ k ih =>
      intro u r s hu
      refine Or.inr ?_
      rw [Fin.sum_univ_succ r, Fin.sum_univ_succ s, List.ofFn_succ, List.prod_cons]
      rcases ih (fun i => u i.succ) (fun i => r i.succ) (fun i => s i.succ)
        (fun i => hu i.succ) with ⟨hr, hs, h1⟩ | ht
      · rw [hr, hs, h1, mul_one]
        exact hu 0
      · exact hmul _ _ _ _ _ _ (hu 0) ht
  have hfactor : ∀ i, IsType (p i) (q i)
      (ordinaryCohomologyPullback ℂ (f i).hom
        (DirectSum.lof ℂ ℕ HCY (p i + q i) (ψ (p i + q i) (y i)))) := by
    intro i
    refine ⟨TopCat.singularCohomologyMap (f i) (p i + q i) (ψ (p i + q i) (y i)), ?_, ?_⟩
    · exact holomorphic_pullback_mem_deRhamHodge P.over Y.over nP N (pr i) (p i) (q i)
        (ψ (p i + q i) (y i)) (htype i)
    · rw [DirectSum.lof_eq_of, hpullC]
  have hweight : ∑ i, ((ab i).1 - (ab i).2) = (∑ i, p i : ℕ) - (∑ i, q i : ℕ) := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hab i]
  rw [hweight] at hw
  rw [hprod]
  rcases hlist m _ p q hfactor with ⟨hr, hs, -⟩ | ⟨η, hη, hU⟩
  · exact absurd (by rw [hr, hs, sub_self]) hw
  rw [hU]
  have hkill : ∀ (k : ℕ) (r s : ℕ), r + s = k → k = 2 * d → r ≠ s →
      ∀ η : HCP (r + s), η ∈ (deRhamClass (E := Fin nP → ℂ) (ComplexPoint P.over)).2 r s →
      E (DirectSum.component ℂ ℕ HCP (2 * d) (DirectSum.of HCP (r + s) η)) = 0 := by
    intro k r s hrs hk hne η hη
    have key : ∀ (n : ℕ), n = 2 * d → ∀ ξ : HCP n,
        (∀ (Z : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Z.left]
          [SmoothOfRelativeDimension d Z.hom] [IsProjective Z.hom] (g : Z ⟶ P.over),
          TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap g)) n ξ = 0) →
        E (DirectSum.component ℂ ℕ HCP (2 * d) (DirectSum.of HCP n ξ)) = 0 := by
      rintro n rfl ξ hξ
      have hself : DirectSum.component ℂ ℕ HCP (2 * d) (DirectSum.of HCP (2 * d) ξ) = ξ :=
        DirectSum.of_eq_same _ _
      rw [hself, hE]
      exact hc ξ hξ
    refine key (r + s) (hrs.trans hk) η fun Z _ _ _ g => ?_
    exact holomorphic_pullback_type_vanishing Z P.over d nP g r s (by omega) η hη
  by_cases hdeg : (∑ i, p i) + (∑ i, q i) = 2 * d
  · exact hkill _ _ _ rfl hdeg (fun h => hw (by rw [h, sub_self])) η hη
  · have h0 : DirectSum.component ℂ ℕ HCP (2 * d)
        (DirectSum.of HCP ((∑ i, p i) + (∑ i, q i)) η) = 0 :=
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdeg)
    rw [h0, map_zero]

/-- Step of the algebraic cycle pairing: the scalar extension of the cycle pairing is
invariant under the complexified Hodge circle action, by the Hodge type of the
Poincare dual of an algebraic cycle. -/
@[blueprint "algebraic_cycle_pairing_weight_invariance"]
theorem algebraicCyclePairingWeightInvariance
    (Y P : SmoothProjectiveComplexVariety) (N m : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom] (hm : 0 < m)
    (pr : Fin m → (P.over ⟶ Y.over))
    (_hProduct : Nonempty (Limits.IsLimit
      (Limits.Fan.mk (f := fun _ : Fin m => Y.over) P.over pr)))
    (k : ℤ) :
    letI : IsLocallyNoetherian P.over.left := inferInstanceAs (IsLocallyNoetherian P.scheme)
    letI : LocallyOfFiniteType (P.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType P.structureMap)
    let TY := TopCat.of (ComplexPoint Y.over)
    let TP := TopCat.of (ComplexPoint P.over)
    let B (T : TopCat.{0}) (d : ℕ) : Type :=
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
    let H := DirectSum ℕ (B TY)
    let comp :
        (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    letI : FiniteDimensional ℚ H :=
      letI := ((geometricHodgeFacts).1 Y.over).1
      comp.finiteDimensional
    let A := ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k
    let evaluate (k : ℤ) :
        (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k) →
        DirectSum ℕ (B TP) → ℚ :=
      match k with
      | .negSucc _ => fun _ _ => 0
      | .ofNat d => fun a v =>
        if d ≤ m * N then
          (TP.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
            (DirectSum.component ℚ ℕ (B TP) (2 * d) v)).hom
              (projectiveCycleClass P.over (Int.ofNat d) a)
        else 0
    ∀ (D : RationalHodgeStructure H)
        (Φ : A →ₗ[ℚ] MultilinearMap (RingHom.id ℚ) (fun _ : Fin m => H) ℚ),
      D.piece = (fun pq =>
        ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) →
      (∀ (a : A) (α : Fin m → H), Φ a α =
        evaluate k a (externalCupProduct ℚ m (fun i => complexAnalytification.map (pr i)) α)) →
      ∀ (a : A) (z : Circle) (α : Fin m → ℂ ⊗[ℚ] H),
        let ΦC := formStabilizerScalarExtension (Φ a) ℂ
        ΦC (fun i => D.complexWeightAction z (α i)) = ΦC α := by
  let : IsLocallyNoetherian P.over.left := inferInstanceAs (IsLocallyNoetherian P.scheme)
  let : LocallyOfFiniteType (P.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (LocallyOfFiniteType P.structureMap)
  let : FiniteDimensional ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :=
    let := ((geometricHodgeFacts).1 Y.over).1
    (DirectSum.congrLinearEquiv fun d =>
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) d).toLinearEquiv).finiteDimensional
  refine fun D Φ hD hΦ a z α => ?_
  -- In negative degrees, or above the dimension of the product, the pairing is zero.
  have hzero : (∀ β, Φ a β = 0) → formStabilizerScalarExtension (Φ a) ℂ
      (fun i => D.complexWeightAction z (α i)) = formStabilizerScalarExtension (Φ a) ℂ α := by
    intro h0
    refine externalCupPairing_weight_invariant Y P N m 0 pr 0
      (fun _ _ => map_zero _) D hD (Φ a) (fun β => ?_) z α
    exact (h0 β).trans (map_zero _).symm
  cases k with
  | negSucc n => exact hzero fun β => hΦ a β
  | ofNat d =>
    by_cases hd : d ≤ m * N
    · refine externalCupPairing_weight_invariant Y P N m d pr
        (projectiveCycleClass P.over (Int.ofNat d) a)
        (fun η hη => mixedKroneckerPairing_projectiveCycleClass_eq_zero P.over d η hη a)
        D hD (Φ a) (fun β => ?_) z α
      exact (hΦ a β).trans (ite_eq_left hd)
    · exact hzero fun β => (hΦ a β).trans (ite_eq_right hd)

end HodgeAtoms
