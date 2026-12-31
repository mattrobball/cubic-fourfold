module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.unit_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open AlgebraicTopology.Singular

/-- The Betti comparison of the finite-slice telescope: between the `TopCat`-style
singular cohomology and the `Singular` API, degreewise. -/
noncomputable def bettiEquiv (T : TopCat.{0}) (n : ℕ) :
    T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n ≃ₗ[ℂ]
      Singular.Cohomology ℂ T n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
    (bettiHcCochainIso ℂ T)).toLinearEquiv

/-- `bettiEquiv` is the inverse of the homology isomorphism underlying
`cochainModelComparison`. -/
theorem bettiEquiv_eq_cochainModel_symm (T : TopCat.{0}) (n : ℕ) :
    bettiEquiv T n = (cochainModelComparison ℂ T n).symm.toLinearEquiv := by
  rw [cochainModelComparison_eq_homologyMapIso]
  rfl

/-- The Tau Ceti degree-zero unit class goes to HodgeConjecture's degree-zero unit
class. -/
theorem bettiEquiv_singularCohomologyZeroOne (T : TopCat.{0}) :
    bettiEquiv T 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) =
      Singular.cohomologyUnitZero ℂ T := by
  rw [bettiEquiv_eq_cochainModel_symm]
  exact cochainModelComparison_symm_singularCohomologyZeroOne ℂ T

/-- The rational cochain model comparison commutes with pullback, with complex coefficients. -/
theorem complexCochainModelComparison_naturality {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (a : Singular.Cohomology ℂ Y n) :
    (cochainModelComparison ℂ X n).hom (Singular.cohomologyMap ℂ n f a) =
      TopCat.singularCohomologyMap f n ((cochainModelComparison ℂ Y n).hom a) := by
  let E (T : TopCat.{0}) := (bettiHcCochainIso ℂ T).symm
  have hsq : singularCochainComplexMap ℂ f ≫ (E X).hom =
      (E Y).hom ≫ TopCat.singularCochainComplexMap f := by
    ext
    rfl
  change ((HomologicalComplex.homologyMap (singularCochainComplexMap ℂ f) n) ≫
      HomologicalComplex.homologyMap (E X).hom n) a =
    (HomologicalComplex.homologyMap (E Y).hom n ≫
      HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap f) n) a
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsq]

/-- The homology isomorphism underlying `cochainModelComparison` sends HodgeConjecture's
degree-zero unit class to the Tau Ceti degree-zero unit class. -/
theorem cochainModelComparison_hom_one (T : TopCat.{0}) :
    (cochainModelComparison ℂ T 0).hom (Singular.cohomologyUnitZero ℂ T) =
      TopCat.singularCohomologyZeroOne (k := ℂ) T := by
  have h := cochainModelComparison_symm_singularCohomologyZeroOne ℂ T
  have h2 := congrArg (cochainModelComparison ℂ T 0).toLinearEquiv h
  simpa using h2.symm

/-- The degree-zero unit class pulls back to the degree-zero unit class along any map
of topological spaces. -/
theorem cohomologyMap_cohomologyUnitZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Singular.cohomologyMap ℂ 0 f (Singular.cohomologyUnitZero ℂ Y) =
      Singular.cohomologyUnitZero ℂ X := by
  have hn := complexCochainModelComparison_naturality 0 f (Singular.cohomologyUnitZero ℂ Y)
  rw [cochainModelComparison_hom_one Y,
    TauCeti.singularCohomologyMap_singularCohomologyZeroOne f,
    ← cochainModelComparison_hom_one X,
    ← CategoryTheory.Iso.toLinearEquiv_apply,
    ← CategoryTheory.Iso.toLinearEquiv_apply] at hn
  exact (cochainModelComparison ℂ X 0).toLinearEquiv.injective hn

/-- The pullback of singular cohomology along a homeomorphism is a linear equivalence. It
is the map which appears in `targetZ` of the finite-slice telescope. -/
noncomputable def overIsoCohomologyEquiv {Y Z : Over (Spec (CommRingCat.of ℂ))} (e : Y ≅ Z)
    (n : ℕ) :
    Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z)) n ≃ₗ[ℂ]
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y)) n := by
  classical
  let f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
    TopCat.ofHom (Point.continuousMap e.hom)
  let g : TopCat.of (ComplexPoint Z) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom (Point.continuousMap e.inv)
  have h1 : g ≫ f = 𝟙 _ := by
    have hcont : (Point.continuousMap e.hom).comp (Point.continuousMap e.inv) =
        ContinuousMap.id (Point ℂ Z) := by
      ext z
      show Over.Hom.left ((z ≫ e.inv) ≫ e.hom) = Over.Hom.left z
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    dsimp [g, f]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  have h2 : f ≫ g = 𝟙 _ := by
    have hcont : (Point.continuousMap e.inv).comp (Point.continuousMap e.hom) =
        ContinuousMap.id (Point ℂ Y) := by
      ext z
      show Over.Hom.left ((z ≫ e.hom) ≫ e.inv) = Over.Hom.left z
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    dsimp [g, f]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  exact LinearEquiv.ofLinearMap (Singular.cohomologyMap ℂ n f) (Singular.cohomologyMap ℂ n g)
    (by rw [← Singular.cohomologyMap_comp, h2, Singular.cohomologyMap_id])
    (by rw [← Singular.cohomologyMap_comp, h1, Singular.cohomologyMap_id])

/-- The underlying linear map of `overIsoCohomologyEquiv` is the pullback of cohomology. -/
theorem overIsoCohomologyEquiv_apply {Y Z : Over (Spec (CommRingCat.of ℂ))} (e : Y ≅ Z)
    (n : ℕ) (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z)) n) :
    overIsoCohomologyEquiv e n x =
      Singular.cohomologyMap ℂ n (TopCat.ofHom (Point.continuousMap e.hom)) x := by
  rw [overIsoCohomologyEquiv]
  exact congrFun (LinearEquiv.coe_ofLinearMap _ _ _ _) x

/-- The pullback of the unit along an isomorphism over `ℂ` is the unit. -/
theorem overIsoCohomologyEquiv_unit {Y Z : Over (Spec (CommRingCat.of ℂ))} (e : Y ≅ Z) :
    overIsoCohomologyEquiv e 0
      (bettiEquiv (TopCat.of (ComplexPoint Z)) 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z)))) =
      Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y)) := by
  rw [bettiEquiv_singularCohomologyZeroOne, overIsoCohomologyEquiv_apply]
  exact cohomologyMap_cohomologyUnitZero (TopCat.ofHom (Point.continuousMap e.hom))

/-- Push a degree-wise decomposition basis forward through an equivalence of summands;
the resulting family is a basis, with elements pushed componentwise. -/
theorem directSumBasis_of_equiv {ι : ℕ → Type}
    (M N : ℕ → Type) [∀ q, AddCommGroup (M q)] [∀ q, Module ℂ (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module ℂ (N q)]
    (e : ∀ q, M q ≃ₗ[ℂ] N q)
    (b : ∀ q, Module.Basis (ι q) ℂ (M q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (DirectSum ℕ N),
      ∀ i, B i = DirectSum.of N i.1 (e i.1 (b i.1 i.2)) := by
  obtain ⟨B, hB⟩ := directSum_basis_of ι N (fun q => (b q).map (e q))
  exact ⟨B, fun i => (hB i).trans
    (congrArg (DirectSum.of N i.1) (Module.Basis.map_apply (b i.1) (e i.1) i.2))⟩

/-- The Betti basis of the `TopCat`-style singular cohomology, pushed into the `Singular`
API, is a basis. -/
theorem betti_basis_exists {ι : ℕ → Type} (T : TopCat.{0})
    (b : ∀ q, Module.Basis (ι q) ℂ (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ T n),
      ∀ i, B i = DirectSum.of _ i.1 (bettiEquiv T i.1 (b i.1 i.2)) :=
  directSumBasis_of_equiv _ _ (bettiEquiv T) b

/-- The Betti basis of the singular cohomology of the source of an isomorphism over `ℂ`,
pulled back into the target, is a basis. -/
theorem betti_basis_exists_of_iso {ι : ℕ → Type} {Y Z : Over (Spec (CommRingCat.of ℂ))}
    (e : Y ≅ Z)
    (b : ∀ q, Module.Basis (ι q) ℂ ((TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint Y)) n),
      ∀ i, B i = DirectSum.of _ i.1 ((overIsoCohomologyEquiv e i.1)
        (bettiEquiv (TopCat.of (ComplexPoint Z)) i.1 (b i.1 i.2))) :=
  directSumBasis_of_equiv _ _ (fun q => (bettiEquiv _ q).trans (overIsoCohomologyEquiv e q)) b

/-- Every degree-zero singular cohomology class on a path-connected space is a scalar
multiple of the Tau Ceti unit class. -/
theorem exists_smul_of_zero_one (T : TopCat.{0}) [PathConnectedSpace T]
    (m : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :
    ∃ r : ℂ, m = r • T.singularCohomologyZeroOne (k := ℂ) := by
  obtain ⟨r, hr⟩ := Singular.exists_smul_cohomologyUnitZero ℂ T (bettiEquiv T 0 m)
  refine ⟨r, (bettiEquiv T 0).injective ?_⟩
  rw [map_smul, bettiEquiv_singularCohomologyZeroOne]
  exact hr.symm

/-- The Tau Ceti degree-zero unit class is nonzero. -/
theorem singularCohomologyZeroOne_ne_zero (T : TopCat.{0}) [PathConnectedSpace T] :
    TopCat.singularCohomologyZeroOne (k := ℂ) T ≠ 0 := by
  intro h0
  have hu := Singular.cohomologyUnitZero_ne_zero ℂ T
  apply hu
  rw [← bettiEquiv_singularCohomologyZeroOne T, h0]
  simp

/-- Any two members of a basis spanned by a single nonzero element coincide: both are
scalar multiples of it, and the basis is linearly independent. -/
theorem eq_of_basis_of_span_singleton {ι : Type*}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (u : M)
    (hspan : ∀ m : M, ∃ r : ℂ, m = r • u)
    (i j : ι) : i = j := by
  classical
  have bne : ∀ k : ι, b k ≠ 0 := by
    intro k hb
    have hk := congrArg b.repr hb
    rw [Module.Basis.repr_self, map_zero] at hk
    exact one_ne_zero (Finsupp.single_eq_zero.mp hk)
  obtain ⟨ri, hri⟩ := hspan (b i)
  obtain ⟨rj, hrj⟩ := hspan (b j)
  have hri0 : ri ≠ 0 := fun h => bne i (by rw [hri, h, zero_smul])
  have hrj0 : rj ≠ 0 := fun h => bne j (by rw [hrj, h, zero_smul])
  have hrel : rj • b i = ri • b j := by
    rw [hri, hrj, smul_smul, smul_smul, mul_comm rj ri]
  by_contra hne
  have hsum_eq : (∑ k ∈ ({i, j} : Finset ι), (if k = i then rj else -ri) • b k) =
      (0 : M) := by
    rw [Finset.sum_pair (by simp [hne]), ite_eq_left rfl, ite_eq_right (Ne.symm hne),
      neg_smul, hrel, add_neg_cancel]
  have hli := linearIndependent_iff'ₛ.mp b.linearIndependent {i, j} _ (fun _ => 0)
    (by rw [hsum_eq]; simp) i (Finset.mem_insert_self i {j})
  rw [ite_eq_left rfl] at hli
  exact hrj0 hli

/-- In a basis of homogeneous classes indexed by `Fin (L + 1)` over a path-connected
space, starting with the rational cohomology unit, the zeroth index has degree zero. -/
theorem degree_zero_of_unit {T : TopCat.{0}} [PathConnectedSpace T] {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ (⨁ n : ℕ, Singular.Cohomology ℚ T n))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ T)) : e 0 = 0 := by
  obtain ⟨a, ha⟩ := hφ 0
  rw [hunit] at ha
  by_cases h : e 0 = 0
  · exact h
  · exfalso
    have hcomp := congrArg (fun s => s 0) ha
    rw [DirectSum.of_eq_of_ne _ _ _ (fun he => h he.symm),
      DirectSum.of_eq_same] at hcomp
    exact Singular.cohomologyUnitZero_ne_zero ℚ T hcomp

/-- The zeroth vector of the first quantum Poincaré basis of a basis starting with the
rational cohomology unit is complex coefficients extended from that unit. -/
theorem quantumPoincareBasis_fst_zero_eq_of_unit
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let T := TopCat.of (ComplexPoint Y.over)
    (quantumPoincareBasis Y φ).1 0 =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
  intro T
  have hcomp : ∀ (K : Type) [Field K],
      (cochainModelComparison K T 0).toLinearEquiv
        (Singular.cohomologyUnitZero K T) =
      TopCat.singularCohomologyZeroOne (k := K) T := by
    intro K _instK
    have h := cochainModelComparison_symm_singularCohomologyZeroOne K T
    have h2 := congrArg (cochainModelComparison K T 0).toLinearEquiv h
    simpa using h2.symm
  have hraw : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
        (ComplexShape.up ℕ) 0).mapIso (bettiHcCochainIso ℚ T).symm).toLinearEquiv
      (Singular.cohomologyUnitZero ℚ T) =
      TopCat.singularCohomologyZeroOne (k := ℚ) T := by
    have h := hcomp ℚ
    rw [cochainModelComparison_eq_homologyMapIso] at h
    exact h
  have hlift : (DirectSum.congrLinearEquiv fun k : ℕ =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
      (φ 0) =
      DirectSum.of _ 0 ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
        (TopCat.singularCohomologyZeroOne (k := ℚ) T)) := by
    rw [hunit]
    refine Eq.trans (HodgeAtoms.congrLinearEquiv_of _ 0 _) ?_
    exact congrArg (DirectSum.of _ 0) (congrArg _ hraw)
  have hcoeffUnit : (complexCoefficients (ComplexPoint Y.over) 0).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
          (TopCat.singularCohomologyZeroOne (k := ℚ) T)) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ T).1).inv.hom
        (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
    have h := complexCoefficients_cupPower_zero Y.over
      (0 : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2)
    have hpow : (singularCohomologyCupPower (TopCat.of (ComplexPoint Y.over))
          (0 : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2)).1 0 =
        TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of (ComplexPoint Y.over)) :=
      (singularCohomologyCupPower _ _).2.1.trans
        (TopCat.singularCohomologyZeroOne_def (k := ℚ) _).symm
    rw [hpow] at h
    exact h
  have hcoeff : (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
        ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ 0
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
            (TopCat.singularCohomologyZeroOne (k := ℚ) T))) =
      DirectSum.of _ 0 ((complexCoefficients (ComplexPoint Y.over) 0).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
          (TopCat.singularCohomologyZeroOne (k := ℚ) T))) := by
    rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2]
    simp [DirectSum.lmap_of]
  have hULift : complexPointULiftToBetti Y.over
        (DirectSum.of _ 0 (((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
            (ComplexShape.up ℕ) 0).mapIso (singularCochainULiftIso ℂ T).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) T))) =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
    refine Eq.trans (HodgeAtoms.congrLinearEquiv_of _ 0 _) ?_
    exact congrArg (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0)
      (unitClass_comparison Y)
  have stepA : complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.congrLinearEquiv fun k : ℕ =>
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
              (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
            (φ 0))) =
      complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ 0
            ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
              (TopCat.singularCohomologyZeroOne (k := ℚ) T)))) :=
    congrArg _ (congrArg _ (congrArg (fun x => (1 : ℂ) ⊗ₜ[ℚ] x) hlift))
  have hq0 : (quantumPoincareBasis Y φ).1 0 =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
    refine Eq.trans (quantumPoincareBasis_fst_apply Y φ 0) ?_
    refine Eq.trans stepA ?_
    refine Eq.trans (congrArg _ hcoeff) ?_
    refine Eq.trans ?_ hULift
    exact congrArg (fun y => complexPointULiftToBetti Y.over (DirectSum.of _ 0 y)) hcoeffUnit
  exact hq0

end HodgeAtoms
