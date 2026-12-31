module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.ENat
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.RingTheory.TensorProduct.IsDomain
@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- A rational sheaf cohomology class in `H^{2p}(V(ℂ); ℚ)` whose complexified Tau Ceti singular
cohomology class lies in the smooth-form Hodge component `H^{p,p}(V(ℂ))` belongs to
`hodgeClasses ℚ V.over p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_membership_from_smooth_component"]
theorem hodge_membership_from_smooth_component
    (V : SmoothProjectiveComplexVariety) (p : ℕ)
    (α : H^(2 * p)(V.over; ℚ)) :
    let d : ℕ := TopologicalSpace.dim V.over.left
    letI : SmoothOfRelativeDimension d V.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left) V.over.hom)
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint V.over) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint V.over))
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
      fun U => openParacompactSpace V.over U
    let T : TopCat.{0} := TopCat.of (ComplexPoint V.over)
    let α_sing : AlgebraicTopology.Singular.Cohomology ℚ T (2 * p) :=
      rationalCohomologyLinearEquivSingularCohomology V.over (2 * p) α
    let α_TC_Q : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p) :=
      (cochainModelComparison ℚ T (2 * p)).hom.hom α_sing
    let α_HC : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) (2 * p)).obj (Opposite.op T) :=
      (@complexCoefficients.{0} (ComplexPoint V.over) inferInstance (2 * p)).1.1
        ((actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * p)).symm.hom.hom α_TC_Q)
    let α_TC : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * p) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (2 * p)).mapIso
        (singularCochainULiftIso ℂ T).1).hom.hom α_HC
    α_TC ∈ (show p + p = 2 * p by omega) ▸
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint V.over)).2 p p →
      α ∈ hodgeClasses ℚ V.over p := by
  intro d T α_sing α_TC_Q α_HC α_TC hα_TC
  let : SmoothOfRelativeDimension d V.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left) V.over.hom)
  let : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
    fun U => openParacompactSpace V.over U
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint V.over) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint V.over))
  have h2pp : p + p = 2 * p := by omega
  let H : Type := ⨁ r : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T r : Type)
  let HQ : ℕ → Type := fun r =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) r).obj (Opposite.op T)
  let HC : ℕ → Type := fun r =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T)
  let : ∀ r, Module ℚ (HC r) := fun r => Module.compHom (HC r) (algebraMap ℚ ℂ)
  let liftRational := DirectSum.congrLinearEquiv fun r : ℕ =>
    (cochainModelComparison ℚ (TopCat.of V.analyticPoint) r).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso V.over ℚ r).symm.toLinearEquiv
  let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
    (liftRational.baseChange ℚ ℂ _ _).trans
      (smoothProjectiveTotalBettiCoefficientComparison V.over).1
  let t : ℂ ⊗[ℚ] H :=
    (1 : ℂ) ⊗ₜ[ℚ]
      DirectSum.lof ℚ ℕ (fun r => (AlgebraicTopology.Singular.Cohomology ℚ T r : Type))
        (2 * p) α_sing
  have het : e t = DirectSum.lof ℂ ℕ HC (2 * p) α_HC := by
    dsimp only [e, t, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    rw [(smoothProjectiveTotalBettiCoefficientComparison V.over).2 1 _]
    rw [one_smul]
    have h1 : liftRational
        (DirectSum.lof ℚ ℕ (fun r => (AlgebraicTopology.Singular.Cohomology ℚ T r : Type))
          (2 * p) α_sing) =
        DirectSum.lof ℚ ℕ HQ (2 * p)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * p)).symm.hom.hom α_TC_Q) :=
      DirectSum.lmap_lof
        (fun r : ℕ =>
          (((cochainModelComparison ℚ (TopCat.of V.analyticPoint) r).toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso V.over ℚ r).symm.toLinearEquiv).toLinearMap :
            (AlgebraicTopology.Singular.Cohomology ℚ T r : Type) →ₗ[ℚ] HQ r))
        (2 * p) α_sing
    rw [h1]
    exact DirectSum.lmap_lof
      (fun r => (@complexCoefficients.{0} (ComplexPoint V.over) inferInstance r).1.1)
      (2 * p) _
  have hα_HC_mem : α_HC ∈ h2pp ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p := by
    have hgen : ∀ (n : ℕ) (hn : p + p = n) (z : HC n),
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom.hom z) ∈
          hn ▸ (deRhamClass (E := Fin d → ℂ) (ComplexPoint V.over)).2 p p →
        z ∈ hn ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p := by
      rintro _ rfl z hz
      refine ⟨_, hz, ?_⟩
      exact congrArg (fun f => f z) (congrArg ModuleCat.Hom.hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + p)).mapIso
          (singularCochainULiftIso ℂ T).1).hom_inv_id))
    exact hgen (2 * p) h2pp α_HC hα_TC
  have het_mem : e t ∈
      (hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p).map
        (DirectSum.lof ℂ ℕ HC (p + p)) := by
    rw [het]
    have hgen : ∀ (n : ℕ) (hn : p + p = n) (z : HC n),
        z ∈ hn ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p →
        DirectSum.lof ℂ ℕ HC n z ∈
          (hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p).map
            (DirectSum.lof ℂ ℕ HC (p + p)) := by
      rintro _ rfl z hz
      exact Submodule.mem_map_of_mem hz
    exact hgen (2 * p) h2pp α_HC hα_HC_mem
  have hpiece_eq :
      ((TwistInvariance.smoothProjectiveBettiHodgeStructure V.over).piece ((p : ℤ), (p : ℤ))).map
          e.toLinearMap =
        (hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint V.over) p p).map
          (DirectSum.lof ℂ ℕ HC (p + p)) := by
    have hp := hodgeWeightSpaces_pieces V (p : ℤ) (p : ℤ)
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg p, Int.natCast_nonneg p⟩ h)] at hp
    simpa only [Int.toNat_natCast] using hp
  have ht_mem_D :
      t ∈ (TwistInvariance.smoothProjectiveBettiHodgeStructure V.over).piece ((p : ℤ), (p : ℤ)) := by
    rw [← hpiece_eq] at het_mem
    obtain ⟨s, hs, hse⟩ := het_mem
    exact (e.injective hse) ▸ hs
  have ht_mem_canon :
      t ∈ (canonicalRationalHodgeStructure V.over).piece ((p : ℤ), (p : ℤ)) := by
    change t ∈ TwistInvariance.componentwiseBettiHodgePiece V.over ((p : ℤ), (p : ℤ)) at ht_mem_D
    simp only [TwistInvariance.componentwiseBettiHodgePiece, Submodule.mem_iInf] at ht_mem_D
    have hmem := ht_mem_D V.over (𝟙 V.over)
      (inferInstance : IsOpenImmersion (CommaMorphism.left (𝟙 V.over)))
      (inferInstance : IsClosedImmersion (CommaMorphism.left (𝟙 V.over)))
      (inferInstance : AlgebraicGeometry.IsIntegral V.over.left)
      (inferInstance : Smooth V.over.hom)
      (inferInstance : IsProjective V.over.hom)
    rw [Submodule.mem_comap] at hmem
    have hid : (DirectSum.lmap (fun r : ℕ =>
          AlgebraicTopology.Singular.cohomologyMap ℚ r
            (TopCat.ofHom (Point.continuousMap (𝟙 V.over))))).baseChange ℂ t = t := by
      have hmap_id : ∀ r : ℕ,
          AlgebraicTopology.Singular.cohomologyMap ℚ r
            (TopCat.ofHom (Point.continuousMap (𝟙 V.over))) = LinearMap.id := by
        intro r
        have htop : TopCat.ofHom (Point.continuousMap (𝟙 V.over)) = 𝟙 T := by
          ext z
          rfl
        rw [htop]
        exact AlgebraicTopology.Singular.cohomologyMap_id ℚ T r
      have hlmap : DirectSum.lmap (fun r : ℕ =>
            AlgebraicTopology.Singular.cohomologyMap ℚ r
              (TopCat.ofHom (Point.continuousMap (𝟙 V.over)))) = LinearMap.id := by
        apply DirectSum.linearMap_ext ℚ
        intro r
        ext y
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, hmap_id r, LinearMap.id_apply]
      rw [hlmap, LinearMap.baseChange_id]
      rfl
    set_option maxRecDepth 2000 in
    exact hid ▸ hmem
  have htdr : TwistInvariance.totalBettiToDeRham V.over t =
      DirectSum.lof ℂ ℕ (fun r => DeRhamHypercohomology V.over (r : ℤ)) (2 * p)
        (fieldToDeRhamCohomology ℚ V.over (2 * p) α) := by
    dsimp only [t, T]
    rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul]
    congr 1
    simp only [α_sing, LinearEquiv.symm_apply_apply]
    rfl
  change t ∈ (if 0 ≤ (p : ℤ) ∧ 0 ≤ (p : ℤ) then
      ((hodgePiece V.over (p : ℤ) (p : ℤ) (((p : ℤ) + (p : ℤ)).toNat : ℤ)).map
        (DirectSum.lof ℂ ℕ (fun r => DeRhamHypercohomology V.over (r : ℤ))
          ((p : ℤ) + (p : ℤ)).toNat)).comap (TwistInvariance.totalBettiToDeRham V.over)
    else ⊥) at ht_mem_canon
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg p, Int.natCast_nonneg p⟩ h),
    Submodule.mem_comap, htdr] at ht_mem_canon
  have hnat : ((p : ℤ) + (p : ℤ)).toNat = 2 * p := by omega
  have hgen : ∀ (n : ℕ) (hn : n = 2 * p)
      (z : DeRhamHypercohomology V.over ((2 * p : ℕ) : ℤ)),
      DirectSum.lof ℂ ℕ (fun r => DeRhamHypercohomology V.over (r : ℤ)) (2 * p) z ∈
        (hodgePiece V.over (p : ℤ) (p : ℤ) (n : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun r => DeRhamHypercohomology V.over (r : ℤ)) n) →
      z ∈ hodgePiece V.over (p : ℤ) (p : ℤ) ((2 * p : ℕ) : ℤ) := by
    rintro _ rfl z ⟨w, hw, hwe⟩
    have hcomp := congrArg
      (DirectSum.component ℂ ℕ (fun r => DeRhamHypercohomology V.over (r : ℤ)) (2 * p)) hwe
    simp only [DirectSum.component.lof_self] at hcomp
    exact hcomp ▸ hw
  exact hgen _ hnat _ ht_mem_canon

end HodgeAtoms
