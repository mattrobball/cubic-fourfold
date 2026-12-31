module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A constant-rank stack module with zero small étale realization has rank zero at every
point of every test scheme. -/
theorem stackFiniteLocallyFree_rank_eq_zero_of_toEtale_isZero
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (M.pullback x).rank t = r)
    (hZero : IsZero (stackFiniteLocallyFree_toEtale M))
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    (M.pullback x).rank t = 0 := by
  have hEtaleId : 𝟙 (stackFiniteLocallyFree_toEtale M) = 0 :=
    (IsZero.iff_id_eq_zero _).mp hZero
  have hPullback :
      (Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap (𝟙 M.carrier))) = 0 := by
    letI := (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base))).isLeftAdjoint
    simp only [stackFiniteLocallyFree_toEtaleMap_id, hEtaleId, Functor.map_zero]
  have hHomZero : stackFiniteLocallyFree_pullbackHom (𝟙 M.carrier) x = 0 :=
    (etalePullback_toEtaleMap_eq_zero_iff Y hY hM hM (𝟙 M.carrier) x).mp hPullback
  have hIdZero : 𝟙 (M.pullback x) = 0 := by
    rw [← stackFiniteLocallyFree_pullbackHom_id M x]
    exact hHomZero
  have hObjIdZero : 𝟙 (M.pullback x).obj = 0 := by
    have h := congrArg (fun f : M.pullback x ⟶ M.pullback x => f.hom) hIdZero
    simpa only [CategoryTheory.ObjectProperty.FullSubcategory.id_hom,
      CategoryTheory.ObjectProperty.zero_hom] using h
  have hObjZero : IsZero (M.pullback x).obj :=
    (IsZero.iff_id_eq_zero _).mpr hObjIdZero
  exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp hObjZero t

/-- An isomorphism of small étale realizations lifts to a carrier isomorphism even when the two
sources have different constant ranks. -/
def etaleIso_carrierIsoVar {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (e : stackFiniteLocallyFree_toEtale M ≅ stackFiniteLocallyFree_toEtale N) :
    M.carrier ≅ N.carrier where
  hom := etaleMap_carrierMap Y hY M N hM hN e.hom
  inv := etaleMap_carrierMap Y hY N M hN hM e.inv
  hom_inv_id := by
    rw [← etaleMap_carrierMap_comp, e.hom_inv_id, etaleMap_carrierMap_id]
  inv_hom_id := by
    rw [← etaleMap_carrierMap_comp, e.inv_hom_id, etaleMap_carrierMap_id]

/-- The degree-zero character-weight Euler factor is the zeroth Chern operation. -/
theorem characterWeightEulerFactor_zero {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    characterWeightEulerFactor X V 0 χ =
      equivariantChowHomogeneousOperation X 0 (equivariantChowChernClass X V 0) := by
  simp [characterWeightEulerFactor]

/-- The cap by a degree-zero character-weight Euler factor of a rank-zero bundle is the
identity. -/
theorem localizedEquivariantChowCap_characterWeightEulerFactor_zero
    {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (χ : ULift.{u} (Fin r) →₀ ℤ)
    (hE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = 0) :
    localizedEquivariantChowCap X (characterWeightEulerFactor X E 0 χ) = 1 := by
  rw [characterWeightEulerFactor_zero]
  have h := localizedEquivariantChernCap_zero X E 0 hE
  rw [localizedEquivariantChernCap_eq] at h
  rw [← h]
  congr 1
  apply Subtype.ext
  exact equivariantChowHomogeneousOperation_coe X 0 _

end HodgeAtoms.Stack
