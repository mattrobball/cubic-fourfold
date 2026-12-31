module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_cover.api
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Local-to-global isomorphism criterion for sheaves of modules on a Deligne–Mumford stack

A morphism of sheaves of modules on the small étale site of a Deligne–Mumford stack is an
isomorphism if its restriction to every member of an étale cover is an isomorphism, either on the
slice site `φ.over (U i)` or on the scheme-object chart site `(relativeChartRestriction (U i)).map φ`.
-/

public noncomputable section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u v

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of sheaves of modules on the small étale site of a Deligne–Mumford stack is an
isomorphism on the slice over an étale chart `V` as soon as its restriction along
`relativeChartRestriction V` is an isomorphism on the scheme-object étale site of `V`. -/
theorem isIso_over_of_isIso_relativeChartRestriction
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (φ : M ⟶ N)
    (hφ : IsIso ((relativeChartRestriction V).map φ)) :
    IsIso (φ.over V) := by
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let L := schemeObjectSite A
  let J := etaleTopology A
  let K := (etaleTopology X.toSchPseudofunctor).over V
  let j := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  let F := sliceChartFunctor hX V
  have : j.IsDenseSubsite L J := schemeChartsDense V.V
  have : F.IsDenseSubsite J K := sliceChartDense hX V
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let RL : Sheaf L RingCat.{u + 1} := ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩
  let fL : (SheafOfModules.toSheaf RL).obj ((relativeChartRestriction V).obj M) ⟶
      (SheafOfModules.toSheaf RL).obj ((relativeChartRestriction V).obj N) :=
    (SheafOfModules.toSheaf RL).map ((relativeChartRestriction V).map φ)
  have : IsIso fL := inferInstance
  let fK : (SheafOfModules.toSheaf (R.over V)).obj (M.over V) ⟶
      (SheafOfModules.toSheaf (R.over V)).obj (N.over V) :=
    (SheafOfModules.toSheaf (R.over V)).map (φ.over V)
  let pF := F.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
  let pj := j.sheafPushforwardContinuous AddCommGrpCat.{u + 1} L J
  let eM : pj.obj (pF.obj ((SheafOfModules.toSheaf (R.over V)).obj (M.over V))) ≅
      (SheafOfModules.toSheaf RL).obj ((relativeChartRestriction V).obj M) :=
    { hom := ⟨NatTrans.id _⟩
      inv := ⟨NatTrans.id _⟩
      hom_inv_id := by apply Sheaf.hom_ext; ext T x; rfl
      inv_hom_id := by apply Sheaf.hom_ext; ext T x; rfl }
  let eN : pj.obj (pF.obj ((SheafOfModules.toSheaf (R.over V)).obj (N.over V))) ≅
      (SheafOfModules.toSheaf RL).obj ((relativeChartRestriction V).obj N) :=
    { hom := ⟨NatTrans.id _⟩
      inv := ⟨NatTrans.id _⟩
      hom_inv_id := by apply Sheaf.hom_ext; ext T x; rfl
      inv_hom_id := by apply Sheaf.hom_ext; ext T x; rfl }
  have hsq : pj.map (pF.map fK) = (eM ≪≫ asIso fL ≪≫ eN.symm).hom := by
    apply Sheaf.hom_ext
    ext T x
    rfl
  have : IsIso (pj.map (pF.map fK)) := by
    rw [hsq]
    exact (eM ≪≫ asIso fL ≪≫ eN.symm).isIso_hom
  have : IsIso (pF.map fK) := isIso_of_fully_faithful pj (pF.map fK)
  have : IsIso fK := isIso_of_fully_faithful pF fK
  exact isIso_of_reflects_iso (φ.over V) (SheafOfModules.toSheaf (R.over V))

/-- A family of étale objects covers the top of the small étale topology if every étale object
admits an étale cover whose members factor through the family. -/
theorem coversTop_etaleTopology_of_isEtaleCoverTop {X : SchPseudofunctor.{u}}
    {ι : Type*} (U : ι → AlgebraicSpaceEtaleObject X)
    (hU : ∀ W : AlgebraicSpaceEtaleObject X,
      ∃ (κ : Type v) (Y : κ → AlgebraicSpaceEtaleObject X) (f : ∀ k, Y k ⟶ W),
        IsEtaleCoverTop Y f ∧ ∀ k, ∃ i, Nonempty (Y k ⟶ U i)) :
    (etaleTopology X).CoversTop U := by
  intro W
  obtain ⟨κ, Y, f, hY, hfac⟩ := hU W
  have hmem : Sieve.ofObjects Y W ∈ etaleTopology X W :=
    etaleTopology_sieve_ofObjects_mem Y f hY
  refine (etaleTopology X).superset_covering ?_ hmem
  intro Z g hg
  rw [Sieve.mem_ofObjects_iff] at hg ⊢
  obtain ⟨k, ⟨a⟩⟩ := hg
  obtain ⟨i, ⟨b⟩⟩ := hfac k
  exact ⟨i, ⟨a ≫ b⟩⟩

/-- A family of étale objects covers the top of the small étale topology if every point of every
étale object is covered by an étale arrow from an object mapping into the family. -/
theorem coversTop_etaleTopology_of_forall_isEtaleCoverAt {X : SchPseudofunctor.{u}}
    {ι : Type*} (U : ι → AlgebraicSpaceEtaleObject X)
    (hU : ∀ (W : AlgebraicSpaceEtaleObject X) (x : Points W.V.obj),
      ∃ (i : ι) (Y : AlgebraicSpaceEtaleObject X) (f : Y ⟶ W),
        IsEtaleCoverAt x Y f ∧ Nonempty (Y ⟶ U i)) :
    (etaleTopology X).CoversTop U := by
  refine coversTop_etaleTopology_of_isEtaleCoverTop U (fun W => ?_)
  choose idx Y f hcov hmap using hU W
  refine ⟨Points W.V.obj, Y, f, (isEtaleCoverTop_iff Y f).2
    ⟨fun x => ((isEtaleCoverAt_iff x (Y x) (f x)).1 (hcov x)).1,
      fun x => ⟨x, ((isEtaleCoverAt_iff x (Y x) (f x)).1 (hcov x)).2⟩⟩,
    fun x => ⟨idx x, hmap x⟩⟩

/-- A morphism of sheaves of modules on the small étale site is an isomorphism if its slice
restrictions to a family of étale objects covering every point of every étale object are
isomorphisms. -/
theorem isIso_of_isIso_over_etaleCover {X : SchPseudofunctor.{u}}
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X))}
    (φ : M ⟶ N)
    {ι : Type*} (U : ι → AlgebraicSpaceEtaleObject X)
    (hU : ∀ (W : AlgebraicSpaceEtaleObject X) (x : Points W.V.obj),
      ∃ (i : ι) (Y : AlgebraicSpaceEtaleObject X) (f : Y ⟶ W),
        IsEtaleCoverAt x Y f ∧ Nonempty (Y ⟶ U i))
    (hφ : ∀ i, IsIso (φ.over (U i))) :
    IsIso φ :=
  SheafOfModules.isIso_of_coversTop (coversTop_etaleTopology_of_forall_isEtaleCoverAt U hU) hφ

/-- A morphism of sheaves of modules on the small étale site of a Deligne–Mumford stack is an
isomorphism as soon as its chart restriction to every member of a family covering the top of the
étale site is an isomorphism. -/
theorem isIso_of_isIso_relativeChartRestriction_coversTop
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (φ : M ⟶ N)
    {ι : Type*} (U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : (etaleTopology X.toSchPseudofunctor).CoversTop U)
    (hφ : ∀ i, IsIso ((relativeChartRestriction (U i)).map φ)) :
    IsIso φ :=
  SheafOfModules.isIso_of_coversTop hU fun i =>
    isIso_over_of_isIso_relativeChartRestriction hX (U i) φ (hφ i)

/-- A morphism of sheaves of modules on the small étale site of a Deligne–Mumford stack is an
isomorphism as soon as its chart restriction to every member of a pointwise étale cover is an
isomorphism. -/
theorem isIso_of_isIso_relativeChartRestriction_of_etaleCover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (φ : M ⟶ N)
    {ι : Type*} (U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : Points W.V.obj),
      ∃ (i : ι) (Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : Y ⟶ W),
        IsEtaleCoverAt x Y f ∧ Nonempty (Y ⟶ U i))
    (hφ : ∀ i, IsIso ((relativeChartRestriction (U i)).map φ)) :
    IsIso φ :=
  isIso_of_isIso_relativeChartRestriction_coversTop hX φ U
    (coversTop_etaleTopology_of_forall_isEtaleCoverAt U hU) hφ

end HodgeAtoms
