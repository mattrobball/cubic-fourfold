module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.compact_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A finite locally free module on a Deligne–Mumford stack whose space of stack points is
compact admits a finite affine étale chart cover on which it is free with finitely many basis
sections. -/
theorem exists_chart_free_basis_cover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hXc : @CompactSpace _ (StackPoints.instTopologicalSpace X))
    (H : DifferentialStackModules X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H) :
    ∃ (m : ℕ) (C : Fin m → AffineEtaleChart X) (Ik : Fin m → Type (u + 1))
      (hfin : ∀ k, Fintype (Ik k))
      (e : ∀ k, SheafOfModules.free
        (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (C k).object)
        (Ik k) ≅ H.over (C k).object),
      (etaleTopology X.toSchPseudofunctor).CoversTop (fun k => (C k).object) := by
  classical
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let J := etaleTopology X.toSchPseudofunctor
  obtain ⟨T, t, hT_aff, htEt, htSurj⟩ :=
    existsAffineEtaleAtlas_of_compactSpace hX hXc
  let U_T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj T, v := t, isEtale := htEt }
  have hU_T_aff : IsAffineEtaleObject U_T :=
    (isAffineEtaleObject_iff U_T).2 ⟨T, hT_aff, ⟨Iso.refl _⟩⟩
  haveI := etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : ∀ A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over A) AddCommGrpCat.{u + 1} :=
    fun A => by infer_instance
  haveI : ∀ A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ((etaleTopology X.toSchPseudofunctor).over A).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} := fun A => by infer_instance
  have hcovTop_U : J.CoversTop (fun _ : ULift.{u + 1} Unit => U_T) := by
    intro Q
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact etaleSiteHom_isEtale X hX f
    · intro xpt
      obtain ⟨Z, fQ, gA, z, hz⟩ :=
        atlasOpenChart_site_point_lift U_T htSurj Q xpt
      exact ⟨Z, fQ, ⟨ULift.up (), ⟨gA⟩⟩, z, hz⟩
  obtain ⟨q, hqFree, hqFin⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType H).1 hLF
  let YT : Over U_T := Over.mk (𝟙 U_T)
  let S0 : Sieve U_T := Sieve.ofObjects q.X U_T
  have hS0 : S0 ∈ J U_T := q.coversTop U_T
  let S' : Sieve YT := (Sieve.overEquiv YT).symm S0
  have hS' : S' ∈ (J.over U_T) YT :=
    GrothendieckTopology.overEquiv_symm_mem_over (J := J) YT S0 hS0
  obtain ⟨m, W', j', hcov', hWaff', hj'S⟩ :=
    affineSlice_finiteAffineSubcover X hX U_T hU_T_aff S' hS'
  let W : Fin m → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun k => (W' k).left
  let g : ∀ k, W k ⟶ U_T := fun k => (j' k).left
  have hgS : ∀ k, S0 (g k) := fun k =>
    (Sieve.overEquiv_symm_iff S0 (j' k)).mp (hj'S k)
  have hWfac : ∀ k, ∃ i : q.I, Nonempty (W k ⟶ q.X i) := by
    intro k
    simpa only [S0, Sieve.ofObjects] using hgS k
  have hCov_U : Sieve.generate (Presieve.ofArrows W g) ∈ J U_T := by
    have h1 := (GrothendieckTopology.mem_over_iff _ _).1 hcov'
    rwa [Sieve.overEquiv_ofArrows] at h1
  have hCovW : J.CoversTop (fun k : Fin m => W k) := by
    intro Q
    refine J.transitive (hcovTop_U Q) (Sieve.ofObjects (fun k : Fin m => W k) Q) ?_
    rintro Z a ⟨u, ⟨aU⟩⟩
    have hpull := J.pullback_stable aU hCov_U
    refine J.superset_covering ?_ hpull
    rintro T' b ⟨_, bW, c, ⟨k⟩, _⟩
    exact ⟨k, ⟨bW⟩⟩
  choose Uk hUk hIso using hWaff'
  haveI : ∀ k : Fin m, IsAffine (Uk k) := hUk
  let eUk (k : Fin m) : (W k).V ≅ AlgSpace.ofScheme.obj (Uk k) := (hIso k).some
  let C (k : Fin m) : AffineEtaleChart X :=
    letI : IsAffine (Uk k) := hUk k
    { object := W k
      U := Uk k
      chart := eUk k
      A := Γ(Uk k, ⊤)
      specIso := Scheme.isoSpec (Uk k) }
  choose ik hik using hWfac
  haveI hIk_fin : ∀ k : Fin m, Finite (q.generators (ik k)).I := fun k =>
    (hqFin.isFiniteType (ik k)).finite
  haveI : ∀ k : Fin m, Fintype (q.generators (ik k)).I := fun k => Fintype.ofFinite _
  let fk (k : Fin m) : W k ⟶ q.X (ik k) := (hik k).some
  have hpk (k : Fin m) : IsIso (q.generators (ik k)).π := hqFree.isIso (ik k)
  let e (k : Fin m) :
      SheafOfModules.free (R := R.over (W k)) (q.generators (ik k)).I ≅ H.over (W k) := by
    haveI : IsIso (q.generators (ik k)).π := hpk k
    have eFree : SheafOfModules.free (R := R.over (W k)) (q.generators (ik k)).I ≅
        (SheafOfModules.overMap R (fk k)).obj
          (SheafOfModules.free (R := R.over (q.X (ik k))) (q.generators (ik k)).I) :=
      Stacks.SheafOfModules.overMapFreeIso (J := etaleTopology X.toSchPseudofunctor)
        R (fk k) (q.generators (ik k)).I
    have eH : (SheafOfModules.overMap R (fk k)).obj (H.over (q.X (ik k))) ≅ H.over (W k) :=
      (SheafOfModules.overFunctorMap R (fk k)).app H
    exact eFree ≪≫
      (SheafOfModules.overMap R (fk k)).mapIso (asIso (q.generators (ik k)).π) ≪≫ eH
  refine ⟨m, C, fun k => (q.generators (ik k)).I, ?_, ?_, ?_⟩
  · intro k
    exact inferInstance
  · intro k
    change SheafOfModules.free (R := R.over (W k)) (q.generators (ik k)).I ≅ H.over (W k)
    exact e k
  · change J.CoversTop (fun k : Fin m => W k)
    exact hCovW

end HodgeAtoms
