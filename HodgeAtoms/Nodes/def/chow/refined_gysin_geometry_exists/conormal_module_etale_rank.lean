module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_global_rank
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

/-!
# Étale module rank of the conormal module

Step 4 of the `refined_gysin_conormal_module` proof (board #105574). Transport the rank-`d`
local generators data of the conormal module across the isomorphism between the ring-valued
structure sheaf and the underlying ring sheaf of the commutative structure sheaf.
-/

public noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The conormal module of a representable regular closed immersion of constant codimension `d`,
viewed on the small étale site over the ring-valued structure sheaf, has étale module rank
`d`. -/
theorem dmConormalModule_etaleModuleHasRank
    {K : Type u} [Field K] {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars
          (structureSheafComparison_gen Y'.X.toSchPseudofunctor).inv).obj
        (dmConormalModule i.left hY.1 hY'.1)) d := by
  classical
  obtain ⟨q, hqLF, hrank⟩ := dmConormalModule_localGeneratorsData_rank hY' hY i d hi
  let X := Y'.X.toSchPseudofunctor
  let J := etaleTopology X
  let R1 : Sheaf J RingCat.{u + 1} := structureSheaf X
  let R2 : Sheaf J RingCat.{u + 1} := ringCatSheaf (structureSheafCommRing X)
  let eR : R1 ≅ R2 := (structureSheafComparison_gen X).symm
  let M : SheafOfModules.{u + 1} R2 := dmConormalModule i.left hY.1 hY'.1
  let L : SheafOfModules.{u + 1} R1 :=
    (SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M
  change EtaleModuleHasRank L d
  have overIso : ∀ (U : AlgebraicSpaceEtaleObject X), Nonempty
      ((SheafOfModules.restrictScalars.{u + 1}
          ((J.overPullback RingCat.{u + 1} U).map eR.hom)).obj (M.over U) ≅
        L.over U) := by
    intro U
    refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso ?_⟩
    refine PresheafOfModules.isoMk (fun _V => ?_) ?_
    · exact CategoryTheory.eqToIso rfl
    · intro V W g
      rfl
  have freeIso : ∀ (U : AlgebraicSpaceEtaleObject X) (I : Type (u + 1)), Nonempty
      (SheafOfModules.free (R := (J.overPullback RingCat.{u + 1} U).obj R1) I ≅
        (SheafOfModules.restrictScalars.{u + 1}
          ((J.overPullback RingCat.{u + 1} U).map eR.hom)).obj
          (SheafOfModules.free (R := (J.overPullback RingCat.{u + 1} U).obj R2) I)) := by
    intro U I
    let e := (J.overPullback RingCat.{u + 1} U).mapIso eR
    haveI : (SheafOfModules.restrictScalars.{u + 1}
        ((J.overPullback RingCat.{u + 1} U).map eR.hom)).IsEquivalence :=
      (sheafRestrictEquiv e).isEquivalence_functor
    refine ⟨SheafOfModules.mapFreeIso _ I ?_⟩
    let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over U))
      (S := (J.overPullback RingCat.{u + 1} U).obj R1)
      (R := (J.overPullback RingCat.{u + 1} U).obj R2)
      ((J.overPullback RingCat.{u + 1} U).map eR.hom)
    exact (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun V => (ModuleCat.restrictScalarsIsoOfEquiv
          (ringEquivAt ((sheafToPresheaf (J.over U) RingCat.{u + 1}).mapIso e) V)).symm)
        (by intro V W g; exact f.val.naturality g))
  let qX : q.I → AlgebraicSpaceEtaleObject X := q.X
  let qL : L.LocalGeneratorsData.{u + 1} :=
    { I := q.I
      X := qX
      coversTop := q.coversTop
      generators := fun k => by
        exact
          (SheafOfModules.free.generatingSections
            (R := (J.overPullback RingCat.{u + 1} (qX k)).obj R1) ((q.generators k).I)).equivOfIso
            ((Classical.choice (freeIso (qX k) ((q.generators k).I))) ≪≫
             (SheafOfModules.restrictScalars.{u + 1}
               ((J.overPullback RingCat.{u + 1} (qX k)).map eR.hom)).mapIso
               (@CategoryTheory.asIso _ _ _ _ (q.generators k).π (hqLF.isIso k)) ≪≫
             (Classical.choice (overIso (qX k)))) }
  have hqL_LF : qL.IsLocallyFreeData := by
    apply SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.mk
    intro k
    exact inferInstance
  have hrankL : ∀ k : qL.I, Nonempty ((qL.generators k).I ≃ Fin d) := by
    intro k
    have hI : (qL.generators k).I = (q.generators k).I := rfl
    rw [hI]
    exact hrank k
  exact EtaleModuleHasRank.intro qL hqL_LF hrankL

end HodgeAtoms.Stack
