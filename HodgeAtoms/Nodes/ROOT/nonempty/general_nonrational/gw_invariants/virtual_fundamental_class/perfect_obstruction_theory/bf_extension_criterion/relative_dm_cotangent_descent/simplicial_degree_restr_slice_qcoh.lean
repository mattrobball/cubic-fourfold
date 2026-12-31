module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.slice_w_equals_locally_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

/-- Slice instance of local bijectivity for the small étale topology. -/
instance (priority := 1000) degreeSliceWEqualsEtale {F : SchPseudofunctor.{u}}
    (U : AlgebraicSpaceEtaleObject F) :
    ((etaleTopology F).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  slice_w_equals_locally_bijective F U

/-- The cartesian comparison on the entire slice carries the degree presentation
to all faces above the chart. Its right adjoint is restriction along the sliced
degree inclusion, with the canonical identification of structure sheaves. -/
@[blueprint "simplicial_degree_restr_slice_qcoh"]
theorem simplicialDegreeRestrSlice_isQuasicoherent
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (hrestr : ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj N).IsQuasicoherent)
    (hcart :
      let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
      let J := (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
      let R := (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
      let j := Over.post (X := V) ι
      ∃ hc : j.IsContinuous J K,
        letI := hc
        let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
          ⟨Functor.whiskerLeft (Over.forget V).op
            (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
        let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
        ∃ (p : RingedToposMorphism R S) (a : modulePullback R S p ⊣ ρ),
          IsIso (a.counit.app (N.over (ι.obj V)))) :
    (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent := by
  let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
  let R := (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
  let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
  obtain ⟨hc, p, a, hi⟩ := hcart
  let M := ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj N).over V
  have hM : M.IsQuasicoherent := sliceRestriction_isQuasicoherent _ hrestr V
  have hInv := moduleInverseImage_isQuasicoherent p.geometric R M hM
  let β := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map p.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) β.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) β.hom)
  let := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := _) (K := _) β).isRightAdjoint
  have hPull : ((modulePullback R S p).obj M).IsQuasicoherent :=
    scalarExtension_isQuasicoherent β ((moduleInverseImage p.geometric R).obj M) hInv
  have e : (modulePullback R S p).obj M ≅ N.over (ι.obj V) := by
    dsimp only [M]
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
    exact @asIso _ _ _ _ (a.counit.app (N.over (ι.obj V))) hi
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf S)).prop_of_iso e hPull

end HodgeAtoms.Stack
