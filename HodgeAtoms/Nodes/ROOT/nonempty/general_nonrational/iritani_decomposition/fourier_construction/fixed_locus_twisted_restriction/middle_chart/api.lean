module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api

import all HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- A relative DM presentation of a morphism of algebraic stacks supplies
the atlas lift needed by the transitivity construction. -/
theorem bigJFixed_chart_lift {B S : StackInGroupoids.{u}} {h : StackInGroupoids.Hom B S}
    (P : RelativeDmCotangentPresentation h) :
    IsSmoothAtlasLift h P.base P.source P.chartMap P.chartComm := by
  obtain ⟨r,ex,es,e,hr,hs⟩ := P.etaleCover
  refine (isSmoothAtlasLift_iff _ _ _ _ _).mpr
    ⟨r,ex,es,?_,repEtale_to_repSmooth r hr,hs⟩
  unfold smoothAtlasLiftCell
  rw [chartSquareCell_eq, ← e]
  have cancel {C : Type (u+1)} [Category.{u+1} C] {X Y Z : C} (a : X ≅ Y) (b : Z ≅ Y) :
      (a.symm ≪≫ a ≪≫ b.symm).symm = b := by
    apply Iso.ext
    simp
  exact cancel (Bicategory.whiskerRightIso ex h) P.chartComm

/-- A DM pullback over a scheme atlas gives a presentation even when
the intermediate stack itself is only algebraic. -/
theorem bigJFixed_middle_chart {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (a : SmoothAtlas S.toSchPseudofunctor)
    (dm : IsDeligneMumford (twoFibreProductStack h a.map)) :
    ∃ P : RelativeDmCotangentPresentation h, P.base = a := by
  obtain ⟨U,r,hr,hrs⟩ := dm.exists_etale_atlas
  let p := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} h a.map
  let b : SmoothAtlas B.toSchPseudofunctor :=
    ⟨U, r ≫ p, compositionRepresentableEtaleSmooth r p hr
      (twoFiberProductFst_isRepresentableWith_gen h a.map B.isGroupoid
        (schemeStack a.U).isGroupoid a.isSmooth),
      compositionRepresentableSurjective r p hr hrs
      (twoFiberProductFst_isRepresentableWith_gen h a.map B.isGroupoid
        (schemeStack a.U).isGroupoid a.isSurjective)⟩
  obtain ⟨k, ⟨ek⟩⟩ := exists_schemeStackMap_iso (U := U) (S := a.U)
    (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} h a.map)
  refine ⟨⟨a,b,k,smoothAtlasLiftCell h a b k r (Iso.refl _) ek,?_⟩,rfl⟩
  refine ⟨r,Iso.refl _,ek,?_,hr,hrs⟩
  unfold smoothAtlasLiftCell
  rw [chartSquareCell_eq]
  apply Iso.ext
  simp
  erw [Bicategory.id_whiskerRight (B := SchPseudofunctor.{u}) (r ≫ p) h, Category.id_comp]

end HodgeAtoms
