module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (sliceExtension F)
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

local notation "FlatMod" => SheafOfModules.{1} (ringCatSheaf Rfl)
local notation "pts(" e ")" => Pseudofunctor.CoGrothendieck.map (Bicategory.Equivalence.inv e) ⋙ basePts
attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory

theorem IsLinearFlatMarking.iff {X : StackInGroupoids.{0}}
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule X) (D : FlatMod)
    (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ D.val.presheaf) :
    IsLinearFlatMarking F hF hStk site e N D s ↔
    let b := pts(e)
    ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op (b.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N.carrier.val.obj (op x)),
            s.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
                  (op (b.obj x)) from eqToHom h.symm (ULift.up a)) •
                (show D.val.obj (op (b.obj x)) from s.hom.app (op x) (ULift.up m)) := Iff.rfl

theorem markedZeroBundle {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor)
    (D : SheafOfModules.{1} (ringCatSheaf Rsl))
    (hD : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rsl) D)
    (r : ℕ)
    (hr : ∃ s : ((Sheaf.modulePullback Rsl Rfl v).obj D).LocalGeneratorsData.{1},
      s.IsLocallyFreeData ∧ ∀ i, Nonempty ((s.generators i).I ≃ Fin r)) :
    let W := (Sheaf.modulePullback Rsl Rfl v).obj D
    ∃ N : StackFiniteLocallyFreeModule X, EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) r ∧
      ∃ s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ W.val.presheaf,
        IsLinearFlatMarking F hF hStk site e N W s := by
  intro W
  obtain ⟨a, ha, ra⟩ := (rankData_flatPullback_iff F hF hStk site hM v hv D hD r).mpr hr
  let i := structureSheafComparison Msl
  obtain ⟨b, hb, rb⟩ := transport_rank_scalars i.symm D r a ha ra
  obtain ⟨E, hE, ⟨t⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hM
    ((SheafOfModules.restrictScalars i.inv).obj D) r (EtaleModuleHasRank.intro b hb rb)
  obtain ⟨j, -⟩ := sheafOfModules_restrictScalars_cancel_iso i D
  let u := (Sheaf.modulePullback Rsl Rfl v).mapIso ((comm(Msl)).mapIso t ≪≫ j)
  obtain ⟨c, -, lin⟩ := exists_flatPullback_sections F hF hStk site hM v hv
  let G := SheafOfModules.toSheaf (ringCatSheaf Rfl) ⋙ sheafToPresheaf _ _
  let s := Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv).op (c E) ≪≫
    Functor.isoWhiskerLeft (pts(e)).op (G.mapIso u)
  refine ⟨stackFiniteLocallyFree_pullback e.inv E, stackFiniteLocallyFree_toEtale_hasRank hX _ r
    (stackFiniteLocallyFree_pullback_rank e.inv E r hE), s, ?_⟩
  intro x
  let y := (Pseudofunctor.CoGrothendieck.map e.inv).obj x
  refine ⟨structureSheafAsSmall_obj_eq F hF site y, fun a m => ?_⟩
  refine (congrArg (u.hom.val.app (op ((basePts).obj y)))
    (lin E y (structureSheafAsSmall_obj_eq F hF site y) a m)).trans ?_
  exact map_smul (u.hom.val.app _).hom _ _

end HodgeAtoms.Stack
