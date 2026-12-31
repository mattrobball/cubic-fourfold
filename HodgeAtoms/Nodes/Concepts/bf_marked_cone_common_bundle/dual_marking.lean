module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.linear_marking
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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

set_option backward.isDefEq.respectTransparency false in
/-- A linear marking on the equivalent slice identifies the marked term as a
module with the flat pullback of the bundle's étale module. This keeps the
specified values of the marking, including on nonreduced test schemes. -/
theorem exists_markedDualSectionIso {X : StackInGroupoids.{0}}
    (hM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule X)
    (D : SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})) :
    let A := (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N))
    let B := (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1} v).obj A
    let b := Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
    let L := N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
    ∃ c : L ≅ b.op ⋙ B.val.presheaf, ∀ s : L ≅ b.op ⋙ D.val.presheaf,
      (∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op (b.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N.carrier.val.obj (op x)),
            s.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
                  (op (b.obj x)) from eqToHom h.symm (ULift.up a)) •
                (show D.val.obj (op (b.obj x)) from s.hom.app (op x) (ULift.up m))) →
      ∃ i : B ≅ D, ∀ (x : X.toSchPseudofunctor.CoGrothendieck)
          (m : N.carrier.val.obj (op x)),
        i.hom.val.app (op (b.obj x)) (c.hom.app (op x) (ULift.up m)) =
          (show D.val.obj (op (b.obj x)) from s.hom.app (op x) (ULift.up m)) := by
  intro A B b L
  let d : A ⟶ A := (SheafOfModules.restrictScalars
    (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom (M := N) (N := N) (𝟙 N.carrier)))
  obtain ⟨-, c, -, hc⟩ := exists_dualSections F hF hStk site hM v hv e
    (N₀ := N) (N₁ := N) (𝟙 N.carrier) d (Iso.refl A) (Iso.refl A) ((Category.comp_id d).trans (Category.id_comp d).symm)
  refine ⟨c, fun s hs => ?_⟩
  have : (Pseudofunctor.CoGrothendieck.map e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence e.inv (fun a => by
      rw [← e.appEquivalence_inverse a]
      infer_instance)
  have : b.IsEquivalence := pointsToBigFlat_isEquivalence F (X := X) e.inv
    (by infer_instance)
  suffices H : ∃ i : B ≅ D, ∀ (z : X.toSchPseudofunctor.CoGrothendieckᵒᵖ) (m : L.obj z),
      i.hom.val.app (b.op.obj z) (c.hom.app z m) =
        (show D.val.obj (b.op.obj z) from s.hom.app z m) by
    obtain ⟨i, hi⟩ := H
    exact ⟨i, fun x m => hi (op x) (ULift.up m)⟩
  apply exists_iso_of_linear_sections_on_equivalence b L B D c s
  intro z a m
  obtain ⟨h, h₁⟩ := hc z.unop
  obtain ⟨hD, h₂⟩ := hs z.unop
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
    (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op z.unop.base))) ⟶ _)).2 a
  let r : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid)).obj.obj z := u.down
  let n : N.carrier.val.obj z := m.down
  refine ⟨ULift.up (r • n), ?_, ?_⟩
  · exact (h₁ r n).trans (congrArg (fun y : (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
      (b.op.obj z) => y • (show B.val.obj (b.op.obj z) from c.hom.app z m)) hu)
  · exact (h₂ r n).trans (congrArg (fun y : (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}).obj.obj
      (b.op.obj z) => y • (show D.val.obj (b.op.obj z) from s.hom.app z m)) hu)

end HodgeAtoms.Stack
