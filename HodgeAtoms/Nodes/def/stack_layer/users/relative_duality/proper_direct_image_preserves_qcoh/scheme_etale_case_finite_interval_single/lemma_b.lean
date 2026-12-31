module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.slice_injectives
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.SheafLevelMayerVietoris
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.SheafLevelComplexOfAFamily
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectivesEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfModuleOverObjectEssentiallySmall
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.PullbackGenericFibrePushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.scheme_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.lemma_b_zero
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.open_induction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- **Lemma B (affine case):** for a quasi-compact quasi-separated morphism `g : Y ⟶ T` of
schemes with `T` affine, an affine étale object `W` of `h_Y`, and every quasi-coherent `M`,
every right derived functor of `dI W ⋙ pi` at `M` is quasi-coherent. -/
theorem schemeEtaleDirectImageCompAffinePreservesQc {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] (hTaff : IsAffine T)
    (W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (hW : IsAffineEtaleObject W)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M)
    (n : ℕ) :
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive :=
        _root_.Child1 _
    letI : HasBinaryProducts (AlgebraicSpaceEtaleObject
      (schemeStack Y).toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts _ (schemeStack_isDeligneMumford Y)
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (((Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).rightDerived n).obj
        M) := by
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject
      (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ (schemeStack_isDeligneMumford Y)
  haveI : ∀ V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
      (Stacks.CechSite.SheafLevel.directImage
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        V).PreservesInjectiveObjects :=
    fun V => preservesInjectiveObjects_directImage V
  haveI : PreservesFiniteLimits (Stacks.CechSite.SheafLevel.directImage
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W) := by
    haveI h2 : PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W) :=
      (Stacks.Cohomology.Localization.OfEssentiallySmall.restriction_exact _
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).1
    exact inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
        SheafOfModules.pushforward.{u + 1}
          (SheafOfModules.pushforwardOver
            (R := ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
            W)))
  haveI : HasSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : HasSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : (etaleTopology (schemeStack Y).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : (etaleTopology (schemeStack T).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : PreservesFiniteLimits (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))) := by
    constructor
    intro J _ _
    haveI hcomp : PreservesLimitsOfShape J
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)) ⋙
          (SheafOfModules.toSheaf
              (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
              (forget AddCommGrpCat.{u + 1}))) := by
      have hEq := Sheaf.moduleDirectImage_comp_underlying
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))
      haveI : PreservesLimitsOfShape J
          (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology (schemeStack Y).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})) := by infer_instance
      haveI : CategoryTheory.Functor.IsRightAdjoint
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).geometric.R :=
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).geometric.adj.isRightAdjoint
      haveI : PreservesLimitsOfShape J
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).geometric.R := by
        infer_instance
      exact hEq.symm ▸ inferInstanceAs (PreservesLimitsOfShape J
        ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology (schemeStack Y).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})) ⋙
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).geometric.R))
    haveI : ReflectsLimitsOfShape J
        (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})) := by
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)))
      (SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1}))
  haveI : PreservesFiniteLimits (Stacks.CechSite.SheafLevel.directImage
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
    Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))) :=
    inferInstance

  cases n with
  | zero =>
    refine (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((CategoryTheory.Functor.rightDerivedZeroIsoSelf
        (Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)))).app M).symm ?_
    obtain ⟨Sw, hSw, w, hw, ⟨φW⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject W hW
    haveI : Etale w := hw
    refine isQuasicoherent_of_affineSectionsBaseChange hTaff _ (fun S hS e he => ?_)
    exact directImageComp_baseChange_schemeChart g hTaff W w hSw φW e hS M hM
  | succ k =>
    obtain ⟨Sw, hSw, w, hw, ⟨φW⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject W hW
    haveI : Etale w := hw
    haveI : IsAffine Sw := hSw
    haveI : IsAffine T := hTaff
    have hB : ∀ (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
        (Sv : Sieve U), (∀ ⦃V⦄ (f : V ⟶ U), IsAffineEtaleObject V → Sv f) →
        Sv ∈ etaleTopology (schemeStack T).toSchPseudofunctor U := by
      intro U Sv hSv
      refine (etaleTopology _).superset_covering ?_ (affineEtale_coversByProperty _ U)
      intro Z f hf
      obtain ⟨W', h, e, hfW, rfl⟩ := hf
      exact Sieve.downward_closed _ (hSv e hfW) h
    refine isQuasicoherent_of_zero_object _ ?_
    set Q : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) ⥤
        SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) :=
      Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)) with hQdef
    refine Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_of_effaceable Q
      (fun F => ∀ (S : Scheme.{u}) (_ : IsAffine S) (e : S ⟶ T) (_ : Etale e) (m : ℕ), 0 < m →
        Limits.IsZero (Stacks.Cohomology.moduleCohomology
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
          (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e)) m F)) ?_ k M ?_
    · intro F hF
      let S₀ := ShortComplex.mk (Injective.ι F) (Limits.cokernel.π (Injective.ι F))
        (Limits.cokernel.condition _)
      have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      haveI : Injective S₀.X₂ := inferInstanceAs (Injective (Injective.under F))
      have key' := fun (S : Scheme.{u}) (hS : IsAffine S) (e : S ⟶ T) (he : Etale e) =>
        Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_cokernel_and_epi
          (SheafOfModules.evaluation
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
            (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e)))) hS₀ (hF S hS e he)
      refine ⟨S₀, hS₀, inferInstance, ⟨Iso.refl _⟩,
        fun S hS e he m hm => (key' S hS e he).1 m hm, ?_⟩
      refine Stacks.SheafOfModules.epi_of_surjective_on_covering_objects
        (fun V => IsAffineEtaleObject V) hB (Q.map S₀.g) (fun V hV => ?_)
      obtain ⟨S, hS, e, he, ⟨φV⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject V hV
      haveI : Etale e := he
      obtain ⟨s, -, hcart⟩ := exists_schemeSectionPair_pullback g e
      have hsurj : Function.Surjective (S₀.g.val.app
          (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e)))) :=
        (ModuleCat.epi_iff_surjective _).mp ((key' S hS e he).2)
      have h1 := moduleDirectImage_map_surjective (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e)
        (schemeEtaleObj Y (Limits.pullback.fst g e)) s hcart
        ((Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).map
          S₀.g) hsurj
      intro y
      obtain ⟨x, hx⟩ := h1 ((Q.obj S₀.X₃).val.map φV.inv.op y)
      refine ⟨(Q.obj S₀.X₂).val.map φV.hom.op x, ?_⟩
      refine (PresheafOfModules.naturality_apply (Q.map S₀.g).val φV.hom.op x).trans ?_
      refine (congrArg ((Q.obj S₀.X₃).val.map φV.hom.op) hx).trans ?_
      change (Q.obj S₀.X₃).val.presheaf.map φV.hom.op
        ((Q.obj S₀.X₃).val.presheaf.map φV.inv.op y) = y
      have hinv : (Q.obj S₀.X₃).val.presheaf.map φV.inv.op ≫
          (Q.obj S₀.X₃).val.presheaf.map φV.hom.op = 𝟙 _ := by
        rw [← Functor.map_comp, ← op_comp, φV.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom hinv y
    · intro S hS e he m hm
      haveI : IsAffine S := hS
      haveI : Etale e := he
      have haff : IsAffineEtaleObject (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e)) :=
        isAffineEtaleObject_of_iso
          (prod.mapIso φW.symm (Iso.refl (schemeEtaleObj Y (Limits.pullback.fst g e))))
          (schemeEtaleObj_prod_affine g e w)
      exact etale_vanishing (schemeStack_isDeligneMumford Y) _ haff m hm M hM

end HodgeAtoms.Stack
