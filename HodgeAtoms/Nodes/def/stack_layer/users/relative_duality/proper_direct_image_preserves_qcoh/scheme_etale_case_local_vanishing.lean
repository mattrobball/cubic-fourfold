module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing_mv_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.derived_sections_over_object_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.cohomology_over_isZero_of_exact_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.cartesian_chart_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_proper_direct_image_sections_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import StacksFrontier.Homology.DerivedCategory.KInjectiveProducts
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import Mathlib.AlgebraicGeometry.Morphisms.Affine

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u

/-- **Local vanishing bound for
`def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_stabilization`:**
for a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, every object `M` of the
derived category of `O_Y`-modules on the small étale site with quasi-coherent cohomology, every
integer `q` and every affine étale object `U` of `h_T`, some lower truncation `τ<a M` (with `a`
depending on `M`, `q` and `U`) has unbounded total direct image whose cohomology in degrees `q`
and `q + 1` restricts to zero over `U`. This is the finite cohomological bound step in the proof of
Stacks Project, Derived Categories of Spaces, Lemma 75.6.1 (Tag 08FA)(1). -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing"]
theorem schemeEtaleDirectImagePreservesQcLocalVanishing {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))),
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      ∀ (q : ℤ) (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor),
        IsAffineEtaleObject U →
        ∃ a : ℤ,
          Limits.IsZero (((DerivedCategory.homologyFunctor _
              q).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
                ((DerivedCategory.TStructure.t.truncLT a).obj M))).over U) ∧
          Limits.IsZero (((DerivedCategory.homologyFunctor _
              (q + 1)).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
                ((DerivedCategory.TStructure.t.truncLT a).obj M))).over U) := by
  intro M hM q U hU
  set φ := inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T)
    (schemeStack_isDeligneMumford Y) with hφdef
  letI : (Sheaf.moduleDirectImage φ).Additive := _root_.Child1 _
  letI : HasDerivedCategory AddCommGrpCat.{u + 1} := HasDerivedCategory.standard _
  haveI : HasSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.SheafOfModules.coefficientSheafification.{u + 1, u + 1, u + 1} _
  haveI : (etaleTopology (schemeStack Y).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u + 1, u + 1, u + 1} _
  haveI : HasSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.SheafOfModules.coefficientSheafification.{u + 1, u + 1, u + 1} _
  haveI : (etaleTopology (schemeStack T).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u + 1, u + 1, u + 1} _
  haveI : IsGrothendieckAbelian.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) :=
    Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck.{
      u + 1, u + 1, u + 1, u + 1} _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
  obtain ⟨SU, hSU, eU, heU, ⟨eUiso⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject U hU
  haveI : Etale eU := heU
  haveI : IsAffine SU := hSU
  obtain ⟨d, hd⟩ := exists_openEtale_subsingleton_bound_uniform
    (pullback.fst g eU) (pullback.snd g eU)
  set a : ℤ := q - d with ha
  have key : ∀ j : ℤ, q ≤ j → j ≤ q + 1 →
      Limits.IsZero (((DerivedCategory.homologyFunctor _ j).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.TStructure.t.truncLT a).obj M))).over U) := by
    intro j hj1 hj2
    haveI : ((DerivedCategory.TStructure.t.truncLT a).obj M).IsLE (a - 1) :=
      DerivedCategory.TStructure.t.isLE_truncLT_obj M a (a - 1) (by omega)
    have hKqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ n).obj
          ((DerivedCategory.TStructure.t.truncLT a).obj M)) := by
      intro n
      by_cases hn : n < a
      · haveI : IsIso ((DerivedCategory.homologyFunctor _ n).map
            ((DerivedCategory.TStructure.t.truncLTι a).app M)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app M hn
        exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso (asIso ((DerivedCategory.homologyFunctor _ n).map ((DerivedCategory.TStructure.t.truncLTι a).app M))).symm ((DerivedCategory.homologyIn_iff _).mp hM n)
      · have hz : Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj
            ((DerivedCategory.TStructure.t.truncLT a).obj M)) :=
          DerivedCategory.isZero_of_isLE _ (a - 1) n (by omega)
        exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso ((Limits.isZero_zero _).iso hz) (isQuasicoherent_of_zero_object.{u + 1, u + 1, u + 1} _ (Limits.isZero_zero _))
    obtain ⟨hAdd', hDerived', I, i, hi, hKI, h₁⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
        φ (DerivedCategory.Q.objPreimage ((DerivedCategory.TStructure.t.truncLT a).obj M))
    obtain ⟨-, c₁, -⟩ := h₁ I i hi hKI
    haveI : CochainComplex.IsKInjective I := hKI
    have eX : DerivedCategory.Q.obj
        (DerivedCategory.Q.objPreimage ((DerivedCategory.TStructure.t.truncLT a).obj M)) ≅
        (DerivedCategory.TStructure.t.truncLT a).obj M :=
      DerivedCategory.Q.objObjPreimageIso _
    have hiQ : IsIso (DerivedCategory.Q.map i) := Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) (ComplexShape.up ℤ)) i hi
    have isoK : DerivedCategory.Q.obj I ≅
        (DerivedCategory.TStructure.t.truncLT a).obj M :=
      (asIso (DerivedCategory.Q.map i)).symm ≪≫ eX
    have eF : (unboundedTotalDirectImage φ).obj
        ((DerivedCategory.TStructure.t.truncLT a).obj M) ≅
        DerivedCategory.Q.obj
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
      (unboundedTotalDirectImage φ).mapIso eX.symm ≪≫ c₁
    have hKIqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj I)) :=
      fun n => (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso
        ((DerivedCategory.homologyFunctor _ n).mapIso isoK.symm) (hKqc n)
    have hKLE : (DerivedCategory.Q.obj I).IsLE (a - 1) :=
      DerivedCategory.TStructure.t.isLE_of_iso isoK.symm (a - 1)
    haveI : HasProductsOfShape ℕ (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))) := by
      exact @Stacks.KInjectiveProducts.hasProductsOfShape_derivedCategory_sheafOfModules.{
        u + 2, u + 1, u + 1, u + 1, u + 1} _ _ _ (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) (HasDerivedCategory.standard _)
    have hG2 : ∀ {SV : Scheme.{u}} (hSV : IsAffine SV) {eV : SV ⟶ T} [Etale eV]
        {c : SV ⟶ SU} (hc : c ≫ eU = eV) (j : ℤ), (a - 1) + d < j →
        (((Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
            (etaleTopology (schemeStack Y).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
            (schemeEtaleObj Y (pullback.fst g eV))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).ExactAt j := by
      intro SV hSV eV _ c hc j hj
      have hvanU : ∀ p : ℕ, d < p → ∀ F, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) F →
          Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
            (schemeEtaleObj Y (pullback.fst g eV)) p F) := by
        intro p hp F hF
        let a' : pullback g eV ⟶ pullback g eU :=
          pullback.lift (pullback.fst g eV) (pullback.snd g eV ≫ c) (by
            rw [pullback.condition, Category.assoc, hc])
        have ha'fst : a' ≫ pullback.fst g eU = pullback.fst g eV :=
          pullback.lift_fst _ _ _
        have ha'snd : a' ≫ pullback.snd g eU = pullback.snd g eV ≫ c :=
          pullback.lift_snd _ _ _
        have hpb : IsPullback a' (pullback.snd g eV) (pullback.snd g eU) c := by
          refine IsPullback.of_right ?_ ha'snd (IsPullback.of_hasPullback _ _)
          rw [ha'fst, hc]
          exact IsPullback.of_hasPullback _ _
        haveI : Etale a' := by
          haveI : Etale (a' ≫ pullback.fst g eU) := by
            rw [ha'fst]
            infer_instance
          exact Etale.of_comp a' (pullback.fst g eU)
        haveI : IsAffineHom c := inferInstance
        haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@IsAffineHom)
            (pullback.snd g eU) := by
          constructor
          intro Z W f' g' g pb hg
          exact AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback pb hg
        haveI : IsAffineHom a' := by
          have h1 : IsAffineHom (pullback.fst (pullback.snd g eU) c) :=
            MorphismProperty.pullback_fst _ _ inferInstance
          rw [← hpb.isoPullback_hom_fst]
          infer_instance
        haveI := hd F hF (pullback g eV) a' (fun V hV => IsAffineOpen.preimage hV a') p hp.le
        haveI : HasExt (Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor)
            AddCommGrpCat.{u + 1}) := HasExt.standard _
        haveI : (Scheme.Etale.forget Y).Faithful := inferInstance
        have hkIso : Scheme.Etale.mk
            ((⊤ : (pullback g eV).Opens).ι ≫ (a' ≫ pullback.fst g eU)) ≅
            Scheme.Etale.mk (pullback.fst g eV) :=
          ⟨(Scheme.Etale.forget Y).preimage (Over.homMk (Scheme.topIso (pullback g eV)).hom (by
              show (Scheme.topIso (pullback g eV)).hom ≫ pullback.fst g eV =
                (⊤ : (pullback g eV).Opens).ι ≫ (a' ≫ pullback.fst g eU)
              rw [Scheme.topIso_hom, ha'fst])),
            (Scheme.Etale.forget Y).preimage (Over.homMk (Scheme.topIso (pullback g eV)).inv (by
              show (Scheme.topIso (pullback g eV)).inv ≫
                  ((⊤ : (pullback g eV).Opens).ι ≫ (a' ≫ pullback.fst g eU)) =
                pullback.fst g eV
              rw [ha'fst, ← Category.assoc, ← Scheme.topIso_hom,
                Iso.inv_hom_id, CategoryTheory.Category.id_comp])), by
              apply (Scheme.Etale.forget Y).map_injective
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
                CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
              exact (CategoryTheory.Over.homMk_comp _ _ _ _).symm.trans (by
                congr 1
                exact Iso.hom_inv_id _), by
              apply (Scheme.Etale.forget Y).map_injective
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
                CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
              exact (CategoryTheory.Over.homMk_comp _ _ _ _).symm.trans (by
                congr 1
                exact Iso.inv_hom_id _)⟩
        have eTop : openEtaleObj (a' ≫ pullback.fst g eU) ⊤ ≅
            schemeEtaleObj Y (pullback.fst g eV) :=
          (CategoryTheory.inducedFunctor
            (fun A : SchemeChartEtaleObjectData (schemeStack Y).toSchPseudofunctor =>
              A.object)).mapIso ((schemeEtaleComparisonFunctor Y).mapIso hkIso)
        have hsub2 : Subsingleton (((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).obj F).H' p
            (schemeEtaleObj Y (pullback.fst g eV))) := by
          have e2 := (Sheaf.cohomologyPresheaf ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).obj F) p).mapIso
            eTop.op.symm
          exact Function.Surjective.subsingleton
            (CategoryTheory.ConcreteCategory.bijective_of_isIso e2.hom).2
        refine Stacks.Cohomology.isZero_moduleCohomology_of_subsingleton_sheafH' _ _ _ _ ?_
        exact (CategoryTheory.Abelian.Ext.chgUniv).subsingleton_congr.mp hsub2
      have hB : ∀ U' : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
          ∃ 𝒰 : PreZeroHypercover.{u + 1} U',
            𝒰.sieve₀ ∈ etaleTopology (schemeStack Y).toSchPseudofunctor U' ∧
            ∀ i, 𝒰.X i ∈ {V | IsAffineEtaleObject V} := by
        intro U'
        refine ⟨Presieve.preZeroHypercover (fun V (_ : V ⟶ U') => IsAffineEtaleObject V), ?_, ?_⟩
        · rw [preZeroHypercover_sieve₀_eq_generate]
          exact affineEtale_coversByProperty _ U'
        · intro i
          obtain ⟨⟨V, -⟩, hf⟩ := i
          rw [Presieve.preZeroHypercover_X]
          exact hf
      have hvanB : ∀ V ∈ {V | IsAffineEtaleObject V}, ∀ p : ℕ, 0 < p → ∀ F,
          SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) F →
          Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) V p F) := by
        intro V hV p hp F hF
        exact etale_vanishing (schemeStack_isDeligneMumford Y) V hV p hp F hF
      have hG1 := derivedSectionsOverObject_homology_isZero_of_isLE_and_qcohBound
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) {V | IsAffineEtaleObject V} hB hvanB
        (schemeEtaleObj Y (pullback.fst g eV)) d hvanU
        (DerivedCategory.Q.obj I) hKIqc (a - 1) hKLE j hj
      exact exactAt_sectionsOverObject_of_isZero_derivedSectionsOverObject
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) _ I j hG1
    -- sections of the direct image complex over a chart are exact
    have hsec : ∀ {SV : Scheme.{u}} (hSV : IsAffine SV) {eV : SV ⟶ T} [Etale eV]
        {c : SV ⟶ SU} (hc : c ≫ eU = eV) (j : ℤ), (a - 1) + d < j →
        (((Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
            (etaleTopology (schemeStack T).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
            (schemeEtaleObj T eV)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).ExactAt j := by
      intro SV hSV eV _ c hc j hj
      obtain ⟨s, hs⟩ := exists_sectionPair_cartesian_pullback g (eV := eV)
      obtain ⟨eSec⟩ := stackProperDirectImageSectionsIso (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)
        (schemeEtaleObj T eV) (schemeEtaleObj Y (pullback.fst g eV)) s hs
      have eCx : (((Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
            (etaleTopology (schemeStack T).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
            (schemeEtaleObj T eV)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≅
          (((Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
            (etaleTopology (schemeStack Y).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
            (schemeEtaleObj Y (pullback.fst g eV))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) :=
        (NatIso.mapHomologicalComplex eSec (ComplexShape.up ℤ)).app I
      have hex := hG2 hSV hc j hj
      rw [HomologicalComplex.exactAt_iff_isZero_homology] at hex ⊢
      exact hex.of_iso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) j).mapIso eCx)
    have hG3 : Limits.IsZero
        ((((((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          I).homology j).over U)) := by
      refine cohomologyOver_isZero_of_exactAt_sectionsOverObject
        (etaleTopology (schemeStack T).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) _ U j
        (fun A => ∃ SV : Scheme.{u}, IsAffine SV ∧ ∃ eV : SV ⟶ T, ∃ _ : Etale eV,
          Nonempty (A ≅ schemeEtaleObj T eV)) ?_ ?_
      · intro V f
        have hle : Sieve.generate (fun A (_ : A ⟶ V) => IsAffineEtaleObject A) ≤
            Sieve.generate (fun A (_ : A ⟶ V) => ∃ SV : Scheme.{u}, IsAffine SV ∧
              ∃ eV : SV ⟶ T, ∃ _ : Etale eV, Nonempty (A ≅ schemeEtaleObj T eV)) :=
          Sieve.generate_mono (by
            intro A f hA
            obtain ⟨S, hS, e, he, hnon⟩ :=
              exists_schemeEtaleObj_iso_of_isAffineEtaleObject A hA
            exact ⟨S, hS, e, he, hnon⟩)
        exact (etaleTopology (schemeStack T).toSchPseudofunctor).superset_covering hle
          (affineEtale_coversByProperty _ V)
      · intro A hA f
        obtain ⟨SV, hSV, eV, heV, ⟨eA⟩⟩ := hA
        haveI : Etale eV := heV
        obtain ⟨c, hc, -⟩ := exists_scheme_hom_comp_of_schemeEtaleObj_hom
          (eA.inv ≫ f ≫ eUiso.hom)
        have hex := hsec hSV hc j (by omega)
        have eF2 : (Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
              (etaleTopology (schemeStack T).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) A) ≅
            (Stacks.Cohomology.Localization.OfEssentiallySmall.sectionsOverObject.{u + 1, u + 1}
              (etaleTopology (schemeStack T).toSchPseudofunctor) (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
              (schemeEtaleObj T eV)) :=
          NatIso.ofComponents (fun M =>
            { hom := (forget₂ _ _).map (M.val.map (eA.op.symm).hom)
              inv := (forget₂ _ _).map (M.val.map eA.op.hom)
              hom_inv_id := by
                have h := congrArg
                  (fun f => (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op A))) AddCommGrpCat.{u + 1}).map f)
                  (M.val.map_comp (eA.op.symm).hom eA.op.hom)
                have h2 : (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op A))) AddCommGrpCat.{u + 1}).map
                    (M.val.map (𝟙 (Opposite.op A))) = 𝟙 _ := by
                  ext x
                  simp only [PresheafOfModules.map_id]
                  rfl
                have h3 : (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op A))) AddCommGrpCat.{u + 1}).map
                    (M.val.map (𝟙 (Opposite.op A))) =
                    (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op A))) AddCommGrpCat.{u + 1}).map
                    (M.val.map ((eA.op.symm).hom ≫ eA.op.hom)) := by
                  rw [show (eA.op.symm).hom ≫ eA.op.hom = 𝟙 _ from (eA.op).inv_hom_id]
                rw [← h3, h2] at h
                exact h.symm
              inv_hom_id := by
                have h := congrArg
                  (fun f => (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op (schemeEtaleObj T eV)))) AddCommGrpCat.{u + 1}).map f)
                  (M.val.map_comp eA.op.hom (eA.op.symm).hom)
                have h2 : (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op (schemeEtaleObj T eV)))) AddCommGrpCat.{u + 1}).map
                    (M.val.map (𝟙 (Opposite.op (schemeEtaleObj T eV)))) = 𝟙 _ := by
                  ext x
                  simp only [PresheafOfModules.map_id]
                  rfl
                have h3 : (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op (schemeEtaleObj T eV)))) AddCommGrpCat.{u + 1}).map
                    (M.val.map (𝟙 (Opposite.op (schemeEtaleObj T eV)))) =
                    (forget₂ (ModuleCat.{u + 1}
                    ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
                      (Opposite.op (schemeEtaleObj T eV)))) AddCommGrpCat.{u + 1}).map
                    (M.val.map (eA.op.hom ≫ (eA.op.symm).hom)) := by
                  rw [show eA.op.hom ≫ (eA.op.symm).hom = 𝟙 _ from (eA.op).hom_inv_id]
                rw [← h3, h2] at h
                exact h.symm }) (by
            intro M N f
            ext x
            exact (PresheafOfModules.naturality_apply f.val (eA.op.symm).hom x).symm)
        have eCx2 := (NatIso.mapHomologicalComplex eF2 (ComplexShape.up ℤ)).app
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        rw [HomologicalComplex.exactAt_iff_isZero_homology] at hex ⊢
        exact hex.of_iso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) j).mapIso eCx2)
    have iso1 : (HomologicalComplex.homologyFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
          (ComplexShape.up ℤ) j).obj
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
        (DerivedCategory.homologyFunctor _ j).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.TStructure.t.truncLT a).obj M)) :=
      ((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) j).app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ j).mapIso eF.symm
    refine hG3.of_iso ?_
    exact (SheafOfModules.overFunctor.{u + 1, u + 1, u + 1, u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).mapIso iso1.symm
  refine ⟨a, ?_, ?_⟩
  · exact key q le_rfl (by omega)
  · exact key (q + 1) (by omega) le_rfl

end HodgeAtoms.Stack
