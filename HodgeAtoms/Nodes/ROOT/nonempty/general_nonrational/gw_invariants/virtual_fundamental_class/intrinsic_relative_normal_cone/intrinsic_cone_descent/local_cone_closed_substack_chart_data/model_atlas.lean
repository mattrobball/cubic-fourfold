module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation.atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On a chart with a scalar presentation, the model atlas is a smooth surjective presentation of
the model quotient, scaling an atlas point gives the atlas point of the scaled cone point, and the
zero section is the atlas point of a cone point with linear form zero. -/
theorem CotangentNormalSheafCharts.HasScalarPresentation.atlas_facts
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {c : RelativeConeEmbeddingChart p}
    (h : model.HasScalarPresentation c) :
    letI := c.isClosedImmersion
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
    let cone := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
    IsRepresentableWith (HoldsViaSome @Smooth) (model.atlas c) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (model.atlas c) ∧
    (∀ (T : Over c.U) (s : Γ(T.left, ⊤)) (t : T ⟶ cone),
      ∃ scaled : T ⟶ cone,
        relativeSpecSymmetricAlgebraPullbackHomEquiv I T scaled =
            relativeSpecSymmetricAlgebraPullbackHomEquiv I T t ≫
              Scheme.Modules.globalSectionsSmul _ s ∧
          Nonempty (((model.quotientAction c).m T.left s).obj
              (((model.atlas c).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩) ≅
            ((model.atlas c).app ⟨op T.left⟩).toFunctor.obj ⟨⟨scaled.left⟩⟩)) ∧
    (∀ T : Over c.U, ∃ z₀ : T ⟶ cone,
      relativeSpecSymmetricAlgebraPullbackHomEquiv I T z₀ = 0 ∧
        Nonempty (((model.quotientAction c).zeroSection.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          ((model.atlas c).app ⟨op T.left⟩).toFunctor.obj ⟨⟨z₀.left⟩⟩)) := by
  intro I cone
  let := c.isClosedImmersion
  have pres := h.presentation
  dsimp only at pres
  obtain ⟨φ, action, transport, scale, atlasSection, α, hG, hatlas, htransport, ⟨hα⟩, hnormal⟩ :=
    pres
  obtain ⟨⟨C₁, e, ρ, hρs, hρj, ⟨hρ⟩⟩, hscale, hzero⟩ :=
    normalChartScalarPresentation_atlas (X := X) (N := model.normal) model.projection c.toSource
      (model.ground c) hG _ action scale _ atlasSection α hnormal
  have hφ : ∀ W, (φ.left.app W).toFunctor.IsEquivalence := fun W =>
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1
      hatlas.fiberwiseEquiv W.as.unop
  let q := model.equivalence c
  let f : (schemeStack cone.left).toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor :=
    model.atlas c
  -- representability
  let em : (schemeStack cone.left).toSchPseudofunctor ⟶ (schemeStack C₁).toSchPseudofunctor :=
    schemeStackMap e.inv
  have hem : ∀ W, (em.app W).toFunctor.IsEquivalence := fun W => by
    have : (em.app W).toFunctor.Faithful :=
      ⟨fun _ => schemeStack_hom_subsingleton _ _ _ _ _⟩
    have : (em.app W).toFunctor.Full := ⟨fun {z₁ z₂} g => by
      have hz : schemeStackObj z₁ = schemeStackObj z₂ :=
        (cancel_mono e.inv).1 (Discrete.eq_of_hom g)
      exact ⟨(schemeStack_iso_mk hz).hom, schemeStack_hom_subsingleton _ _ _ _ _⟩⟩
    have : (em.app W).toFunctor.EssSurj := ⟨fun y => by
      let w : (schemeStack cone.left).toSchPseudofunctor.obj W :=
        ULift.up (Discrete.mk (schemeStackObj y ≫ e.hom))
      refine ⟨w, ⟨schemeStack_iso_mk ?_⟩⟩
      change (schemeStackObj y ≫ e.hom) ≫ e.inv = schemeStackObj y
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]⟩
    exact { }
  have hcancel : em ≫ (schemeStackMap e.hom : (schemeStack C₁).toSchPseudofunctor ⟶
      (schemeStack cone.left).toSchPseudofunctor) ≅ 𝟙 _ :=
    schemeStackStrongTransIso (fun _ x => by
      change (schemeStackObj x ≫ e.inv) ≫ e.hom = schemeStackObj x
      rw [Category.assoc, e.inv_hom_id, Category.comp_id])
  have hρq : ρ ≅ (schemeStackMap e.hom : (schemeStack C₁).toSchPseudofunctor ⟶
      (schemeStack cone.left).toSchPseudofunctor) ≫ f ≫ q.hom :=
    hρ ≪≫ whiskerLeftIso _ (associator _ _ _ ≪≫ whiskerLeftIso f hα)
  have hf : em ≫ ρ ≫ q.inv ≅ f :=
    whiskerLeftIso em (whiskerRightIso hρq q.inv ≪≫ associator _ _ _ ≪≫
        whiskerLeftIso _ (associator _ _ _ ≪≫ whiskerLeftIso f q.unit.symm ≪≫ rightUnitor f)) ≪≫
      (associator _ _ _).symm ≪≫ whiskerRightIso hcancel f ≪≫ leftUnitor f
  have hrep : ∀ P : BaseHomProperty.{0}, IsRepresentableWith P ρ → IsRepresentableWith P f := by
    intro P hP
    have h1 := isRepresentableWith_postcomp_of_equivalenceData hP q.inv q.hom q.counit q.unit.symm
    have h2 := IsRepresentableWith.comp_equivalence
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence em) (f := ρ ≫ q.inv) h1
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h2
    exact isRepresentableWith_of_iso hf h2
  refine ⟨hrep _ hρs, hrep _ hρj, fun T s t => ?_, fun T => ?_⟩
  · obtain ⟨scaled, hpt, ⟨iso⟩⟩ := hscale T s t
    refine ⟨scaled, hpt, ?_⟩
    have := hφ ⟨op T.left⟩
    have h1 := (transport.actMod T.left s).app
      (((model.atlas c).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩)
    simp only [Functor.comp_obj] at h1
    rw [htransport] at h1
    exact ⟨(φ.left.app ⟨op T.left⟩).toFunctor.preimageIso (h1 ≪≫ iso)⟩
  · obtain ⟨z₀, hpt, ⟨iso⟩⟩ := hzero T
    refine ⟨z₀, hpt, ?_⟩
    have := hφ ⟨op T.left⟩
    let g : (schemeStack c.U).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨T.hom⟩⟩
    have h1 := (transport.zeroMod.hom.as.app ⟨op T.left⟩).toNatTrans.app g
    have : IsIso h1 := by
      have : IsGroupoid ((conormalTranslationQuotient
          (⟨model.differential c⟩ : I ⟶ model.cotangent c)).X.toSchPseudofunctor.obj
            ⟨op T.left⟩) :=
        (conormalTranslationQuotient (⟨model.differential c⟩ : I ⟶ model.cotangent c)).X.isGroupoid
          _
      exact IsGroupoid.all_isIso _
    have h2 := asIso h1
    rw [htransport] at h2
    exact ⟨(φ.left.app ⟨op T.left⟩).toFunctor.preimageIso (h2 ≪≫ iso)⟩

end HodgeAtoms.Stack
