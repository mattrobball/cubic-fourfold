module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_of_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.space_rep_coproduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.etale_of_coproduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.transport_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.structure_map_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_cover_general
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_desc_general
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_iso_general
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg

/-!
# The coproduct chart of a finite family of affine charts, in two halves

Split out of `dm_stack_qcoh_derived_category.lean` so that the coproduct-chart construction for
`affineSlice_finiteAffineChartCoproduct` does not rebuild that file while it is developed.

* `affineSlice_coproductChart_of_presentations` (the object half): from a choice of affine
  scheme presentations `A k` of the charts `W' k` it builds the coproduct chart `V` over `U`,
  its legs `ι k`, a presentation `ψ` of `V.left.V` by the scheme coproduct `∐ A`, and the
  compatibility `ι k.φ ≫ ψ = e k ≫ ofScheme.map (Sigma.ι A k)`.

* `affineSlice_chartCoproduct_colimit` (the colimit half): for any small family of charts `W' k`
  with scheme presentations `A k`, any chart `V` over `U` with legs `ι k` and a presentation `ψ`
  by `∐ A` as above is the coproduct of the family `W'` in the slice of charts over `U`. The
  charts may satisfy any fixed property of scheme morphisms, étale charts being the case of the
  small étale site.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The coproduct inclusions of a small family of schemes form an fppf covering presieve of the
coproduct: each inclusion is flat and locally of finite presentation, and the inclusions are
jointly surjective on points. -/
private theorem coproduct_summands_fppf_cover {I : Type} [Small.{u} I] (A : I → Scheme.{u}) :
    Presieve.ofArrows A (fun i => Limits.Sigma.ι A i) ∈ Scheme.fppfPrecoverage (∐ A) := by
  rw [show Scheme.fppfPrecoverage = Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
    Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨?_, fun i => ⟨inferInstance, inferInstance⟩⟩
  intro x
  have hx : x ∈ (⊤ : Scheme.Opens (∐ A)) := trivial
  rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover A)] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

/-- Evaluation of a strong transformation composed with a scheme-stack map is the pullback of
the evaluation: `eval(h_ι ≫ η) ≅ ι^* eval(η)`. -/
theorem eval_vcomp_schemeStackMap {X : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (ι : T ⟶ S) (η : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) :
    Nonempty ((StackInGroupoids.yonedaEquiv T X).functor.obj
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap ι) η) ≅
      (X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
        ((StackInGroupoids.yonedaEquiv S X).functor.obj η)) := by
  refine ⟨?_⟩
  -- unfold the 2-Yoneda evaluation on both sides; the app of the vertical composite
  -- `vcomp (schemeStackMap ι) η` at `.mk (op T)` is `schemeStackMap ι ≫ η` there, so the
  -- evaluation of the composite is `η` applied to the image of `𝟙 T` under `schemeStackMap ι`
  show (η.app (.mk (op T))).toFunctor.obj
      (((schemeStackMap ι).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))) ≅
    (X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
      ((η.app (.mk (op S))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S)))
  -- `schemeStackMap ι` sends the identity of `T` to `ι`
  have halpha : ((schemeStackMap ι).app (.mk (op T))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T)) =
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T ≫ ι)) := by
    rw [schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective ?_
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Equiv.apply_symm_apply]
    rfl
  rw [halpha]
  -- the pullback along `ι` sends the identity of `S` to `ι`
  have hP : ((schemeStack S).toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S)) =
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T ≫ ι)) :=
    rfl
  rw [← hP]
  exact (Cat.Hom.toNatIso (η.naturality ι.op.toLoc)).app
    ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S))

/-- Over a scheme with no points, morphisms between two objects of a fibre of a stack in groupoids
are unique: the empty family is an fppf covering, so the fibre embeds fully faithfully into
descent data on the empty family, which have unique morphisms. -/
private theorem subsingleton_fibreHom_of_isEmpty (X : StackInGroupoids.{u}) {Y : Scheme.{u}}
    (hY : IsEmpty Y) (a b : X.toSchPseudofunctor.obj ⟨op Y⟩) : Subsingleton (a ⟶ b) := by
  set E : Empty → Scheme.{u} := fun i => Empty.elim i with hE
  have hcov : Sieve.ofArrows E (fun i : Empty => Empty.elim i) ∈ Scheme.fppfTopology Y := by
    show Sieve.generate (Presieve.ofArrows E (fun i : Empty => Empty.elim i)) ∈ _
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
    exact Scheme.bot_mem_grothendieckTopology (P := @Flat ⊓ @LocallyOfFinitePresentation) Y
  have heq := Pseudofunctor.isEquivalence_toDescentData
    (F := X.toSchPseudofunctor) (f := fun i : Empty => Empty.elim i) hcov
  set T := X.toSchPseudofunctor.toDescentData (fun i : Empty => Empty.elim i) with hT
  have hsub : Subsingleton (T.obj a ⟶ T.obj b) :=
    ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i => Empty.elim i)⟩
  exact ⟨fun φ ψ => heq.faithful.map_injective (hsub.elim (T.map φ) (T.map ψ))⟩

/-- Two strong transformations from the stack of a coproduct of schemes into a stack in
groupoids are isomorphic (by an invertible modification) as soon as their composites with the
stack maps of the coproduct inclusions are isomorphic. -/
private theorem coproduct_strongTrans_iso_ofComponents {X : StackInGroupoids.{u}}
    {I : Type} [Small.{u} I] (A : I → Scheme.{u})
    (η₁ η₂ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (h : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (A i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) η₁)
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) η₂))) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (∐ A)).toSchPseudofunctor) (G := X.toSchPseudofunctor)) η₁ η₂) := by
  classical
  -- Evaluate both transformations at the identity of the coproduct (2-Yoneda).
  set x₁ := (StackInGroupoids.yonedaEquiv (∐ A) X).functor.obj η₁ with hx₁
  set x₂ := (StackInGroupoids.yonedaEquiv (∐ A) X).functor.obj η₂ with hx₂
  -- Componentwise isomorphisms of the pulled-back evaluations.
  have hφ : ∀ i, Nonempty
      ((X.toSchPseudofunctor.map (Limits.Sigma.ι A i).op.toLoc).toFunctor.obj x₁ ≅
        (X.toSchPseudofunctor.map (Limits.Sigma.ι A i).op.toLoc).toFunctor.obj x₂) := by
    intro i
    obtain ⟨e⟩ := h i
    obtain ⟨e₁⟩ := eval_vcomp_schemeStackMap (Limits.Sigma.ι A i) η₁
    obtain ⟨e₂⟩ := eval_vcomp_schemeStackMap (Limits.Sigma.ι A i) η₂
    exact ⟨e₁.symm ≪≫ (StackInGroupoids.yonedaEquiv (A i) X).functor.mapIso e ≪≫ e₂⟩
  let φ : ∀ i, (X.toSchPseudofunctor.map (Limits.Sigma.ι A i).op.toLoc).toFunctor.obj x₁ ≅
      (X.toSchPseudofunctor.map (Limits.Sigma.ι A i).op.toLoc).toFunctor.obj x₂ :=
    fun i => Classical.choice (hφ i)
  have hmono : ∀ i, Mono (Limits.Sigma.ι A i) := by
    intro i
    have hoi : IsOpenImmersion (Limits.Sigma.ι A i) := by
      rw [← sigmaOpenCover_f A i]
      exact (sigmaOpenCover A).map_prop i
    infer_instance
  -- Glue them by fppf descent along the coproduct inclusions.
  have heq := Pseudofunctor.isEquivalence_toDescentData X.toSchPseudofunctor
    (fun i => Limits.Sigma.ι A i)
    (Precoverage.generate_mem_toGrothendieck (coproduct_summands_fppf_cover A))
  set T := X.toSchPseudofunctor.toDescentData (fun i => Limits.Sigma.ι A i) with hT
  have α : T.obj x₁ ≅ T.obj x₂ := by
    refine Pseudofunctor.DescentData.isoMk φ ?_
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hfm : f₁ = f₂ := (hmono i₁).right_cancellation f₁ f₂ (hf₁.trans hf₂.symm)
      subst hfm
      rw [(T.obj x₁).hom_self q f₁ hf₁, (T.obj x₂).hom_self q f₁ hf₁]
      simp
    · have hY : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ hi
      exact @Subsingleton.elim _ (subsingleton_fibreHom_of_isEmpty X hY _ _) _ _
  have hfull : T.Full := heq.full
  have hfaithful : T.Faithful := heq.faithful
  have ex : x₁ ≅ x₂ := T.preimageIso α
  exact ⟨(StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex⟩

/-- Any two sections of the sheaf underlying an algebraic space over an empty scheme agree. -/
private theorem subsingleton_sections_of_isEmpty (F : AlgSpace.{u}) {Y : Scheme.{u}}
    (hY : IsEmpty Y) : Subsingleton (F.obj.obj (op Y)) := by
  have h := Types.isTerminalEquivUnique (F.obj.obj (op Y))
    (Sheaf.isTerminalOfBotCover ⟨F.obj, F.property.isSheaf⟩ Y
      (Scheme.bot_mem_grothendieckTopology (P := @Flat ⊓ @LocallyOfFinitePresentation) Y))
  letI := h
  exact inferInstance

/-- The transition morphism of the descent datum attached to a family of sections of the sheaf
of an algebraic space over the summands of a scheme coproduct: it exists because different
summands meet in the empty scheme, where the sheaf has a unique section. -/
private noncomputable def coproductSectionHom (F : AlgSpace.{u}) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u}) (t : ∀ k, F.obj.obj (op (A k))) {Y : Scheme.{u}} (q : Y ⟶ ∐ A)
    {i₁ i₂ : I} (f₁ : Y ⟶ A i₁) (f₂ : Y ⟶ A i₂)
    (hf₁ : f₁ ≫ Limits.Sigma.ι A i₁ = q) (hf₂ : f₂ ≫ Limits.Sigma.ι A i₂ = q) :
    ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).map f₁.op.toLoc).toFunctor.obj ⟨⟨t i₁⟩⟩ ⟶
      ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).map f₂.op.toLoc).toFunctor.obj ⟨⟨t i₂⟩⟩ := by
  by_cases h : i₁ = i₂
  · subst h
    have hfe : f₁ ≫ Limits.Sigma.ι A i₁ = f₂ ≫ Limits.Sigma.ι A i₁ := hf₁.trans hf₂.symm
    have hfm : f₁ = f₂ :=
      (inferInstance : Mono (Limits.Sigma.ι A i₁)).right_cancellation f₁ f₂ hfe
    subst hfm
    exact 𝟙 _
  · have hY : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h
    exact Pseudofunctor.ofPresheaf.homMk
      (show F.obj.map f₁.op (t i₁) = F.obj.map f₂.op (t i₂) from
        @Subsingleton.elim _ (subsingleton_sections_of_isEmpty F hY) _ _)

/-- The descent datum attached to a family of sections of the sheaf of an algebraic space over
the summands of a scheme coproduct. -/
private noncomputable def coproductSectionDescentData (F : AlgSpace.{u}) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u}) (t : ∀ k, F.obj.obj (op (A k))) :
    (Pseudofunctor.ofPresheaf.{u + 1} F.obj).DescentData (fun k => Limits.Sigma.ι A k) where
  obj k := ⟨⟨t k⟩⟩
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := coproductSectionHom F A t q f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    exact Subsingleton.elim _ _
  hom_self Y q i g hg := Subsingleton.elim _ _
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := Subsingleton.elim _ _

/-- Sections of the sheaf of an algebraic space over a coproduct of schemes are the same as
families of sections over the summands: restriction along the coproduct inclusions is injective,
and every family arises. -/
private theorem sections_coproduct_bijective (F : AlgSpace.{u}) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u}) :
    (∀ s₁ s₂ : F.obj.obj (op (∐ A)),
        (∀ k, F.obj.map (Limits.Sigma.ι A k).op s₁ = F.obj.map (Limits.Sigma.ι A k).op s₂) →
          s₁ = s₂) ∧
      ∀ t : (∀ k, F.obj.obj (op (A k))), ∃ s : F.obj.obj (op (∐ A)),
        ∀ k, F.obj.map (Limits.Sigma.ι A k).op s = t k := by
  classical
  have hcov := Precoverage.generate_mem_toGrothendieck (coproduct_summands_fppf_cover A)
  haveI : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).IsStack Scheme.fppfPrecoverage.toGrothendieck :=
    (Pseudofunctor.isStack_ofPresheaf_iff F.obj
      Scheme.fppfPrecoverage.toGrothendieck).2
      ((isSheaf_iff_isSheaf_of_type (J := Scheme.fppfPrecoverage.toGrothendieck)
        F.obj).1 F.property.isSheaf)
  have hess : ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
      (fun k => Limits.Sigma.ι A k)).EssSurj := by
    have := Pseudofunctor.isEquivalence_toDescentData
      (F := Pseudofunctor.ofPresheaf.{u + 1} F.obj) (f := fun k => Limits.Sigma.ι A k) hcov
    infer_instance
  have hff := Pseudofunctor.isEquivalence_toDescentData
    (F := Pseudofunctor.ofPresheaf.{u + 1} F.obj) (f := fun k => Limits.Sigma.ι A k) hcov
  constructor
  · -- injective
    intro s₁ s₂ h
    have eiso :
        ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
            (fun k => Limits.Sigma.ι A k)).obj
          (⟨⟨s₁⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).obj (.mk (op (∐ A)))) ≅
        ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
            (fun k => Limits.Sigma.ι A k)).obj
          (⟨⟨s₂⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).obj (.mk (op (∐ A)))) :=
      Pseudofunctor.DescentData.isoMk
        (fun k => Pseudofunctor.ofPresheaf.isoMk (P := F.obj) (X := op (A k))
          (h k))
        (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => Subsingleton.elim _ _)
    obtain ⟨m, hm⟩ := hff.full.map_surjective eiso.hom
    have hxx := Pseudofunctor.ofPresheaf.eq_of_hom (P := F.obj) (X := op (∐ A)) m
    exact hxx
  · -- surjective
    intro t
    obtain ⟨M, ⟨α⟩⟩ := hess.mem_essImage (coproductSectionDescentData F A t)
    refine ⟨M.down.as, fun k => ?_⟩
    have hxx := Pseudofunctor.ofPresheaf.eq_of_hom (P := F.obj) (X := op (A k))
      (α.hom.hom k)
    exact hxx

/-- A morphism from the algebraic space of a coproduct of schemes into an algebraic space is
uniquely determined by its components along the coproduct inclusions, and every compatible
family of components arises. -/
private theorem algSpaceHom_coproduct_desc {F : AlgSpace.{u}} {I : Type} [Small.{u} I]
    (A : I → Scheme.{u}) :
    Function.Bijective fun (φ : AlgSpace.ofScheme.obj (∐ A) ⟶ F) (k : I) =>
      AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ φ := by
  obtain ⟨hinj, hsurj⟩ := sections_coproduct_bijective F A
  constructor
  · intro φ₁ φ₂ h
    refine (AlgSpace.homFromSchemeEquiv (∐ A) F).injective (hinj _ _ fun k => ?_)
    rw [← AlgSpace.homFromSchemeEquiv_precomp (Limits.Sigma.ι A k) F φ₁,
      ← AlgSpace.homFromSchemeEquiv_precomp (Limits.Sigma.ι A k) F φ₂]
    exact congrArg (AlgSpace.homFromSchemeEquiv (A k) F) (congrFun h k)
  · intro ψ
    obtain ⟨s, hs⟩ := hsurj (fun k => AlgSpace.homFromSchemeEquiv (A k) F (ψ k))
    refine ⟨(AlgSpace.homFromSchemeEquiv (∐ A) F).symm s, funext fun k => ?_⟩
    have hk : AlgSpace.homFromSchemeEquiv (A k) F
        (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫
          (AlgSpace.homFromSchemeEquiv (∐ A) F).symm s) =
        AlgSpace.homFromSchemeEquiv (A k) F (ψ k) := by
      rw [AlgSpace.homFromSchemeEquiv_precomp,
        (AlgSpace.homFromSchemeEquiv (∐ A) F).apply_symm_apply]
      exact hs k
    exact (AlgSpace.homFromSchemeEquiv (A k) F).injective hk

/-- Representability with property `P` descends along the presentation-transport of a strong
transformation: if the original chart map is representable with property `P`, so is its
transport to a presenting scheme. -/
private theorem isRepresentableWith_presentation_transport {P : BaseHomProperty.{u}}
    {X : StackInGroupoids.{u}} {V : AlgSpace.{u}} {A : Scheme.{u}}
    (e : V ≅ AlgSpace.ofScheme.obj A)
    (v : Pseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} V.obj)
      X.toSchPseudofunctor)
    (hv : IsRepresentableWith P v) :
    IsRepresentableWith P (Pseudofunctor.StrongTrans.vcomp
      (CategoryTheory.Pseudofunctor.ofPresheafMap (P := yoneda.obj A) (Q := V.obj)
        e.inv.hom) v) := by
  -- the presentation isomorphism underlies an isomorphism of presheaves
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 (yoneda.obj A) :=
    congrArg (fun m : AlgSpace.ofScheme.obj A ⟶ AlgSpace.ofScheme.obj A => m.hom) e.inv_hom_id
  have hhom : e.hom.hom ≫ e.inv.hom = 𝟙 V.obj :=
    congrArg (fun m : V ⟶ V => m.hom) e.hom_inv_id
  -- precompose with the fibrewise equivalence of the discrete stacks induced by the
  -- presentation isomorphism: its hom 1-morphism is exactly the transported stack map
  exact IsRepresentableWith.comp_equivalence
    (Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := Pseudofunctor.ofPresheafMap.{u + 1} e.inv.hom)
      (g := Pseudofunctor.ofPresheafMap.{u + 1} e.hom.hom)
      ((Pseudofunctor.ofPresheafMapId.{u + 1} (yoneda.obj A)).symm ≪≫
        eqToIso (congrArg (fun t : yoneda.obj A ⟶ yoneda.obj A =>
          Pseudofunctor.ofPresheafMap.{u + 1} t) hinv.symm) ≪≫
        Pseudofunctor.ofPresheafMapComp.{u + 1} e.inv.hom e.hom.hom)
      ((Pseudofunctor.ofPresheafMapComp.{u + 1} e.hom.hom e.inv.hom).symm ≪≫
        eqToIso (congrArg (fun t : V.obj ⟶ V.obj =>
          Pseudofunctor.ofPresheafMap.{u + 1} t) hhom) ≪≫
        Pseudofunctor.ofPresheafMapId.{u + 1} V.obj)) hv

/-- Representability with étale projections descends from the summands of a coproduct scheme to
the glued strong transformation from the stack of the coproduct. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep"]
theorem coproduct_etaleRep_of_summands (X : StackInGroupoids.{u}) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u})
    (q : ∀ i, (schemeStack (A i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (A i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) qσ) (q i)))
    (hEt : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i)) :
    IsRepresentableWith (HoldsViaSome @Etale) qσ := by
  classical
  have hX : IsGroupoidValued X.toSchPseudofunctor := by
    intro T
    exact X.isGroupoid T
  have hC : IsGroupoidValued (schemeStack (∐ A)).toSchPseudofunctor := by
    intro T
    infer_instance
  refine ⟨hC, hX, ?_⟩
  intro T t
  choose hRi hhRi using fun i => (hEt i).2.2 T t
  obtain ⟨R⟩ := coproductSpaceRep_of_summands X A q qσ hcompat t hRi
  obtain ⟨ι, ⟨hι⟩, hιb⟩ :=
    coproduct_spaceRep_isCoproduct X.toSchPseudofunctor A q qσ hcompat t R hRi
  refine ⟨R, holdsViaSome_etale_of_cofan ι hι R.toBase fun i => ?_⟩
  rw [hιb i]
  exact hhRi i

/-- Object half of the coproduct chart: from presentations of the charts `W' k` by affine
schemes `A k` it builds the coproduct chart over `U`, its legs, a presentation of its
underlying algebraic space by the scheme coproduct, and the compatibility of the legs with the
coproduct inclusions. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object"]
theorem affineSlice_coproductChart_of_presentations (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U) (A : Fin n → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k)) :
    ∃ (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A)),
      IsAffineEtaleObject V.left ∧
      ∀ k, EtaleSiteHom.φ (ι k).left ≫ ψ.hom =
        (e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k) := by
  classical
  haveI : Small.{u} (Fin n) := inferInstance
  set S : Scheme.{u} := ∐ A with hS
  -- the points of the charts over the presenting schemes, and their evaluations in `X`
  let hx : ∀ k : Fin n, X.toSchPseudofunctor.obj (.mk (op (A k))) := fun k =>
    ((W' k).left.v.app ⟨op (A k)⟩).toFunctor.obj
      (ULift.up (Discrete.mk ((e k).inv.hom.app (op (A k)) (𝟙 (A k)))))
  -- the coproduct point and the glued chart map
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack X A hx
  let hqσ : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv S X).inverse.obj x₀
  have hcompat : ∀ k, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (A k)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A k)) hqσ)
      (Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (W' k).left.v)) := by
    intro k
    obtain ⟨i₁⟩ := eval_vcomp_schemeStackMap (X := X) (Limits.Sigma.ι A k) hqσ
    obtain ⟨i₂⟩ := hx₀ k
    obtain ⟨i₃⟩ := chartTransport_yonedaEval (X := X) (e k) (W' k).left.v
    exact ⟨(StackInGroupoids.yonedaEquiv (A k) X).fullyFaithfulFunctor.preimageIso
      (i₁ ≪≫ (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv S X).counitIso.app x₀) ≪≫ i₂ ≪≫ i₃.symm)⟩
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) hqσ :=
    coproduct_etaleRep_of_summands X A
      (fun k => Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (W' k).left.v)
      hqσ hcompat
      (fun k => isRepresentableWith_presentation_transport (e k) _ (W' k).left.isEtale)
  -- the structure map to `U`, assembled from the slice structure maps of the `W' k`
  have hu : ∃ (m : AlgSpace.ofScheme.obj S ⟶ U.V) (ιu : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        hqσ
        (CategoryTheory.Pseudofunctor.ofPresheafMap m.hom ≫ U.v))),
    ∀ k : Fin n, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ m =
      (e k).inv ≫ EtaleSiteHom.φ (W' k).hom := by
    obtain ⟨m, hm⟩ := (algSpaceHom_coproduct_desc (F := U.V) A).2
      (fun k => (e k).inv ≫ EtaleSiteHom.φ (W' k).hom)
    have hm' : ∀ k, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ m =
        (e k).inv ≫ EtaleSiteHom.φ (W' k).hom := fun k => congrFun hm k
    refine ⟨m, ?_, hm'⟩
    apply coproduct_strongTrans_iso_ofComponents A
    intro k
    obtain ⟨c₁⟩ := hcompat k
    obtain ⟨c₂⟩ := coproductChart_structureMap_restrict X.toSchPseudofunctor U A W' e m hm' k
    exact ⟨c₁ ≪≫ c₂.symm⟩
  obtain ⟨m, ιu, hm⟩ := hu
  let Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj S, hqσ, hEt⟩
  let hV : EtaleSiteHom Vchart U :=
    EtaleSiteHom.ofComponents m (fun T x => EtaleSiteHom.α ⟨m, Classical.choice ιu⟩ T x)
      (fun {_ T'} u' x => EtaleSiteHom.α_naturality ⟨m, Classical.choice ιu⟩ u' x)
  -- the legs, lifted from the space maps `e k ≫ ι_k` lying over `U`
  have hlegs : ∀ k, ∃ ℓ : (W' k).left ⟶ Vchart,
      EtaleSiteHom.φ ℓ = (e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ∧
        ℓ ≫ hV = (W' k).hom := by
    intro k
    refine etaleSite_overLift (W' k).hom hV _ ?_
    change ((e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k)) ≫ m = _
    rw [Category.assoc, hm k, Iso.hom_inv_id_assoc]
  choose ℓ hℓφ hℓ using hlegs
  refine ⟨Over.mk hV, fun k => Over.homMk (ℓ k) (hℓ k), Iso.refl _, ?_, ?_⟩
  · exact ⟨S, inferInstance, ⟨Iso.refl _⟩⟩
  · -- the compatibility of the legs with the coproduct inclusions
    intro k
    exact (Category.comp_id _).trans (hℓφ k)

/-- Pointwise α of a composite, for charts with arbitrary property `P`. -/
private theorem etaleSiteHom_comp_α_hom_gen {X : StackInGroupoids.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P} (f : U ⟶ V) (g : V ⟶ W)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.α (f ≫ g) T x).hom =
      (EtaleSiteHom.α f T x).hom ≫
        (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
  change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (EtaleSiteHom.ofComponents (EtaleSiteHom.φ f ≫ EtaleSiteHom.φ g)
      (fun T x => EtaleSiteHom.α f T x ≪≫ EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x))
      _).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The pointwise isomorphisms of a morphism of charts with arbitrary property `P` are
compatible with equalities of points. -/
private theorem etaleSiteHom_α_hom_congr_gen {X : StackInGroupoids.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P} (f : EtaleSiteHom A B)
    (T : Scheme.{u}ᵒᵖ) {a b : A.V.obj.obj T} (e : a = b) :
    (A.v.app ⟨T⟩).toFunctor.map
        (⟨e⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) ≫ (f.α T b).hom =
      (f.α T a).hom ≫ (B.v.app ⟨T⟩).toFunctor.map
        (⟨congrArg (f.φ.hom.app T) e⟩ :
          (ULift.up (Discrete.mk (f.φ.hom.app T a))) ⟶
            (ULift.up (Discrete.mk (f.φ.hom.app T b)))) := by
  subst e
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- Colimit half of the coproduct chart: for a family `W' k` indexed by any type `K` (for instance
a small or a finite one) whose presenting schemes `A k` have a coproduct, a chart over `U` whose
underlying algebraic space is presented by the scheme coproduct of the `A k`, with legs compatible
with the coproduct inclusions, is the coproduct of the family in the slice of charts over `U`. The
charts may satisfy any fixed property `P` of scheme morphisms; the small étale site is the case
of étale charts. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_colimit"]
theorem affineSlice_chartCoproduct_colimit (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (hcomp : ∀ k, EtaleSiteHom.φ (ι k).left ≫ ψ.hom =
      (e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k)) :
    Nonempty (IsColimit (Cofan.mk V ι)) := by
  classical
  -- Uniqueness of a chart map out of `V`: two chart maps agreeing after precomposition with
  -- every leg `ι k` are equal, since the underlying algebraic-space map is determined
  -- componentwise over the scheme coproduct and the modification is determined by fppf
  -- descent along the pullbacks of the coproduct inclusions.
  have chart_unique : ∀ (Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
      (g1 g2 : EtaleSiteHom V.left Z') (g : ∀ k, EtaleSiteHom (W' k).left Z'),
      (∀ k, (ι k).left ≫ g1 = g k) → (∀ k, (ι k).left ≫ g2 = g k) → g1 = g2 := by
    intro Z' g1 g2 g hg1 hg2
    have hincAlg : ∀ k, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ ψ.inv =
        (e k).inv ≫ EtaleSiteHom.φ (ι k).left := by
      intro k
      have key : (e k).hom ≫ (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ ψ.inv) =
          EtaleSiteHom.φ (ι k).left := by
        rw [← Category.assoc, ← hcomp k, Category.assoc, ψ.hom_inv_id, Category.comp_id]
      calc AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ ψ.inv
          = (e k).inv ≫ ((e k).hom ≫
              (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ ψ.inv)) := by
            rw [← Category.assoc, (e k).inv_hom_id, Category.id_comp]
        _ = (e k).inv ≫ EtaleSiteHom.φ (ι k).left := by rw [key]
    have hφ : g1.φ = g2.φ := by
      have hcomp_i : ∀ (gi : EtaleSiteHom V.left Z'),
          (∀ k, (ι k).left ≫ gi = g k) → ∀ k,
          AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ (ψ.inv ≫ gi.φ) =
            (e k).inv ≫ (g k).φ := by
        intro gi hgi k
        have hφk : EtaleSiteHom.φ (ι k).left ≫ gi.φ = (g k).φ :=
          congrArg (fun h : EtaleSiteHom (W' k).left Z' => h.φ) (hgi k)
        calc AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ (ψ.inv ≫ gi.φ)
            = (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ ψ.inv) ≫ gi.φ :=
              (Category.assoc _ _ _).symm
          _ = ((e k).inv ≫ EtaleSiteHom.φ (ι k).left) ≫ gi.φ := by rw [hincAlg k]
          _ = (e k).inv ≫ (EtaleSiteHom.φ (ι k).left ≫ gi.φ) := Category.assoc _ _ _
          _ = (e k).inv ≫ (g k).φ := by rw [hφk]
      have hθeq : ψ.inv ≫ g1.φ = ψ.inv ≫ g2.φ := by
        apply (algSpaceHom_coproduct_desc_general A).1
        funext k
        show AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ (ψ.inv ≫ g1.φ) =
          AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ (ψ.inv ≫ g2.φ)
        rw [hcomp_i g1 hg1 k, hcomp_i g2 hg2 k]
      calc g1.φ = ψ.hom ≫ (ψ.inv ≫ g1.φ) := by
              rw [← Category.assoc, ψ.hom_inv_id, Category.id_comp]
        _ = ψ.hom ≫ (ψ.inv ≫ g2.φ) := by rw [hθeq]
        _ = g2.φ := by rw [← Category.assoc, ψ.hom_inv_id, Category.id_comp]
    cases g1 with | mk φ1 iso1 =>
    cases g2 with | mk φ2 iso2 =>
    change φ1 = φ2 at hφ
    subst hφ
    set a1 : EtaleSiteHom V.left Z' := ⟨φ1, iso1⟩ with ha1def
    set a2 : EtaleSiteHom V.left Z' := ⟨φ1, iso2⟩ with ha2def
    apply EtaleSiteHom.ext_α (show a1.φ = a2.φ from rfl)
    intro T x
    apply heq_of_eq
    -- the modification components agree after pullback to the cover of `T` by the
    -- fibre products with the summands `A k`
    let t : T.unop ⟶ ∐ A := ψ.hom.hom.app T x
    have hpreT : Presieve.ofArrows (fun k => pullback t (Limits.Sigma.ι A k))
        (fun k => pullback.fst t (Limits.Sigma.ι A k)) ∈
        Scheme.fppfPrecoverage T.unop := by
      have hcovA := coproduct_summands_fppf_cover_general A
      rw [show Scheme.fppfPrecoverage =
            Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
        Scheme.ofArrows_mem_precoverage_iff] at hcovA
      obtain ⟨hsurjA, hflatA⟩ := hcovA
      rw [show Scheme.fppfPrecoverage =
            Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
        Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun y => ?_, fun k => ⟨?_, ?_⟩⟩
      · obtain ⟨k, hk⟩ := hsurjA (t.base y)
        obtain ⟨a, ha⟩ := hk
        obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := t) (g := Limits.Sigma.ι A k) y a ha.symm
        exact ⟨k, z, hz1⟩
      · haveI : Flat (Limits.Sigma.ι A k) := (hflatA k).1
        infer_instance
      · haveI : LocallyOfFinitePresentation (Limits.Sigma.ι A k) := (hflatA k).2
        infer_instance
    have hcovT := Precoverage.generate_mem_toGrothendieck hpreT
    have heq := Pseudofunctor.isEquivalence_toDescentData (F := X.toSchPseudofunctor)
      (f := fun k => pullback.fst t (Limits.Sigma.ι A k)) hcovT
    have key : ∀ k,
        (X.toSchPseudofunctor.map (pullback.fst t (Limits.Sigma.ι A k)).op.toLoc).toFunctor.map
            (a1.α T x).hom =
          (X.toSchPseudofunctor.map (pullback.fst t (Limits.Sigma.ι A k)).op.toLoc).toFunctor.map
            (a2.α T x).hom := by
      intro k
      set Tk : Scheme.{u} := pullback t (Limits.Sigma.ι A k) with hTk
      set u : T ⟶ op Tk := (pullback.fst t (Limits.Sigma.ι A k)).op with hu
      set xk : V.left.V.obj.obj (op Tk) := V.left.V.obj.map u x with hxk
      have hαk : (a1.α (op Tk) xk).hom = (a2.α (op Tk) xk).hom := by
        set w : (W' k).left.V.obj.obj (op Tk) :=
          (e k).inv.hom.app (op Tk) (pullback.snd t (Limits.Sigma.ι A k)) with hw
        have hψinj : Function.Injective (ψ.hom.hom.app (op Tk)) := by
          apply Function.LeftInverse.injective (g := ψ.inv.hom.app (op Tk))
          intro z
          have h := congrArg (fun mm : V.left.V ⟶ V.left.V => mm.hom.app (op Tk) z)
            ψ.hom_inv_id
          exact h
        have hpt : (EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w = xk := by
          apply hψinj
          have hew : (e k).hom.hom.app (op Tk) w =
              pullback.snd t (Limits.Sigma.ι A k) := by
            have h2 := congrArg
              (fun mm : AlgSpace.ofScheme.obj (A k) ⟶ AlgSpace.ofScheme.obj (A k) =>
                mm.hom.app (op Tk) (pullback.snd t (Limits.Sigma.ι A k)))
              (e k).inv_hom_id
            exact h2
          have step1 : ψ.hom.hom.app (op Tk)
                ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w) =
              pullback.snd t (Limits.Sigma.ι A k) ≫ Limits.Sigma.ι A k := by
            have hh := congrArg
              (fun mm : (W' k).left.V ⟶ AlgSpace.ofScheme.obj (∐ A) =>
                mm.hom.app (op Tk) w) (hcomp k)
            have hh' : ψ.hom.hom.app (op Tk)
                  ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w) =
                (yoneda.map (Limits.Sigma.ι A k)).app (op Tk)
                  ((e k).hom.hom.app (op Tk) w) := hh
            rw [hew] at hh'
            exact hh'
          have step2 : ψ.hom.hom.app (op Tk) xk =
              pullback.fst t (Limits.Sigma.ι A k) ≫ t := by
            have hn := NatTrans.naturality_apply ψ.hom.hom u x
            exact hn
          rw [step1, step2, pullback.condition]
        have e1 : (EtaleSiteHom.α ((ι k).left ≫ a1) (op Tk) w).hom ≍
            (EtaleSiteHom.α (g k) (op Tk) w).hom := by
          rw [hg1 k]
        have e2 : (EtaleSiteHom.α ((ι k).left ≫ a2) (op Tk) w).hom ≍
            (EtaleSiteHom.α (g k) (op Tk) w).hom := by
          rw [hg2 k]
        have c1 := etaleSiteHom_comp_α_hom_gen (ι k).left a1 (op Tk) w
        have c2 := etaleSiteHom_comp_α_hom_gen (ι k).left a2 (op Tk) w
        have f1 : (EtaleSiteHom.α (ι k).left (op Tk) w).hom ≫
              (a1.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom ≍
            (EtaleSiteHom.α (g k) (op Tk) w).hom :=
          (heq_of_eq c1).symm.trans e1
        have f2 : (EtaleSiteHom.α (ι k).left (op Tk) w).hom ≫
              (a2.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom ≍
            (EtaleSiteHom.α (g k) (op Tk) w).hom :=
          (heq_of_eq c2).symm.trans e2
        have hαw : (a1.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom =
            (a2.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom := by
          have heq : (EtaleSiteHom.α (ι k).left (op Tk) w).hom ≫
                (a1.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom =
              (EtaleSiteHom.α (ι k).left (op Tk) w).hom ≫
                (a2.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom :=
            eq_of_heq (f1.trans f2.symm)
          exact (cancel_epi ((ι k).left.α (op Tk) w).hom).mp heq
        have congr1 := etaleSiteHom_α_hom_congr_gen a1 (op Tk) hpt
        have congr2 := etaleSiteHom_α_hom_congr_gen a2 (op Tk) hpt
        let fhpt : (ULift.up (Discrete.mk
            ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w))) ⟶
            ULift.up (Discrete.mk xk) := ⟨hpt⟩
        haveI : IsIso fhpt := ⟨⟨⟨hpt.symm⟩, Discrete.hom_eq, Discrete.hom_eq⟩⟩
        have hfin : (V.left.v.app ⟨op Tk⟩).toFunctor.map fhpt ≫ (a1.α (op Tk) xk).hom =
            (V.left.v.app ⟨op Tk⟩).toFunctor.map fhpt ≫ (a2.α (op Tk) xk).hom := by
          calc (V.left.v.app ⟨op Tk⟩).toFunctor.map fhpt ≫ (a1.α (op Tk) xk).hom
              = (a1.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom ≫
                  (Z'.v.app ⟨op Tk⟩).toFunctor.map
                    (⟨congrArg (a1.φ.hom.app (op Tk)) hpt⟩ :
                      (ULift.up (Discrete.mk
                        (a1.φ.hom.app (op Tk)
                          ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)))) ⟶
                        ULift.up (Discrete.mk (a1.φ.hom.app (op Tk) xk))) := congr1
            _ = (a2.α (op Tk) ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)).hom ≫
                  (Z'.v.app ⟨op Tk⟩).toFunctor.map
                    (⟨congrArg (a1.φ.hom.app (op Tk)) hpt⟩ :
                      (ULift.up (Discrete.mk
                        (a1.φ.hom.app (op Tk)
                          ((EtaleSiteHom.φ (ι k).left).hom.app (op Tk) w)))) ⟶
                        ULift.up (Discrete.mk (a1.φ.hom.app (op Tk) xk))) := by
                rw [hαw]
            _ = (V.left.v.app ⟨op Tk⟩).toFunctor.map fhpt ≫ (a2.α (op Tk) xk).hom :=
                congr2.symm
        exact (cancel_epi _).mp hfin
      have nat1 := EtaleSiteHom.α_naturality a1 u x
      have nat2 := EtaleSiteHom.α_naturality a2 u x
      have e : (V.left.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (a1.α T x).hom =
        (V.left.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (a2.α T x).hom := by
        rw [nat1, nat2, hαk]
      exact (cancel_epi _).mp e
    have hmap : (X.toSchPseudofunctor.toDescentData
          (fun k => pullback.fst t (Limits.Sigma.ι A k))).map (a1.α T x).hom =
        (X.toSchPseudofunctor.toDescentData
          (fun k => pullback.fst t (Limits.Sigma.ι A k))).map (a2.α T x).hom := by
      apply Pseudofunctor.DescentData.hom_ext
      intro k
      exact key k
    exact heq.faithful.map_injective hmap
  -- the chart coproduct: for any cocone `(Z, f k)` with legs over the family, the underlying
  -- algebraic-space map out of `V.left.V` is determined componentwise, its modification is
  -- determined componentwise through the 2-Yoneda equivalence, and the slice triangle holds.
  have hstep : ∀ (Z : Over U) (f : ∀ k, W' k ⟶ Z),
      ∃ h : V ⟶ Z, ∀ k, ι k ≫ h = f k := by
    intro Z f
    obtain ⟨θ, hθ⟩ := (algSpaceHom_coproduct_desc_general A).2
      (fun k => (e k).inv ≫ EtaleSiteHom.φ (f k).left)
    have hθcomp : ∀ k, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ θ =
        (e k).inv ≫ EtaleSiteHom.φ (f k).left := fun k => congrFun hθ k
    have hφcomp : ∀ k, EtaleSiteHom.φ (ι k).left ≫ (ψ.hom ≫ θ) =
        EtaleSiteHom.φ (f k).left := by
      intro k
      calc EtaleSiteHom.φ (ι k).left ≫ (ψ.hom ≫ θ)
          = (EtaleSiteHom.φ (ι k).left ≫ ψ.hom) ≫ θ := (Category.assoc _ _ _).symm
        _ = ((e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k)) ≫ θ := by rw [hcomp k]
        _ = (e k).hom ≫ (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ θ) :=
            Category.assoc _ _ _
        _ = (e k).hom ≫ ((e k).inv ≫ EtaleSiteHom.φ (f k).left) := by rw [hθcomp k]
        _ = ((e k).hom ≫ (e k).inv) ≫ EtaleSiteHom.φ (f k).left :=
            (Category.assoc _ _ _).symm
        _ = EtaleSiteHom.φ (f k).left := by rw [(e k).hom_inv_id, Category.id_comp]
    have hpre1 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ ψ.inv.hom =
        (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom := by
      intro k
      have h1 : (EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom =
          (e k).hom.hom ≫ yoneda.map (Limits.Sigma.ι A k) := by
        have h := congrArg
          (fun mm : (W' k).left.V ⟶ AlgSpace.ofScheme.obj (∐ A) => mm.hom) (hcomp k)
        have h' : (EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom =
            (e k).hom.hom ≫ (AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom := h
        rwa [AlgSpace.ofScheme_map_hom] at h'
      have he1 : (e k).inv.hom ≫ (e k).hom.hom = 𝟙 _ :=
        congrArg (fun mm : AlgSpace.ofScheme.obj (A k) ⟶ AlgSpace.ofScheme.obj (A k) => mm.hom)
          (e k).inv_hom_id
      have hψ1 : ψ.hom.hom ≫ ψ.inv.hom = 𝟙 _ :=
        congrArg (fun mm : V.left.V ⟶ V.left.V => mm.hom) ψ.hom_inv_id
      have step1 : yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom =
          (e k).inv.hom ≫ ((e k).hom.hom ≫ yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom) := by
        rw [← Category.assoc, he1, Category.id_comp]
        rfl
      have step2 : ((e k).inv.hom ≫ ((e k).hom.hom ≫ yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom) :
            yoneda.obj (A k) ⟶ V.left.V.obj) =
          ((e k).inv.hom ≫
            ((EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom ≫ ψ.inv.hom) :
            yoneda.obj (A k) ⟶ V.left.V.obj) :=
        congrArg (fun t => (e k).inv.hom ≫ t) (congrArg (fun t => t ≫ ψ.inv.hom) h1.symm)
      have step3 : ((e k).inv.hom ≫
            ((EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom ≫ ψ.inv.hom) :
            yoneda.obj (A k) ⟶ V.left.V.obj) =
          (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom := by
        simp only [Category.assoc, hψ1, Category.comp_id]
        rfl
      exact step1.trans (step2.trans step3)
    have hpre2 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ θ.hom =
        (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom := by
      intro k
      have h := congrArg (fun mm : AlgSpace.ofScheme.obj (A k) ⟶ Z.left.V => mm.hom) (hθcomp k)
      have h' : (AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom ≫ θ.hom =
          (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom := h
      rwa [AlgSpace.ofScheme_map_hom] at h'
    set ηV : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) V.left.v with hηV
    set ηZ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v with hηZ
    set hpresc : ∀ k, @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (A k)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        ((schemeStackMap (Limits.Sigma.ι A k) ≫ ηV) :
          (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        ((schemeStackMap (Limits.Sigma.ι A k) ≫ ηZ) :
          (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) := (by
      intro k
      -- restriction of `ηV` to `A k`, identified with the transport of `(W' k).left.v`
      set stepL1 : ((schemeStackMap (Limits.Sigma.ι A k) ≫ ηV) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          (((schemeStackMap (Limits.Sigma.ι A k) ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        (Bicategory.associator _ _ _).symm with hstepL1def
      set eL2 : ((schemeStackMap (Limits.Sigma.ι A k) ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) :
            (schemeStack (A k)).toSchPseudofunctor ⟶
              (ofAlgSpace V.left.V).toSchPseudofunctor) ≅
          (CategoryTheory.Pseudofunctor.ofPresheafMap
            (yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom) :
            (schemeStack (A k)).toSchPseudofunctor ⟶
              (ofAlgSpace V.left.V).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm with heL2def
      set stepL2 : (((schemeStackMap (Limits.Sigma.ι A k) ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap
              (yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso eL2 _ with hstepL2def
      set stepL3 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
              (yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap
              ((e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso
          (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre1 k))) _ with hstepL3def
      set stepL4 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
              ((e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          (((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (ι k).left).hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _) _ with hstepL4def
      set stepL5 : (((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (ι k).left).hom) ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            (CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (ι k).left).hom ≫
              (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor))) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.associator _ _ _ with hstepL5def
      set stepL6 : ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            (CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (ι k).left).hom ≫
              (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor))) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            ((W' k).left.v : (ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerLeftIso _
          (EtaleSiteHom.iso (ι k).left).symm with hstepL6def
      set isoL := stepL1 ≪≫ stepL2 ≪≫ stepL3 ≪≫ stepL4 ≪≫ stepL5 ≪≫ stepL6 with hisoLdef
      -- restriction of `ηZ` to `A k`, identified with the same transport
      set stepR1 : ((schemeStackMap (Limits.Sigma.ι A k) ≫ ηZ) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          (((schemeStackMap (Limits.Sigma.ι A k) ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        (Bicategory.associator _ _ _).symm with hstepR1def
      set eR2 : ((schemeStackMap (Limits.Sigma.ι A k) ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) :
            (schemeStack (A k)).toSchPseudofunctor ⟶
              (ofAlgSpace Z.left.V).toSchPseudofunctor) ≅
          (CategoryTheory.Pseudofunctor.ofPresheafMap
            (yoneda.map (Limits.Sigma.ι A k) ≫ θ.hom) :
            (schemeStack (A k)).toSchPseudofunctor ⟶
              (ofAlgSpace Z.left.V).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm with heR2def
      set stepR2 : (((schemeStackMap (Limits.Sigma.ι A k) ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap
              (yoneda.map (Limits.Sigma.ι A k) ≫ θ.hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso eR2 _ with hstepR2def
      set stepR3 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
              (yoneda.map (Limits.Sigma.ι A k) ≫ θ.hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap
              ((e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso
          (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) _ with hstepR3def
      set stepR4 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
              ((e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          (((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (f k).left).hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerRightIso
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _) _ with hstepR4def
      set stepR5 : (((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
              CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (f k).left).hom) ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            (CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (f k).left).hom ≫
              (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor))) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.associator _ _ _ with hstepR5def
      set stepR6 : ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            (CategoryTheory.Pseudofunctor.ofPresheafMap
                (EtaleSiteHom.φ (f k).left).hom ≫
              (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor))) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom ≫
            ((W' k).left.v : (ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor)) :
            (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
        Bicategory.whiskerLeftIso _
          (EtaleSiteHom.iso (f k).left).symm with hstepR6def
      set isoR := stepR1 ≪≫ stepR2 ≪≫ stepR3 ≪≫ stepR4 ≪≫ stepR5 ≪≫ stepR6 with hisoRdef
      exact isoL ≪≫ isoR.symm) with hhprescdef
    obtain ⟨m, hm⟩ := coproduct_strongTrans_iso_ofComponents_general A ηV ηZ hpresc
    have hψ1 : ψ.hom.hom ≫ ψ.inv.hom = 𝟙 V.left.V.obj :=
      congrArg (fun mm : V.left.V ⟶ V.left.V => mm.hom) ψ.hom_inv_id
    set stepT1 : @Iso ((ofAlgSpace V.left.V).toSchPseudofunctor ⟶
          X.toSchPseudofunctor) _
        V.left.v (𝟙 (ofAlgSpace V.left.V).toSchPseudofunctor ≫ V.left.v) :=
      (Pseudofunctor.StrongTrans.leftUnitor V.left.v).symm with hstepT1def
    set eId0 : @Iso ((ofAlgSpace V.left.V).toSchPseudofunctor ⟶
          (ofAlgSpace V.left.V).toSchPseudofunctor) _
        (𝟙 (ofAlgSpace V.left.V).toSchPseudofunctor)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 V.left.V.obj)) :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapId V.left.V.obj).symm with heId0def
    set eId : @Iso ((ofAlgSpace V.left.V).toSchPseudofunctor ⟶
          (ofAlgSpace V.left.V).toSchPseudofunctor) _
        (𝟙 (ofAlgSpace V.left.V).toSchPseudofunctor)
        (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
          CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) :=
      eId0 ≪≫
        (eqToIso (C := (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
          (ofAlgSpace V.left.V).toSchPseudofunctor)
          (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hψ1)).symm ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _) with heIddef
    set stepT2 : ((𝟙 (ofAlgSpace V.left.V).toSchPseudofunctor ≫
          (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        (((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) ≫
          (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
      Bicategory.whiskerRightIso eId _ with hstepT2def
    set stepT3 : (((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) ≫
          (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        ((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
          (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom ≫
            (V.left.v : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor))) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
      Bicategory.associator _ _ _ with hstepT3def
    set stepT4 : @Iso ((ofAlgSpace V.left.V).toSchPseudofunctor ⟶
          X.toSchPseudofunctor) _
        (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫ ηV)
        (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫ ηZ) :=
      @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
        (ofAlgSpace V.left.V).toSchPseudofunctor
        (schemeStack (∐ A)).toSchPseudofunctor X.toSchPseudofunctor
        ((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
            (schemeStack (∐ A)).toSchPseudofunctor) _ _ m with hstepT4def
    set stepT5 : ((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
          (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom ≫
            (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor))) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        (((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) ≫
          (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
      (Bicategory.associator _ _ _).symm with hstepT5def
    set stepT6 : (((CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom.hom ≫
            CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) ≫
          (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (ψ.hom.hom ≫ θ.hom) ≫
          (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶
            X.toSchPseudofunctor)) :
          (ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
      Bicategory.whiskerRightIso
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm _ with hstepT6def
    set iso_h : @Iso ((ofAlgSpace V.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
        V.left.v (CategoryTheory.Pseudofunctor.ofPresheafMap (ψ.hom ≫ θ).hom ≫
          (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)) :=
      stepT1 ≪≫ stepT2 ≪≫ stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6 with hiso_hdef
    set hchart : EtaleSiteHom V.left Z.left := ⟨ψ.hom ≫ θ, iso_h⟩ with hhchart
    have hlegeq : ∀ k, (ι k).left ≫ hchart = (f k).left := by
      have eqToIso_hom'1 : ∀ {C : Type (u + 2)} [Category.{u + 2, u + 2} C] {X Y : C}
          (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
      have eqToIso_hom'2 : ∀ {C : Type (u + 1)} [Category.{u + 1, u + 1} C] {X Y : C}
          (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
      have eqToIso_hom'3 : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C] {X Y : C}
          (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
      have hαall : ∀ T y, (hchart.α T y).hom =
          (𝟙 _) ≫ (V.left.v.app ⟨T⟩).toFunctor.map
              ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) ≫
            (𝟙 _) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) ≫
            (𝟙 _) ≫ (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm))) := by
        intro T y
        have h1 : (hchart.α T y).hom =
            (iso_h.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
          congrArg (fun mm => mm.toNatTrans.app (ULift.up (Discrete.mk y)))
            (Pseudofunctor.StrongTrans.isoApp_hom iso_h ⟨T⟩)
        have hvcomp : ∀ {η θ ι : (ofAlgSpace V.left.V).toSchPseudofunctor ⟶
              X.toSchPseudofunctor}
            (Γ : η ⟶ θ) (Δ : θ ⟶ ι)
            (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
            (pt : ((ofAlgSpace V.left.V).toSchPseudofunctor.obj a)),
            ((Γ ≫ Δ).as.app a).toNatTrans.app pt =
              (Γ.as.app a).toNatTrans.app pt ≫ (Δ.as.app a).toNatTrans.app pt :=
          fun Γ Δ a pt => congrArg (fun θ => θ.toNatTrans.app pt)
            (Pseudofunctor.StrongTrans.Modification.vcomp_app Γ.as Δ.as a)
        have hc1 : (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            𝟙 _ := by
          simp only [hstepT1def, Iso.symm_hom, Pseudofunctor.StrongTrans.leftUnitor,
            Pseudofunctor.StrongTrans.isoMk_inv_as_app, Cat.leftUnitor_inv_app, eqToHom_refl]
          try rfl
        have hc2 : (stepT2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            (V.left.v.app ⟨T⟩).toFunctor.map
              ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) := by
          simp only [hstepT2def, heIddef, heId0def, eqToIso_hom'1, eqToIso_hom'2, eqToIso_hom'3,
            CategoryTheory.Pseudofunctor.ofPresheafMapComp,
            CategoryTheory.Pseudofunctor.ofPresheafMapId,
            CategoryTheory.Pseudofunctor.ofPresheaf.isoMk, Iso.trans_hom, Iso.symm_hom,
            Iso.symm_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
            Pseudofunctor.StrongTrans.whiskerRight_as_app,
            Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerRight_app,
            Cat.whiskerLeft_app, Functor.whiskerRight_app,
            Pseudofunctor.StrongTrans.isoMk_hom_as_app,
            Pseudofunctor.StrongTrans.isoMk_inv_as_app, NatIso.ofComponents_hom_app,
            Pseudofunctor.StrongTrans.eqToHom_as_app, eqToHom_refl, Category.id_comp,
            Category.comp_id, Functor.map_id]
          try rfl
        have hc3 : (stepT3.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            𝟙 _ := by
          simp only [hstepT3def, Pseudofunctor.StrongTrans.associator_hom_as_app,
            Cat.associator_hom_app, eqToHom_refl]
          try rfl
        have hc4 : (stepT4.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) := by
          simp only [hstepT4def, Bicategory.whiskerLeftIso_hom,
            Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
            CategoryTheory.Pseudofunctor.ofPresheafMap]
          try rfl
        have hc5 : (stepT5.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            𝟙 _ := by
          simp only [hstepT5def, Iso.symm_hom, Pseudofunctor.StrongTrans.associator_inv_as_app,
            Cat.associator_inv_app, eqToHom_refl]
          try rfl
        have hc6 : (stepT6.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            (Z.left.v.app ⟨T⟩).toFunctor.map
              (𝟙 (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y))))) := by
          simp only [hstepT6def, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
            Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
            Pseudofunctor.StrongTrans.isoMk_inv_as_app, NatIso.ofComponents_hom_app,
            CategoryTheory.Pseudofunctor.ofPresheafMapComp,
            CategoryTheory.Pseudofunctor.ofPresheaf.isoMk, eqToHom_refl, Functor.map_id]
          try rfl
        rw [h1, hiso_hdef,
          show ((stepT1 ≪≫ stepT2 ≪≫ stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6).hom) =
            stepT1.hom ≫ (stepT2 ≪≫ stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6).hom from
            Iso.trans_hom _ _,
          show ((stepT2 ≪≫ stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6).hom) =
            stepT2.hom ≫ (stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6).hom from
            Iso.trans_hom _ _,
          show ((stepT3 ≪≫ stepT4 ≪≫ stepT5 ≪≫ stepT6).hom) =
            stepT3.hom ≫ (stepT4 ≪≫ stepT5 ≪≫ stepT6).hom from
            Iso.trans_hom _ _,
          show ((stepT4 ≪≫ stepT5 ≪≫ stepT6).hom) =
            stepT4.hom ≫ (stepT5 ≪≫ stepT6).hom from
            Iso.trans_hom _ _,
          show ((stepT5 ≪≫ stepT6).hom) = stepT5.hom ≫ stepT6.hom from
            Iso.trans_hom _ _]
        apply Eq.trans
        · calc ((stepT1.hom ≫ stepT2.hom ≫ stepT3.hom ≫ stepT4.hom ≫ stepT5.hom ≫
                stepT6.hom).as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))
            = (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                ((stepT2.hom ≫ stepT3.hom ≫ stepT4.hom ≫ stepT5.hom ≫
                  stepT6.hom).as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
              hvcomp _ _ _ _
          _ = (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                ((stepT2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                  ((stepT3.hom ≫ stepT4.hom ≫ stepT5.hom ≫
                    stepT6.hom).as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) :=
              congrArg _ (hvcomp _ _ _ _)
          _ = (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                ((stepT2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                  ((stepT3.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                    ((stepT4.hom ≫ stepT5.hom ≫
                      stepT6.hom).as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)))) :=
              congrArg _ (congrArg _ (hvcomp _ _ _ _))
          _ = (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                ((stepT2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                  ((stepT3.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                    ((stepT4.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                      ((stepT5.hom ≫ stepT6.hom).as.app ⟨T⟩).toNatTrans.app
                        (ULift.up (Discrete.mk y))))) :=
              congrArg _ (congrArg _ (congrArg _ (hvcomp _ _ _ _)))
          _ = (stepT1.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                ((stepT2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                  ((stepT3.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                    ((stepT4.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                      ((stepT5.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                        (stepT6.hom.as.app ⟨T⟩).toNatTrans.app
                          (ULift.up (Discrete.mk y)))))) :=
              congrArg _ (congrArg _ (congrArg _ (congrArg _ (hvcomp _ _ _ _))))
        · rw [hc1, hc2, hc3, hc4, hc5, hc6]
          change (𝟙 _) ≫ (V.left.v.app ⟨T⟩).toFunctor.map
                ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                    ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                      mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) ≫
              (𝟙 _) ≫
              (m.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) ≫
              (𝟙 _) ≫ (Z.left.v.app ⟨T⟩).toFunctor.map
                (𝟙 (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y))))) =
            (𝟙 _) ≫ (V.left.v.app ⟨T⟩).toFunctor.map
              ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) ≫
            (𝟙 _) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) ≫
            (𝟙 _) ≫ (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm)))
          simp only [Category.assoc, ← Functor.map_comp,
            show (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm)) :
              (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y)))) ⟶
                ULift.up (Discrete.mk (hchart.φ.hom.app T y))) = 𝟙 _ from Discrete.hom_eq,
            Functor.map_id, Category.comp_id, Category.id_comp]
          have step1 : (𝟙 ((ηZ.app ⟨T⟩).toFunctor.obj
                (ULift.up (Discrete.mk (ψ.hom.hom.app T y))))) ≫
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (𝟙 (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y))))) =
            (Z.left.v.app ⟨T⟩).toFunctor.map
              (𝟙 (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y))))) :=
            Category.id_comp _
          have step2 : (Z.left.v.app ⟨T⟩).toFunctor.map
                (𝟙 (ULift.up (Discrete.mk (θ.hom.app T (ψ.hom.hom.app T y))))) =
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm))) :=
            congrArg _ Discrete.hom_eq
          have step3 : (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm))) =
              (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
                (Z.left.v.app ⟨T⟩).toFunctor.map
                  (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                    (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                      mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm))) :=
            (congrArg (Z.left.v.app ⟨T⟩).toFunctor.map
              (Category.id_comp (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T y) (rfl : hchart.φ = ψ.hom ≫ θ).symm)))).symm).trans
              (Functor.map_comp _ _ _)
          exact congrArg (fun f => (V.left.v.app ⟨T⟩).toFunctor.map
              ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) ≫
                (m.hom.as.app ⟨T⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) ≫ f)
            (step1.trans (step2.trans step3))
      have hm' : ∀ k, Pseudofunctor.StrongTrans.whiskerLeft
        (schemeStackMap (Limits.Sigma.ι A k)) m.hom =
      (((@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor (schemeStackMap (Limits.Sigma.ι A k)) (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) V.left.v).symm ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k)) ψ.inv.hom).symm V.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre1 k))) V.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom (EtaleSiteHom.φ (ι k).left).hom) V.left.v ≪≫ @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (ι k).left).hom) V.left.v ≪≫ @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _ (EtaleSiteHom.iso (ι k).left).symm) ≪≫ (((@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor (schemeStackMap (Limits.Sigma.ι A k)) (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v).symm ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k)) θ.hom).symm Z.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫ @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫ @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _ (EtaleSiteHom.iso (f k).left).symm).symm)).hom := hm
      exact fun k => affineSlice_chartCoproduct_leg X U K W' A e V ι ψ hcomp Z f θ
        hθcomp hpre1 hpre2 m hm' hchart rfl hαall k
    have hslice : hchart ≫ Z.hom = V.hom := by
      apply chart_unique U _ V.hom (fun k => (W' k).hom)
      · intro k
        calc (ι k).left ≫ (hchart ≫ Z.hom) = ((ι k).left ≫ hchart) ≫ Z.hom :=
              (Category.assoc _ _ _).symm
          _ = (f k).left ≫ Z.hom := by rw [hlegeq k]
          _ = (W' k).hom := (f k).w
      · intro k
        exact (ι k).w
    exact ⟨Over.homMk hchart hslice, fun k => Over.OverMorphism.ext (hlegeq k)⟩
  have huniq : ∀ (Z : Over U) (f : ∀ k, W' k ⟶ Z) (a b : V ⟶ Z),
      (∀ k, ι k ≫ a = f k) → (∀ k, ι k ≫ b = f k) → a = b := by
    intro Z f a b ha hb
    apply Over.OverMorphism.ext
    apply chart_unique Z.left a.left b.left (fun k => (f k).left)
    · intro k
      exact congrArg (fun mm : W' k ⟶ Z => mm.left) (ha k)
    · intro k
      exact congrArg (fun mm : W' k ⟶ Z => mm.left) (hb k)
  refine ⟨Cofan.IsColimit.mk (Cofan.mk V ι) (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩
  · -- the lift for an arbitrary cocone `s`
    exact (hstep s.pt (fun k => s.ι.app ⟨k⟩)).choose
  · -- the legs commute with the lift
    exact fun k => (hstep s.pt (fun k => s.ι.app ⟨k⟩)).choose_spec k
  · -- uniqueness of the lift
    exact huniq s.pt (fun k => s.ι.app ⟨k⟩) m (hstep s.pt (fun k => s.ι.app ⟨k⟩)).choose
      (fun k => hm k)
      (fun k => (hstep s.pt (fun k => s.ι.app ⟨k⟩)).choose_spec k)

end HodgeAtoms.Stack
