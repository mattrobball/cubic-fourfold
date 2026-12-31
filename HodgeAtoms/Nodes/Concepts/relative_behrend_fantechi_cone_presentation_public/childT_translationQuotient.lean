module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.api
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_bundleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_quotient
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The ambient quotient stack of a quotient part, over its base stack via
the ambient projection, and its bundle satisfy the chartwise translation
quotient condition. -/
@[blueprint "bf_chartwise_translation_quotient"]
theorem translationQuotient_of_quotientPart {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) {r₁ : ℕ}
    (M₀ M₁ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase) :
    ∃ toX : StackOver.Hom Q.ambient X,
      toX.left = Q.ambientProj ∧
        ChartwiseTranslationQuotient X Q.ambient Q.bundle toX Q.projection := by
  classical
  obtain ⟨U, t, htEtale, htSurj⟩ := hX.exists_etale_atlas
  let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
  let F₀ : FiniteLocallyFreeSheaf U := M₀.pullback x
  let F₁ : FiniteLocallyFreeSheaf U := M₁.pullback x
  let δ' : F₀ ⟶ F₁ := HodgeAtoms.Stack.stackFiniteLocallyFree_pullbackHom δ x
  let toX : StackOver.Hom Q.ambient X := Over.homMk Q.ambientProj hQeq.symm
  have hAmb : ∃ e : StackOver.Hom (vectorBundleTranslationQuotient δ')
        ⟨twoFibreProductStack toX.left t,
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} toX.left t⟩,
      e.left.IsFiberwiseEquiv := by
    obtain ⟨c, hc, ⟨i⟩⟩ := exists_moduleQuotient_slice_equivalence δ x
    have : IsAffineHom (vectorBundleTranslationAction δ').1.X.hom :=
      ((totalSpaceScheme U).obj F₀).prop
    exact exists_fiberwiseEquiv_twoFibreProduct_of_slice t Q.ambientProj _
      Q.quotientChartEquiv.functor Q.quotientHeQ _
      (fun V => inferInstanceAs (IsGroupoid (QuotientStackObj (vectorBundleTranslationAction δ').1.X
        (vectorBundleTranslationAction δ').2.X V.unop)))
      (quotientSlice_isStack _ _) c i
  have hBun : ∃ e : StackOver.Hom
        ⟨_, HodgeAtoms.schemeStackMap
          ((vectorBundleTranslationAction δ').2.X).hom⟩
        ⟨twoFibreProductStack Q.projection.left t,
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} Q.projection.left t⟩,
      e.left.IsFiberwiseEquiv := by
    have hBunV : ∃ e : StackOver.Hom
          ⟨_, HodgeAtoms.schemeStackMap
            ((vectorBundleTranslationAction δ').2.X).hom⟩
          ⟨twoFibreProductStack V₁.proj t,
            TauCeti.Stack.twoFiberProduct.snd.{1, 0} V₁.proj t⟩,
        e.left.IsFiberwiseEquiv := by
      have hVT : (vectorBundleTranslationAction δ').2.X =
          (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁) :=
        totalSpaceAddGrp_obj_X F₁
      have hcomp := bundleComparison_chartwise hX M₁ V₁ U t
      have hsrc : (⟨schemeStack ((vectorBundleTranslationAction δ').2.X).left,
          HodgeAtoms.schemeStackMap ((vectorBundleTranslationAction δ').2.X).hom⟩ : StackOver U) =
          ⟨schemeStack ((MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁)).left,
            HodgeAtoms.schemeStackMap ((MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁)).hom⟩ :=
        congrArg (fun o : Over U =>
          (⟨schemeStack o.left, HodgeAtoms.schemeStackMap o.hom⟩ : StackOver U)) hVT
      exact hsrc ▸ hcomp
    have htrans : ∀ {bundle : StackOver S}
        (h : bundle = ⟨V₁.total, V₁.proj.vcomp X.toBase⟩) (π : StackOver.Hom bundle X)
        (hπ : h ▸ π = Over.homMk V₁.proj rfl),
        ∃ e : StackOver.Hom ⟨_, HodgeAtoms.schemeStackMap
            ((vectorBundleTranslationAction δ').2.X).hom⟩
          ⟨twoFibreProductStack π.left t,
            TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left t⟩,
          e.left.IsFiberwiseEquiv := by
      intro bundle h π hπ
      subst h
      subst hπ
      exact hBunV
    exact htrans Q.bundleEq Q.projection Q.projectionEq
  exact ⟨toX, rfl,
    chartwiseTranslationQuotient_of_exists U t htEtale htSurj F₀ F₁ δ' hAmb hBun⟩

end HodgeAtoms.Stack
