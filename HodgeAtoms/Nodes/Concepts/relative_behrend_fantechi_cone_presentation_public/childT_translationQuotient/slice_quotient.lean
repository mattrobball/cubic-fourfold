module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.section_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.torsor_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.quotient_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor

/-!
# The quotient of two modules on a stack, on the slice over a point

On the slice of the total category of a stack over a point `x`, the quotient of a finite locally
free module by another one is the quotient of the total spaces of their pullbacks to the base of
`x`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- On a site equivalent to schemes over `S`, let `A` and `B` be the sheaves of sections of vector
bundles `F₀` and `F₁` and `d` the map given by `δ : F₀ ⟶ F₁`. Then the total category of the
quotient `[B/A]` is equivalent, over schemes over `S`, to that of the quotient of the total space of
`F₁` by the total space of `F₀`. -/
theorem exists_abelianQuotient_total_equivalence {S : Scheme.{0}} {Y : Type 1} [Category.{0} Y]
    {J : GrothendieckTopology Y} {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    {F₀ F₁ : FiniteLocallyFreeSheaf S} (δ : F₀ ⟶ F₁) (H : Y ⥤ Over S) [H.IsEquivalence]
    (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J)
    (e₀ : A.obj ⋙ CategoryTheory.forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₀)
    (e₁ : B.obj ⋙ CategoryTheory.forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₁)
    (hd : Functor.whiskerRight d.hom (CategoryTheory.forget AddCommGrpCat) ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft H.op ((pullbackSectionsPresheaf S).map δ))
    (h₀ : ∀ (U : Y) (a b : A.obj.obj (op U)),
      let s (a : A.obj.obj (op U)) : MonoidalCategoryStruct.tensorUnit (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₀.obj := e₀.hom.app (op U) a
      s (a + b) = s a + s b)
    (h₁ : ∀ (U : Y) (a b : B.obj.obj (op U)),
      let s (a : B.obj.obj (op U)) : MonoidalCategoryStruct.tensorUnit (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₁.obj := e₁.hom.app (op U) a
      s (a + b) = s a + s b) :
    ∃ G : (abelianQuotientStack J A B d).CoGrothendieck ⥤
        (quotientSlice (vectorBundleTranslationAction δ).1.X
          (vectorBundleTranslationAction δ).2.X).CoGrothendieck,
      G.IsEquivalence ∧ Nonempty (G ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
        Pseudofunctor.CoGrothendieck.forget _ ⋙ H) := by
  have hcov : J.HasCofinalSmallCovers.{0} :=
    hJ ▸ hasCofinalSmallCovers_inducedTopology_of_equivalence H _
  have hsmall : ∀ U, LocallySmall.{0} ((abelianQuotientStack J A B d).obj U) :=
    fun U => abelianQuotientStack_locallySmall J A B d U.as
  obtain ⟨β, hβ, -⟩ := exists_vectorQuotient_torsorPackage d δ H hJ e₀ e₁ hd h₀ h₁
    (abelianQuotientStack_shrinkHoms_isStack d).toIsPrestack
  let c : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B d)).CoGrothendieck ⥤
      (abelianQuotientStack J A B d).CoGrothendieck :=
    shrinkHomsTotalComparison (abelianQuotientStack J A B d)
  have hc : c.IsEquivalence := inferInstance
  have hβ' := coGrothendieckMap_isEquivalence β (fun U => hβ U.as.unop)
  have hK := coGrothendieckPrecomp_isEquivalence H
    (quotientSlice (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X)
  let g := Pseudofunctor.CoGrothendieck.map β ⋙ coGrothendieckPrecomp H
    (quotientSlice (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X)
  have hg : g.IsEquivalence := Functor.isEquivalence_trans _ _
  refine ⟨c.inv ⋙ g, Functor.isEquivalence_trans _ _, ⟨?_⟩⟩
  exact Functor.isoWhiskerRight c.asEquivalence.counitIso
    (Pseudofunctor.CoGrothendieck.forget (abelianQuotientStack J A B d) ⋙ H)

variable {X : StackInGroupoids.{0}}

/-- Let `φ : M₀ ⟶ M₁` be a map of finite locally free modules on a stack `X` and `x` a point of `X`.
The total category of the quotient of the total spaces of `M₁.pullback x` and `M₀.pullback x` is
equivalent, over schemes over the base of `x`, to that of the restriction of the quotient `[M₁/M₀]`
to the slice over `x`. -/
theorem exists_moduleQuotient_slice_equivalence {M₀ M₁ : StackFiniteLocallyFreeModule X}
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    let forgetMod := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
    let Q := abelianQuotientStack
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) (forgetMod.obj M₀.carrier) (forgetMod.obj M₁.carrier) (forgetMod.map φ)
    let δ := stackFiniteLocallyFree_pullbackHom φ x
    ∃ c : (quotientSlice (vectorBundleTranslationAction δ).1.X
          (vectorBundleTranslationAction δ).2.X).CoGrothendieck ⥤
        ((Over.forget x).op.toPseudofunctor.comp Q).CoGrothendieck,
      c.IsEquivalence ∧ Nonempty (c ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙
        Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) ≅
          Pseudofunctor.CoGrothendieck.forget _) := by
  intro forgetMod Q δ
  let J := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let H := Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  have hH : H.IsEquivalence := totalCategory_overPost_isEquivalence X x
  have hJ : H.inducedTopology (Scheme.fppfTopology.over x.base) = J.over x := by
    ext W R
    exact (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).trans
      (totalCategory_over_mem_iff X x W R).symm
  obtain ⟨e₀, he₀⟩ := exists_stackModule_sections_iso M₀ x
  obtain ⟨e₁, he₁⟩ := exists_stackModule_sections_iso M₁ x
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_abelianQuotient_total_equivalence
    ((J.overPullback AddCommGrpCat x).map (forgetMod.map φ)) δ H hJ e₀ e₁
    (NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun a =>
      (he₁ W _).trans ((stackModule_sections_iso_naturality φ x W a).trans
        (congrArg (· ≫ _) (he₀ W a).symm))))
    (fun U a b => (he₀ (op U) (a + b)).trans
      ((congrArg _ (((M₀.pullbackIso x).hom.app (op U)).hom.map_add a b)).trans
        ((unitHomEquivTop_symm_add _ _ _).trans
          (congrArg₂ (· + ·) (he₀ (op U) a).symm (he₀ (op U) b).symm))))
    (fun U a b => (he₁ (op U) (a + b)).trans
      ((congrArg _ (((M₁.pullbackIso x).hom.app (op U)).hom.map_add a b)).trans
        ((unitHomEquivTop_symm_add _ _ _).trans
          (congrArg₂ (· + ·) (he₁ (op U) a).symm (he₁ (op U) b).symm))))
  obtain ⟨η, hη⟩ := abelianQuotientStack_sliceRestriction J (forgetMod.obj M₀.carrier)
    (forgetMod.obj M₁.carrier) (forgetMod.map φ) x
  have hη' := coGrothendieckMap_isEquivalence η hη
  let g := Pseudofunctor.CoGrothendieck.map η ⋙ G
  have hg : g.IsEquivalence := Functor.isEquivalence_trans _ _
  let j : g ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      Pseudofunctor.CoGrothendieck.forget ((Over.forget x).op.toPseudofunctor.comp Q) ⋙ H :=
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map η) i
  exact ⟨g.inv, inferInstance, ⟨Functor.isoWhiskerLeft g.inv j.symm ≪≫
    Functor.isoWhiskerRight g.asEquivalence.counitIso (Pseudofunctor.CoGrothendieck.forget _)⟩⟩

end HodgeAtoms.Stack
