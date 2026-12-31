module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.pullback_section
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- The zero section of the second factor gives a map from the total space of the first factor to
the total space of the sum: its two components are the identity and zero, and it is a proper base
change of the zero section. -/
theorem exists_sectionProductZero
    {k : Type u} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
    (hM : IsSeparatedDMFiniteType M) {r s : ℕ}
    {E₁ E₂ : StackFiniteLocallyFreeModule M.X}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁)
    (V₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂)
    (V₁₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s)
      (stackFiniteLocallyFree_biprod E₁ E₂)) :
    let V := bundleTotalSpace hM.1 V₁
    let U := bundleTotalSpace hM.1 V₂
    let W := bundleTotalSpace hM.1 V₁₂
    let π := bundleProj hM.1 V₁
    let f : StackOver.Hom W V := sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM
    let g : StackOver.Hom W U := sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM
    ∀ (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
      (hU : IsSeparatedDMFiniteType U),
    ∃ (z : StackOver.Hom V W) (a : StackOver.Hom M U),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := V.X.toSchPseudofunctor) (G := V.X.toSchPseudofunctor))
        (z.left.vcomp f.left) (𝟙 V.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := V.X.toSchPseudofunctor) (G := U.X.toSchPseudofunctor))
        (z.left.vcomp g.left) (π.left.vcomp V₂.zero)) ∧
      a.left = V₂.zero ∧ IsTwoCartesian π.left z.left a.left g.left ∧
      IsProperMorphismDMStacks hM hU a ∧ IsProperMorphismDMStacks hV hW z := by
  intro V U W π f g hV hW hU
  have sq : IsTwoCartesian f.left g.left π.left (bundleProj hM.1 V₂).left :=
    sectionProductFirstSquare (V₁ := V₁) (V₂ := V₂) (V₁₂ := V₁₂) hM
  let a : StackOver.Hom M U := vectorBundleZeroSectionOver M hM.1 E₂ V₂
  have ea : a.left = V₂.zero := vectorBundleZeroSectionOver_left M hM.1 E₂ V₂
  obtain ⟨j, ⟨e⟩, d, hj⟩ := exists_section_of_twoCartesian sq V₂.zero (eqToIso V₂.proj_zero)
  let z : StackOver.Hom V W := Over.homMk j (by
    change j.vcomp W.toBase = V.toBase
    have hf : f.left.vcomp V.toBase = W.toBase := Over.w f
    exact hom_schemeStack_eq_of_iso (X := V.X) (S := Spec (CommRingCat.of k))
      (Bicategory.whiskerLeftIso j (eqToIso hf.symm) ≪≫ (α_ j f.left V.toBase).symm ≪≫
        Bicategory.whiskerRightIso e V.toBase ≪≫ Pseudofunctor.StrongTrans.leftUnitor V.toBase))
  have hclosed : Stack.IsClosedImmersion V₂.zero := by
    refine ⟨M.X.isGroupoid, V₂.total.isGroupoid, fun T t => ?_⟩
    obtain ⟨Z, i, hi, R, e, he⟩ := bundle_zero_spaceRep V₂.toBundleTotalGeography T t
    refine ⟨R, ?_⟩
    have h : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map i) :=
      MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hi
    have hbase : R.toBase = eqToHom e ≫ yoneda.map i := by
      erw [← he, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hbase]
    have transport : ∀ {F G : Scheme.{u}ᵒᵖ ⥤ Type u} (w : F = G) (l : G ⟶ yoneda.obj T),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion l →
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom w ≫ l) := by
      rintro F _ rfl l hl
      simpa using hl
    exact transport e _ h
  have ha : IsProperMorphismDMStacks hM hU a :=
    isProperMorphismDMStacks_of_isClosedImmersion hM hU a (ea.symm ▸ hclosed)
  have hz : IsTwoCartesian π.left z.left a.left g.left := by
    rw [ea]
    exact hj
  exact ⟨z, a, ⟨e⟩, d, ea, hz, ha, isProperMorphismDMStacks_of_isTwoCartesian hM hU hV hW
    (p := a) ha (g := g) (g' := π) (p' := z) hz⟩

end HodgeAtoms.Stack
