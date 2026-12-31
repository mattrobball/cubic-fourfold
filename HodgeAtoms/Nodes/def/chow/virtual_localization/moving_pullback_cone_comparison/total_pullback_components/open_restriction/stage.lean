module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_embed_iso
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.separating
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.embedding_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

universe u

set_option backward.isDefEq.respectTransparency false

/-- **Restriction of an induced normal cone embedding to an open substack.** Let `G` be a normal cone
embedding of `w : W ⟶ Z` induced by `q₀`, let `p : Z' ⟶ Z` be an open substack and `w' : W' ⟶ Z'` the
base change of `w`. Then `w'` has a normal cone embedding `G'` induced by `q₀`, and the pullback given
by `G`, restricted to `W'`, is the pullback given by `G'` of the restriction to `Z'`. -/
theorem exists_induced_openRestriction
    {K : Type u} [Field K]
    {W Z W' Z' : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w' : StackOver.Hom W' Z'}
    {hW : IsSeparatedDMFiniteType W} (hW' : IsSeparatedDMFiniteType W')
    (hZ : IsSeparatedDMFiniteType Z) (hZ' : IsSeparatedDMFiniteType Z')
    (hw' : IsClosedImmersion w'.left)
    {s : ℕ} {F₀ X₀ : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    (hN : ∀ (x : F₀.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = s)
    {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)}
    (hbase : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f pZ pW w.left cell).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hf : IsClosedImmersion f)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    {q₀ : StackConormalSurjection f N}
    (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pZ cell q₀)
    (p : StackOver.Hom Z' Z) (q : StackOver.Hom W' W)
    (hp : representableOpenImmersion Z.X.toSchPseudofunctor Z'.X.toSchPseudofunctor p.left)
    (hq : IsFlatMorphismDMStacks q.left) (hqn : IsPureRelativeDimensionDMStacks q.left 0)
    (sq : (show W'.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ≫
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
      (show W'.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w'.left) ≫
        (show Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left))
    (hsq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w.left p.left q.left w'.left sq).app
        ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (cell' : (show W'.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from q.left.vcomp pW) ≫
          (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
        (show W'.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w'.left) ≫
          (show Z'.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from p.left.vcomp pZ))
      (G' : NormalConeEmbeddingInBundle w' hW' s
        (stackFiniteLocallyFree_pullback (q.left.vcomp pW) N)),
      IsTwoCartesian (q.left.vcomp pW) w'.left f (p.left.vcomp pZ) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) (p.left.vcomp pZ) ∧
      G'.IsInducedBy (p.left.vcomp pZ) cell' q₀ ∧
      ∀ (d : ℤ) (z : rationalChowGroup Z.X d),
        rationalChowReindex (show d - (s : ℤ) + ((0 : ℕ) : ℤ) = d + ((0 : ℕ) : ℤ) - (s : ℤ) by ring)
            (rationalChowFlatPullback hW' hW q hq 0 hqn (d - (s : ℤ))
              (normalConeBundleVirtualPullback G hZ d z)) =
          normalConeBundleVirtualPullback G' hZ' (d + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback hZ' hZ p (representableOpenImmersion_flat_pure_zero _ hp).1 0
              (representableOpenImmersion_flat_pure_zero _ hp).2 d z) := by
  have het := isRepresentableWith_etale_of_representableOpenImmersion hp
  have hps : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨het.1, het.2.1, fun S a => ?_⟩
    obtain ⟨R, π, hπ⟩ := het.2.2 S a
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hsm := compositionRepresentableEtaleSmooth p.left pZ het hpZ
  let qL : W'.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor := q.left
  let pWL : W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor := pW
  let fL : F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := f
  let wL : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := w.left
  let wL' : W'.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor := w'.left
  let pL : Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := p.left
  let pZL : Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := pZ
  let cell' : (qL ≫ pWL) ≫ fL ≅ wL' ≫ (pL ≫ pZL) :=
    α_ qL pWL fL ≪≫ Bicategory.whiskerLeftIso qL cell ≪≫ (α_ qL wL pZL).symm ≪≫
      Bicategory.whiskerRightIso sq pZL ≪≫ α_ wL' pL pZL
  have hcart : IsTwoCartesian (q.left.vcomp pW) w'.left f (p.left.vcomp pZ) :=
    isTwoCartesian_paste_left (isTwoCartesian_of_lift_isEquivalence _ _ _ _ cell hbase)
      (isTwoCartesian_of_lift_isEquivalence _ _ _ _ sq hsq) rfl rfl
  obtain ⟨D⟩ := stackDeformationSpace_nonempty w' hw' hZ'.1
  have hD : IsSeparatedDMFiniteType D.total := isSeparatedDMFiniteType_deformationTotal w' hZ' D
  have hprod := exists_isTwoCartesian_openPart w' hZ' D
  obtain ⟨b, -, hb⟩ := id hprod
  have hflat := openProjection_flat_pureRelativeDimension D b hb
  obtain ⟨G', hG'⟩ := exists_normalConeEmbedding_isInducedBy hW' hZ'.1 cell' hcart hw' hsm s N hN q₀ D
    hD (isFlatMorphismDMStacks_deformationParameter w' hZ' D) hprod hflat.1 hflat.2
    (isSeparatedDMFiniteType_closedSubstack D.total hD D.zero)
  have hcell : cell'.hom = ((Iso.refl (qL ≫ pWL)).inv ▷ fL) ≫ (α_ qL pWL fL).hom ≫
      (qL ◁ cell.hom) ≫ (α_ qL wL pZL).inv ≫ (sq.hom ▷ pZL) ≫ (α_ wL' pL pZL).hom ≫ (wL' ◁ (Iso.refl (pL ≫ pZL)).hom) := by
    simp only [cell', Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Iso.refl_inv, Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact ⟨cell', G', hcart, hsm, hG', fun d z =>
    normalConeBundleVirtualPullback_flatPullback_of_isInducedBy hbase hf hpZ G hG p q sq hsq hps hZ'
      (Iso.refl (qL ≫ pWL)) (Iso.refl (pL ≫ pZL)) hcell G' hG' hZ 0 _ _ hq hqn d z⟩

/-- **Restriction to an open piece of the source.** Let `j : W₀ ⟶ W₁` be an open immersion over `Z`
of the sources of two closed immersions with normal cone embeddings induced by `q₁` and `q₀`, where
both conormal surjections restrict one conormal surjection `q`. Then the pullback given by `q₁`,
restricted to `W₀`, is the pullback given by `q₀`. -/
theorem openChowRestriction_normalConeBundleVirtualPullback
    {K : Type u} [Field K]
    {W₀ W₁ Z : StackOver (Spec (CommRingCat.of K))}
    {w₀ : StackOver.Hom W₀ Z} {w₁ : StackOver.Hom W₁ Z} {j : StackOver.Hom W₀ W₁}
    {hW₀ : IsSeparatedDMFiniteType W₀} {hW₁ : IsSeparatedDMFiniteType W₁}
    (hZ : IsSeparatedDMFiniteType Z)
    (hw₁ : IsClosedImmersion w₁.left)
    (hj : representableOpenImmersion W₁.X.toSchPseudofunctor W₀.X.toSchPseudofunctor j.left)
    (c : (show W₀.X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor from j.left) ≫
        (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left))
    {s : ℕ} {L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    {p₁ : StackInGroupoids.Hom W₁.X L₁} {p₀ : StackInGroupoids.Hom W₀.X L₀}
    {j₁ : StackInGroupoids.Hom L₁ F₀} {j₀ : StackInGroupoids.Hom L₀ F₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀} {f₀ : StackInGroupoids.Hom L₀ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    (hf₁ : IsClosedImmersion f₁) (hf₀ : IsClosedImmersion f₀)
    (hN₁ : ∀ (x : L₁.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j₁ N).pullback x).rank t = s)
    (hN₀ : ∀ (x : L₀.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j₀ N).pullback x).rank t = s)
    (q : StackConormalSurjection fF N)
    (q₁ : StackConormalSurjection f₁ (stackFiniteLocallyFree_pullback j₁ N))
    (q₀ : StackConormalSurjection f₀ (stackFiniteLocallyFree_pullback j₀ N))
    (hq₁ : q₁.IsRestriction j₁ q) (hq₀ : q₀.IsRestriction j₀ q)
    (cell₁ : (show W₁.X.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor from p₁) ≫
        (show L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₁) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₁ : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f₁ pZ p₁ w₁.left cell₁).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (cell₀ : (show W₀.X.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor from p₀) ≫
        (show L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₀ : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f₀ pZ p₀ w₀.left cell₀).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)))
    (hG₁ : G₁.IsInducedBy pZ cell₁ q₁)
    (G₀ : NormalConeEmbeddingInBundle w₀ hW₀ s
      (stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)))
    (hG₀ : G₀.IsInducedBy pZ cell₀ q₀)
    (d : ℤ) (z : rationalChowGroup Z.X d) :
    openChowRestriction hW₀ hW₁ j hj (d - (s : ℤ)) (normalConeBundleVirtualPullback G₁ hZ d z) =
      normalConeBundleVirtualPullback G₀ hZ d z := by
  obtain ⟨Z', hZ', p, w', hp, hw', e, h1, h2⟩ := exists_open_separating hW₁ hZ hw₁ hj c
  let i : StackOver.Hom W₀ W₀ := 𝟙 (StackOver.toOver W₀)
  obtain ⟨-, hiflat, hidim⟩ := equiv_isProper_flat_pureDimensionZero hW₀ hW₀ i
    (StackInGroupoids.Hom.isFiberwiseEquiv_id W₀.X)
  obtain ⟨hjflat, hjdim⟩ := representableOpenImmersion_flat_pure_zero _ hj
  obtain ⟨c₁, H₁, hc₁, hsm, hH₁, e₁⟩ := exists_induced_openRestriction hW₀ hZ hZ' hw' hN₁ hsq₁ hf₁ hpZ
    G₁ hG₁ p j hp hjflat hjdim _ h1
  obtain ⟨c₀, H₀, hc₀, -, hH₀, e₀⟩ := exists_induced_openRestriction hW₀ hZ hZ' hw' hN₀ hsq₀ hf₀ hpZ
    G₀ hG₀ p i hp hiflat hidim _ h2
  have hcmp := rankLocus_virtualPullback_eq_of_isInducedBy hZ' q q₁ q₀ hq₁ hq₀ c₁ hc₁ c₀ hc₀ hsm
    H₁ hH₁ H₀ hH₀ i (StackInGroupoids.Hom.isFiberwiseEquiv_id W₀.X) (dmStackProperIdentity W₀ hW₀)
    (λ_ (show W₀.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w'.left))
    (d + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback hZ' hZ p
      (representableOpenImmersion_flat_pure_zero _ hp).1 0
      (representableOpenImmersion_flat_pure_zero _ hp).2 d z)
  rw [LinearMap.congr_fun (chowProperPushforward_id K _ hW₀).2, LinearMap.id_apply, ← e₁, ← e₀] at hcmp
  have h := rationalChowReindex_injective _ hcmp
  rw [openChowRestriction_apply, h]
  refine (congrArg _ (rationalChowFlatPullback_id_eq_reindex hW₀ hiflat hidim _ _)).trans ?_
  exact (rationalChowReindex_trans _ _ _).trans (rationalChowReindex_rfl _)

end HodgeAtoms.Stack
