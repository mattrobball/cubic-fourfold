module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_etale
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.atlas_dim_bounds
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # An atlas of the mixed space with bounded dimension

For a separated finite-type Deligne-Mumford stack `X` over a field with a torus action and a
stable pair `a`, the mixed space of `a` has an étale atlas `U'` with
`dim U' + t ≤ d + dim a`, where `d` bounds the dimension of `X` at geometric points and `t` is the
rank of the torus. The proof compares `mixed ×_B U_a` with `X ×_S U_a` through the torsor
trivialization and counts dimensions on scheme atlases.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Fibrewise equivalences out of a 2-fibre product transport along an equation of the first
factor and a heterogeneous equation of the first leg. -/
private lemma egTriv_transport {S : Scheme.{u}} {M M' BB BP : StackOver S}
    {R : StackInGroupoids.{u}} (m : StackOver.Hom M BB) (m' : StackOver.Hom M' BB)
    (bp : StackOver.Hom BP BB) (hM : M = M') (hm : m ≍ m')
    (h : ∃ e : StackInGroupoids.Hom (StackOver.twoFibreProduct m bp).X R,
      ∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) :
    ∃ e : StackInGroupoids.Hom (StackOver.twoFibreProduct m' bp).X R,
      ∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence := by
  subst hM
  obtain rfl := eq_of_heq hm
  exact h

/-- After base change to the torsor `U_a → B_a`, the mixed space of `a` is fibrewise equivalent
to `X ×_S U_a`. -/
private lemma egMixed_triv {K : Type u} [Field K] (t : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    {v d' : ℤ} (a : EdidinGrahamStablePair (K := K) t v d') :
    ∃ Φ : StackInGroupoids.Hom
        (StackInGroupoids.twoFiberProduct
          (StackOver.twoFibreProductSnd
            (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)
            a.classifying).left
          (schemeStackMap a.pair.torsorObject.π.left))
        (StackInGroupoids.twoFiberProduct (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.torsorObject.E.hom))).toBase),
      ∀ U : Scheme.{u}ᵒᵖ, (Φ.app ⟨U⟩).toFunctor.IsEquivalence := by
  let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
  have : IsAffineHom (Grp.X Tgrp).hom := splitTorus_isAffineHom t
  have : Flat (Grp.X Tgrp).hom := splitTorus_flat t
  have : LocallyOfFinitePresentation (Grp.X Tgrp).hom := splitTorus_locallyOfFinitePresentation t
  let q := stackActionQuotientForget Tgrp X A
  obtain ⟨c, ⟨hc_id⟩, hc_all⟩ :=
    stackActionMixedQuotientToBase_classifies Tgrp a.pair.quotient a.pair.torsorObject
  obtain ⟨hM, hm⟩ := hc_all X A
  obtain ⟨e, he, -⟩ :=
    stackActionMixedQuotient_trivializes Tgrp X A a.pair.quotient a.pair.torsorObject
  obtain ⟨e', he'⟩ := egTriv_transport _ (StackOver.twoFibreProductSnd q c) _ hM hm ⟨e, he⟩
  let cls : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
      (G := (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X.toSchPseudofunctor))
      a.classifying.left c.left :=
    strongTrans_iso_of_schemeStack a.pair.quotient a.classifying.left c.left
      (a.classifies.some ≪≫ hc_id.symm)
  obtain ⟨F₁, hF₁, ⟨cF₁⟩⟩ := twoFiber_rightIso_overEquiv q.left cls
  obtain ⟨F₂, hF₂, -⟩ := twoFiber_leftLeg_overEquiv
    (StackOver.twoFibreProductSnd q a.classifying).left (StackOver.twoFibreProductSnd q c).left
    (schemeStackMap a.pair.torsorObject.π.left) F₁ cF₁ hF₁
  refine ⟨F₂ ≫ e', fun U => ?_⟩
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hF₂ ⟨U⟩) (he' U)

/-- The total space of the torsor of a good pair has Krull dimension at most the dimension of
the pair, and is locally of finite type over the base field. -/
private lemma egTorsor_total_dim {K : Type u} [Field K] (t : ℕ) {v d' : ℤ}
    (a : EdidinGrahamStablePair (K := K) t v d') :
    topologicalKrullDim a.pair.torsorObject.E.left ≤ ((a.pair.dimension : ℕ∞) : WithBot ℕ∞) ∧
      LocallyOfFiniteType a.pair.torsorObject.E.hom := by
  let S := Spec (CommRingCat.of K)
  let _ := a.pair.action
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  refine ⟨?_, ?_⟩
  · calc topologicalKrullDim a.pair.torsorObject.E.left
        ≤ topologicalKrullDim (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) :=
          a.pair.openTorsor.eps.left.isOpenEmbedding.isInducing.topologicalKrullDim_le
      _ = topologicalKrullDim (Spec (.of (MvPolynomial (ULift.{u} (Fin a.pair.dimension)) K))) :=
          (Scheme.homeoOfIso (AffineSpace.SpecIso (ULift.{u} (Fin a.pair.dimension))
            (.of K))).isHomeomorph.topologicalKrullDim_eq
      _ = ((a.pair.dimension : ℕ∞) : WithBot ℕ∞) := by
          rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec_mvPolynomial,
            ringKrullDim_eq_zero_of_isField (Field.toIsField K),
            Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
          simp
  · have h1 : a.pair.torsorObject.E.hom =
        a.pair.openTorsor.eps.left ≫ ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S) :=
      a.pair.openTorsor.eps.w.symm
    have h2 : LocallyOfFiniteType a.pair.openTorsor.eps.left := inferInstance
    have h3 : LocallyOfFiniteType
        ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          Spec (CommRingCat.of K)) := inferInstance
    rw [h1]
    exact MorphismProperty.comp_mem _ _ _ h2 h3

/-- The mixed space of a stable pair has an étale atlas `U'` with `dim U' + t ≤ d + dim a`. -/
theorem eg_mixed_atlas_dim_bound {K : Type u} [Field K] (t : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hXne : Nonempty (GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X))
    {v d' : ℤ} (a : EdidinGrahamStablePair (K := K) t v d')
    (hmix : IsDeligneMumford (a.mixed
      (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).X) :
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint
      (StackOver.ofSlice X.val X.property.1 X.property.2).X,
      HasDimensionAt (StackOver.ofSlice X.val X.property.1 X.property.2) x m}
    0 ≤ d ∧ ∃ (U' : Scheme.{u}) (p' : StackInGroupoids.Hom (schemeStack U')
        (a.mixed (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).X),
      IsRepresentableWith (HoldsViaSome @Etale) p' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p' ∧
      topologicalKrullDim U' + ((t : ℕ∞) : WithBot ℕ∞) ≤
        ((d.toNat : ℕ∞) : WithBot ℕ∞) + ((a.pair.dimension : ℕ∞) : WithBot ℕ∞) := by
  intro d
  let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
  let q := stackActionQuotientForget Tgrp X A
  let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
  let P_a := a.pair.torsorObject
  obtain ⟨U_X, p_X, -, hUX_lft, hpX_et, hpX_surj, hd0, hdimX⟩ :=
    exists_affine_etale_atlas_krullDim_le X₀ hX hXne
  obtain ⟨U', p', hp'_et, hp'_surj⟩ := hmix.exists_etale_atlas
  refine ⟨hd0, U', p', hp'_et, hp'_surj, ?_⟩
  -- the atlas `U' ×_{B_a} U_a` of `mixed ×_{B_a} U_a`
  let m_a := StackOver.twoFibreProductSnd q a.classifying
  let t_a : (schemeStack U').toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor :=
    p'.vcomp m_a.left
  let f' : U' ⟶ a.pair.quotient.left := ((t_a.app ⟨op U'⟩).toFunctor.obj ⟨⟨𝟙 U'⟩⟩).down.as
  have hf' : ∀ (T : Scheme.{u}) (h : T ⟶ U'),
      ((m_a.left.app ⟨op T⟩).toFunctor.obj ((p'.app ⟨op T⟩).toFunctor.obj ⟨⟨h⟩⟩)).down.as =
        h ≫ f' := fun T h =>
    schemeStackHom_pt_eq t_a T h
  obtain ⟨q_a, hqa_et, hqa_surj⟩ :=
    etale_surj_baseChange_scheme p' hp'_et hp'_surj m_a.left f' hf' P_a.π.left
  obtain ⟨Φ, hΦ⟩ := egMixed_triv t X A a
  have hΦ' : Φ.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).mpr fun T => hΦ (op T)
  obtain ⟨hqΦ_et, hqΦ_surj⟩ := etale_surj_comp_equiv q_a hqa_et hqa_surj Φ hΦ'
  -- the atlas `U_X ×_S U_a` of `X ×_S U_a`
  let t_X : (schemeStack U_X.left).toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor := p_X.left.vcomp X₀.toBase
  let f_X : U_X.left ⟶ Spec (CommRingCat.of K) :=
    ((t_X.app ⟨op U_X.left⟩).toFunctor.obj ⟨⟨𝟙 U_X.left⟩⟩).down.as
  have hf_X : ∀ (T : Scheme.{u}) (h : T ⟶ U_X.left),
      ((X₀.toBase.app ⟨op T⟩).toFunctor.obj ((p_X.left.app ⟨op T⟩).toFunctor.obj ⟨⟨h⟩⟩)).down.as =
        h ≫ f_X := fun T h =>
    schemeStackHom_pt_eq t_X T h
  obtain ⟨q_X, hqX_et, hqX_surj⟩ :=
    etale_surj_baseChange_scheme p_X.left hpX_et hpX_surj X₀.toBase f_X hf_X P_a.E.hom
  have hdim_eq : topologicalKrullDim (pullback f' P_a.π.left : Scheme.{u}) =
      topologicalKrullDim (pullback f_X P_a.E.hom : Scheme.{u}) :=
    etale_atlases_krullDim_eq (q_a.vcomp Φ) q_X hqΦ_et hqΦ_surj hqX_et hqX_surj
  -- dimension of `U_X ×_S U_a`
  obtain ⟨hdimUa, hUa_lft⟩ := egTorsor_total_dim t a
  have : IsLocallyNoetherian U_X.left := LocallyOfFiniteType.isLocallyNoetherian U_X.hom
  have : IsLocallyNoetherian (pullback f_X P_a.E.hom : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f_X P_a.E.hom)
  have : RelativeDimensionLE a.pair.dimension P_a.E.hom := ⟨fun x =>
    Stacks.AlgebraicGeometry.topologicalKrullDim_fiber_le_of_preimage_subset P_a.E.hom x Set.univ
      (Set.subset_univ _)
      ((Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.trans_le hdimUa)⟩
  have hdim_XUa : topologicalKrullDim (pullback f_X P_a.E.hom : Scheme.{u}) ≤
      ((d.toNat : ℕ∞) : WithBot ℕ∞) + ((a.pair.dimension : ℕ∞) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_add_of_relativeDimensionLE (pullback.fst f_X P_a.E.hom)).trans
      (add_le_add hdimX (le_of_eq (by norm_cast)))
  -- torsor base change adds `t`
  let _ : ModObj (Grp.X Tgrp) P_a.E := P_a.act
  have := P_a.isTorsor
  calc topologicalKrullDim U' + ((t : ℕ∞) : WithBot ℕ∞)
      ≤ topologicalKrullDim (pullback f' P_a.π.left : Scheme.{u}) :=
        fppfTorsor_baseChange_krullDim_ge t P_a.π f'
    _ = topologicalKrullDim (pullback f_X P_a.E.hom : Scheme.{u}) := hdim_eq
    _ ≤ _ := hdim_XUa

end HodgeAtoms.Stack
