module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits.CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every scheme base change of a fibrewise equivalence of stacks has a section
that is an equivalence on every fibre, obtained from the inverse equivalence
through the universal property of the 2-fibre product. -/
@[blueprint "equiv_is_proper_flat_pure_dim_zero.equiv_snd_section"]
theorem equiv_snd_section {X Y : StackInGroupoids.{u}} (e : StackInGroupoids.Hom X Y)
    (he : e.IsFiberwiseEquiv) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor) :
    ∃ σ : (schemeStack T).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} e t),
      Nonempty (σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t ≅
        𝟙 (schemeStack T).toSchPseudofunctor) ∧
      ∀ b : Scheme.{u}ᵒᵖ, (σ.app ⟨b⟩).toFunctor.IsEquivalence := by
  classical
  have heApp : ∀ S : Scheme.{u}, (e.app (.mk (Opposite.op S))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he
  haveI : ∀ a : CategoryTheory.LocallyDiscrete (Scheme.{u})ᵒᵖ,
      (e.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with
    | mk b =>
      cases b with
      | op S => exact heApp S
  obtain ⟨E, hEhom⟩ : ∃ E : Bicategory.Equivalence X.toSchPseudofunctor
      Y.toSchPseudofunctor, E.hom = e :=
    ⟨e.equivalenceOfIsEquivalence,
      CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := e)⟩
  have hθ : (t ≫ E.inv) ≫ e ≅ (𝟙 (schemeStack T).toSchPseudofunctor) ≫ t := by
    rw [← hEhom]
    let t' : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := t
    have step1 := α_ t' E.inv E.hom
    have step2 : t' ≫ (E.inv ≫ E.hom) ≅ t' ≫ 𝟙 Y.toSchPseudofunctor :=
      Bicategory.whiskerLeftIso t' E.counit
    have step3 : t' ≫ 𝟙 Y.toSchPseudofunctor ≅ t' := Bicategory.rightUnitor t'
    have step4 : t' ≅ 𝟙 (schemeStack T).toSchPseudofunctor ≫ t' :=
      (Bicategory.leftUnitor t').symm
    exact step1 ≪≫ step2 ≪≫ step3 ≪≫ step4
  obtain ⟨σ, -, eB, -⟩ := (twoFibreProduct_universal.{u, u + 1} e t
    (schemeStack T).toSchPseudofunctor).1 (t ≫ E.inv)
    (𝟙 (schemeStack T).toSchPseudofunctor) hθ
  refine ⟨σ, ⟨eB⟩, fun b => ?_⟩
  haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t).app ⟨b⟩).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd
        e t he) b.unop
  haveI : ((𝟙 (schemeStack T).toSchPseudofunctor :
      (schemeStack T).toSchPseudofunctor ⟶ _).app ⟨b⟩).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 _).IsEquivalence
  exact isEquivalence_app_of_comp_iso σ _ (𝟙 _) eB ⟨b⟩

/-- The scheme morphism underlying an étale atlas of a scheme base change of a
fibrewise equivalence, followed by the second projection, is étale: the base
change is represented by the test scheme itself, and an étale atlas factors
through an étale scheme morphism. -/
@[blueprint "equiv_is_proper_flat_pure_dim_zero.equiv_etale_schemeMap"]
theorem equiv_etale_schemeMap {X Y : StackInGroupoids.{u}} (e : StackInGroupoids.Hom X Y)
    (he : e.IsFiberwiseEquiv) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} e t))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p) :
    Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t)))) := by
  classical
  have heApp : ∀ S : Scheme.{u}, (e.app (.mk (Opposite.op S))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he
  obtain ⟨R, -⟩ := exists_spaceRep_isProperHom e (fun b => heApp b.unop) t
  have hIso : IsIso R.toBase := by
    have hb : ∀ b, IsIso (R.toBase.app b) := fun b => by
      haveI := heApp b.unop
      haveI := R.isEquivalence b
      have h1 : (π₂ (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).IsEquivalence :=
        CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
      let Q := R.equiv b ⋙ π₂ (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
      have hQ : Q.IsEquivalence := inferInstance
      rw [CategoryTheory.isIso_iff_bijective]
      constructor
      · intro x y hxy
        have heq : Q.obj ⟨⟨x⟩⟩ = Q.obj ⟨⟨y⟩⟩ :=
          congrArg (fun z => (⟨⟨z⟩⟩ :
            ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)))) hxy
        exact Discrete.eq_of_hom (Q.preimage (eqToHom heq))
      · intro y
        refine ⟨(Q.objPreimage ⟨⟨y⟩⟩).down.as, ?_⟩
        exact hom_eq (yoneda.obj T) (Q.objObjPreimageIso ⟨⟨y⟩⟩).hom
    exact NatIso.isIso_of_isIso_app _
  obtain ⟨q, hqEt, hfac⟩ := etale_factor_of_spaceRep_scheme R (asIso R.toBase) (𝟙 T)
    (by simp) p hpE
  rw [hfac, Category.comp_id]
  exact hqEt

/-- The chosen map on points of a scheme base change of a fibrewise
equivalence is a homeomorphism, realised by any fibrewise-equivalence section. -/
@[blueprint "equiv_is_proper_flat_pure_dim_zero.equiv_isHomeomorph_pointsMap_snd"]
theorem equiv_isHomeomorph_pointsMap_snd {X Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom X Y) (he : e.IsFiberwiseEquiv) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) Y) :
    @IsHomeomorph _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack e t))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack e t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t))) := by
  classical
  obtain ⟨σ, ⟨eσ⟩, -⟩ := equiv_snd_section e he T t
  refine isHomeomorph_choose_of_section (W := twoFibreProductStack e t)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t) σ (fun b => ?_) (fun b z => ?_)
  · exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd
        e t he) b.as.unop
  · have η : (σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t).app b ≅
        (𝟙 (schemeStack T).toSchPseudofunctor :
          (schemeStack T).toSchPseudofunctor ⟶ _).app b :=
      Iso.mk (eσ.hom.as.app b) (eσ.inv.as.app b)
        (congrArg (fun z => z.as.app b) eσ.hom_inv_id)
        (congrArg (fun z => z.as.app b) eσ.inv_hom_id)
    exact ⟨(Cat.Hom.toNatIso η).app z⟩

/-- For a smooth atlas of a scheme base change of a fibrewise equivalence, the
composite scheme morphism to the test scheme is locally of finite type. -/
@[blueprint "equiv_is_proper_flat_pure_dim_zero.equiv_locallyOfFiniteType_atlas_snd"]
theorem equiv_locallyOfFiniteType_atlas_snd {X Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom X Y) (he : e.IsFiberwiseEquiv) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} e t)) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t)))) := by
  classical
  obtain ⟨σ, ⟨eσ⟩, hσ⟩ := equiv_snd_section e he T t
  obtain ⟨-, -, hR⟩ := A.isSmooth
  obtain ⟨R, π, hπ⟩ := hR T σ
  have hsrc := isIso_toSource hσ R
  have hatlas := π.isEtaleAtlas.comp_iso (asIso R.toSource)
  obtain ⟨v, hv⟩ := yoneda.map_surjective (π.a ≫ R.toSource)
  rw [asIso_hom, ← hv] at hatlas
  obtain ⟨hve, hvs⟩ := (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff v).1 hatlas
  let w := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
    (Y := yoneda.obj T)
    (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t)))
  have hcomp : R.toSource ≫ yoneda.map w = R.toBase := by
    rw [show yoneda.map w = homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t)) from
        yoneda.map_preimage _]
    ext b r
    let o := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩)
    have η : (σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t).app ⟨b⟩ ≅
        (𝟙 (schemeStack T).toSchPseudofunctor :
          (schemeStack T).toSchPseudofunctor ⟶ _).app ⟨b⟩ :=
      Iso.mk (eσ.hom.as.app ⟨b⟩) (eσ.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eσ.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eσ.inv_hom_id)
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := b)
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e t).app ⟨b⟩).toFunctor.map o.iso.hom ≫
        (Cat.Hom.toNatIso η).hom.app o.snd)
  have hvw : v ≫ w = yoneda.preimage (π.a ≫ R.toBase) := by
    apply yoneda.map_injective
    simp [hv, ← hcomp]
  have hlft : LocallyOfFiniteType (v ≫ w) := by
    rw [hvw]
    infer_instance
  exact locallyOfFiniteType_of_etale_surjective_comp _ _ _ v w hve hvs hlft

/-- A fibrewise equivalence of separated finite-type Deligne-Mumford stacks over a
field is proper, flat, and of pure relative dimension zero: it is an isomorphism
in the 2-category of stacks, so every scheme base change is an equivalence of
groupoids, hence flat of relative dimension zero, and it is separated, of finite
type, and universally closed. This is a missing lemma for the transport child
`cyclePushforward_flatPullback_equiv_transport`; see its node. -/
@[blueprint "equiv_is_proper_flat_pure_dim_zero"]
theorem equiv_isProper_flat_pureDimensionZero
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv) :
    IsProperMorphismDMStacks hX hY e ∧ IsFlatMorphismDMStacks e.left ∧
      IsPureRelativeDimensionDMStacks e.left 0 := by
  classical
  have heApp : ∀ S : Scheme.{u},
      (e.left.app (.mk (Opposite.op S))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp heEquiv
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T t V _hOpen hCompact
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (twoFibreProductStack e.left t)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    exact (IsHomeomorph.homeomorph _
      (equiv_isHomeomorph_pointsMap_snd e.left heEquiv T t)).isCompact_preimage.mpr hCompact
  · intro T t A
    exact equiv_locallyOfFiniteType_atlas_snd e.left heEquiv T t A
  · obtain ⟨eA, eB, hc⟩ := relativeStackDiagonal_projectionIsos e
    refine ⟨relativeStackDiagonal.{u, u + 1} e.left, eA, eB, hc, ?_⟩
    refine ⟨X.X.isGroupoid,
      (fun S => twoFibreProduct_isGroupoid.{u, u + 1} e.left e.left
        (fun S => X.X.isGroupoid S) (fun S => X.X.isGroupoid S) S), fun T t => ?_⟩
    refine exists_spaceRep_isProperHom _ (fun b => ?_) t
    haveI := heApp b.unop
    have hidI : ((𝟙 X.X.toSchPseudofunctor :
        X.X.toSchPseudofunctor ⟶ _).app ⟨b⟩).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 (X.X.toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence
    have hfstI : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} e.left e.left).app
        ⟨b⟩).toFunctor.IsEquivalence :=
      isEquivalence_catPullback_fst (e.left.app ⟨b⟩).toFunctor (e.left.app ⟨b⟩).toFunctor
    exact @isEquivalence_app_of_comp_iso _ _ _ _ _ _ _ _ eA _ hfstI hidI
  · intro T t
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (twoFibreProductStack e.left t)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    exact (IsHomeomorph.homeomorph _
      (equiv_isHomeomorph_pointsMap_snd e.left heEquiv T t)).isClosedMap
  · intro T t U p hpE _hpS
    haveI := equiv_etale_schemeMap e.left heEquiv T t U p hpE
    infer_instance
  · intro T t
    obtain ⟨σ, -, hσApp⟩ := equiv_snd_section e.left heEquiv T t
    have hσFibe : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := schemeStack T) (Y := twoFibreProductStack e.left t) σ :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
        (X := schemeStack T) (Y := twoFibreProductStack e.left t) σ).mpr
        (fun S => hσApp (Opposite.op S))
    constructor
    · refine ⟨T, σ, ?_, ?_⟩
      · refine IsRepresentableWith.of_fiberwiseEquiv (X := schemeStack T)
          (Y := twoFibreProductStack e.left t) σ hσFibe (HoldsViaSome @Etale)
          (fun S => ⟨⟨S, 𝟙 (yoneda.obj S),
            TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩)
        change Etale (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
      · refine IsRepresentableWith.of_fiberwiseEquiv (X := schemeStack T)
          (Y := twoFibreProductStack e.left t) σ hσFibe (HoldsViaSome @Surjective)
          (fun S => ⟨⟨S, 𝟙 (yoneda.obj S),
            TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩)
        change Surjective (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
    · intro U p hpE _hpS
      haveI : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left t)))) :=
        equiv_etale_schemeMap e.left heEquiv T t U p hpE
      haveI : LocallyQuasiFinite (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
          (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left t)))) :=
        LocallyQuasiFinite.of_formallyUnramified _
      exact PureRelativeDimension.of_locallyQuasiFinite _

end HodgeAtoms.Stack
