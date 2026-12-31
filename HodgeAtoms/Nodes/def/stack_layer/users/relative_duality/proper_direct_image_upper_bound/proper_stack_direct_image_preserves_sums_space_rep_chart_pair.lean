module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

@[reducible]
private noncomputable def spaceRepChartObj {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  ⟨⟨R.space, R.isAlgebraicSpace⟩,
    R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst f t),
    R.firstProjection_isRepresentableWith X.isGroupoid ht⟩

private noncomputable def spaceRepChartEta {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    @Iso ((ofAlgSpace (spaceRepChartObj f t ht R).V).toSchPseudofunctor ⟶
        S.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace (spaceRepChartObj f t ht R).V).toSchPseudofunctor)
        (G := S.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
      (Pseudofunctor.StrongTrans.vcomp (spaceRepChartObj f t ht R).v f) :=
  (Bicategory.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.fst f t) f ≪≫
      Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso f t) ≪≫
      (Bicategory.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd f t) t).symm ≪≫
      Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase t).symm

@[reducible]
private noncomputable def spaceRepChartPair {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).obj
      (op (spaceRepChartObj f t ht R)) :=
  ⟨ObjectProperty.homMk R.toBase, spaceRepChartEta f t ht R⟩

private theorem spaceRepChartPair_fst {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t)
    (B : Scheme.{u}ᵒᵖ) (q : R.space.obj B) :
    (spaceRepChartPair hX hS f t ht R).1.hom.app B q = R.toBase.app B q :=
  rfl

private theorem spaceRepChartPair_snd {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t)
    (B : Scheme.{u}ᵒᵖ) (q : R.space.obj B) :
    ((spaceRepChartPair hX hS f t ht R).2.hom.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk q)) = (R.objOf q).iso.inv := by
  have hR : ((Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase t).inv.as.app
      ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q)) = 𝟙 _ := by
    erw [Bicategory.whiskerRightIso_inv, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.whiskerRight_app]
    have hm : (R.bicategoricalEquivalenceToBase.inv.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk q)) =
        eqToHom (ULift.ext (Discrete.ext (Pseudofunctor.ofPresheaf.eq_of_hom
          ((R.bicategoricalEquivalenceToBase.inv.as.app ⟨B⟩).toNatTrans.app
            (ULift.up (Discrete.mk q)))))) := Discrete.hom_eq
    erw [hm, eqToHom_map]
    rfl
  simp [spaceRepChartPair, spaceRepChartEta]
  erw [Cat.Hom₂.comp_app, hR, Category.id_comp, CategoryTheory.Cat.whiskerLeft_app,
    TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
  rfl

/-- The section pair on the representing space is cartesian: restriction along maps into the
chart is a bijection onto section pairs at the chart of `S`. -/
private theorem spaceRepChartPair_cartesian {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective
        (fun a : W ⟶ spaceRepChartObj f t ht R =>
          (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op
            (spaceRepChartPair hX hS f t ht R)) := by
  classical
  refine sectionPair_cartesian_of_pointwise f hS hX _ _ (spaceRepChartPair hX hS f t ht R) ?_
  intro W τ B x
  let c : CategoricalPullback (f.app ⟨B⟩).toFunctor (t.app ⟨B⟩).toFunctor :=
    ⟨(W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)),
      ((HodgeAtoms.Stack.ofPresheafHom τ.1.hom).app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)),
      ⟨(τ.2.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)),
        (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)),
        congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
          τ.2.inv_hom_id,
        congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
          τ.2.hom_inv_id⟩⟩
  obtain ⟨eiso⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).mp
    (by rw [R.pointOf_objOf])
  let q : R.space.obj B := R.pointOf c
  let α : (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      ((spaceRepChartObj f t ht R).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q)) :=
    (Limits.CategoricalPullback.π₁ (f.app ⟨B⟩).toFunctor (t.app ⟨B⟩).toFunctor).mapIso
      eiso.symm
  have h1 : (spaceRepChartPair hX hS f t ht R).1.hom.app B q = τ.1.hom.app B x := by
    rw [spaceRepChartPair_fst]
    show R.toBase.app B (R.pointOf c) = τ.1.hom.app B x
    rw [R.toBase_pointOf]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  refine ⟨⟨q, α⟩, ⟨h1, ?_⟩, ?_⟩
  · rw [spaceRepChartPair_snd]
    have hαinv : α.inv = eiso.hom.fst := rfl
    rw [hαinv]
    show (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg
        (fun t' : (AlgSpace.ofScheme.obj T).obj.obj B =>
          (ULift.up (Discrete.mk t') :
            (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.obj ⟨B⟩)) h1)) ≫
        (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (R.objOf q).iso.inv ≫ (f.app ⟨B⟩).toFunctor.map eiso.hom.fst
    rw [show (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg
        (fun t' : (AlgSpace.ofScheme.obj T).obj.obj B =>
          (ULift.up (Discrete.mk t') :
            (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.obj ⟨B⟩)) h1)) =
        (t.app ⟨B⟩).toFunctor.map eiso.hom.snd from
        congrArg _ Discrete.hom_eq]
    exact eiso.hom.w'
  · intro p' hp'
    obtain ⟨q', α'⟩ := p'
    obtain ⟨h1', h2'⟩ := hp'
    have h1b : R.toBase.app B q' = τ.1.hom.app B x := by
      rw [← spaceRepChartPair_fst hX hS f t ht R B q']
      exact h1'
    let eᵣ : (R.objOf q').snd ≅ c.snd := eqToIso (by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) B).injective
      rw [R.objOf_snd, objEquiv_schemePt, h1b]
      exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj τ.1.hom (ULift.up (Discrete.mk x) : (Pseudofunctor.ofPresheaf.{u + 1} W.V.obj).obj ⟨B⟩)).symm)
    have hw' : (t.app ⟨B⟩).toFunctor.map eᵣ.hom ≫
        (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (R.objOf q').iso.inv ≫ (f.app ⟨B⟩).toFunctor.map α'.inv := by
      rw [spaceRepChartPair_snd] at h2'
      have htmp : (t.app ⟨B⟩).toFunctor.map eᵣ.hom = (t.app ⟨B⟩).toFunctor.map (eqToHom
          (congrArg (fun t' : (AlgSpace.ofScheme.obj T).obj.obj B =>
            (ULift.up (Discrete.mk t') :
              (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.obj ⟨B⟩)) h1')) :=
        congrArg _ Discrete.hom_eq
      rw [htmp]
      exact h2'
    have hw'' : (t.app ⟨B⟩).toFunctor.map eᵣ.hom ≫ c.iso.inv =
        (R.objOf q').iso.inv ≫ (f.app ⟨B⟩).toFunctor.map α'.inv := hw'
    have hw : (f.app ⟨B⟩).toFunctor.map α'.inv ≫ c.iso.hom =
        (R.objOf q').iso.hom ≫ (t.app ⟨B⟩).toFunctor.map eᵣ.hom := by
      have h1 : (f.app ⟨B⟩).toFunctor.map α'.inv =
          (R.objOf q').iso.hom ≫ ((t.app ⟨B⟩).toFunctor.map eᵣ.hom ≫ c.iso.inv) :=
        (Iso.inv_comp_eq (R.objOf q').iso).mp hw''.symm
      have step1 : (f.app ⟨B⟩).toFunctor.map α'.inv ≫ c.iso.hom =
          ((R.objOf q').iso.hom ≫ ((t.app ⟨B⟩).toFunctor.map eᵣ.hom ≫ c.iso.inv)) ≫
            c.iso.hom := by
        rw [h1]; rfl
      have step2 : ((R.objOf q').iso.hom ≫ ((t.app ⟨B⟩).toFunctor.map eᵣ.hom ≫ c.iso.inv)) ≫
            c.iso.hom =
          (R.objOf q').iso.hom ≫ (t.app ⟨B⟩).toFunctor.map eᵣ.hom :=
        (Category.assoc _ _ _).trans ((congrArg _ (Category.assoc _ _ _)).trans
          ((congrArg _ (congrArg _ (Iso.inv_hom_id c.iso))).trans
            (congrArg _ (Category.comp_id _))))
      exact step1.trans step2
    let e' : R.objOf q' ≅ c := CategoricalPullback.mkIso α'.symm eᵣ hw
    have hq : q' = q := by
      have h := (R.pointOf_eq_iff (c := R.objOf q') (d := c)).mpr ⟨e'⟩
      rwa [R.pointOf_objOf] at h
    subst hq
    have hhom : e'.hom = eiso.hom := (R.subsingleton_hom B _ _).elim _ _
    have hαinv : α'.inv = α.inv := congrArg CategoricalPullback.Hom.fst hhom
    have hαsymm : α'.symm = α.symm := Iso.ext hαinv
    have hα : α' = α := Iso.ext (congrArg Iso.inv hαsymm)
    rw [hα]

/-- For a scheme chart `t : h_T ⟶ S` and an algebraic-space representation `R` of
`X ×_S h_T`, the representing space itself is an étale chart of `X` carrying a
cartesian section pair over the chart of `S` defined by `t`. -/
@[blueprint "stack_proper_direct_image_space_rep_chart_pair"]
theorem stackProperDirectImageSpaceRepChartPair {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    ∃ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).obj (op U)),
      Nonempty (U.V ≅ ⟨R.space, R.isAlgebraicSpace⟩) ∧
        ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          Function.Bijective
            (fun a : W ⟶ U =>
              (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op s) :=
  ⟨spaceRepChartObj f t ht R, spaceRepChartPair hX hS f t ht R, ⟨Iso.refl _⟩,
    spaceRepChartPair_cartesian hX hS f t ht R⟩

/-- The cartesian section pair of `stackProperDirectImageSpaceRepChartPair`, on the chart whose
algebraic space is the representing space of `R` itself: its space map is the projection
`R.toBase` to `T`. -/
theorem stackProperDirectImageSpaceRepChartPair_toBase {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    ∃ (v : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
        X.toSchPseudofunctor)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
      (s : (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).obj
        (op ⟨⟨R.space, R.isAlgebraicSpace⟩, v, hv⟩)),
      s.1 = ObjectProperty.homMk R.toBase ∧
        ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          Function.Bijective
            (fun a : W ⟶ ⟨⟨R.space, R.isAlgebraicSpace⟩, v, hv⟩ =>
              (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op s) :=
  ⟨_, _, spaceRepChartPair hX hS f t ht R, rfl, spaceRepChartPair_cartesian hX hS f t ht R⟩

end HodgeAtoms.Stack
