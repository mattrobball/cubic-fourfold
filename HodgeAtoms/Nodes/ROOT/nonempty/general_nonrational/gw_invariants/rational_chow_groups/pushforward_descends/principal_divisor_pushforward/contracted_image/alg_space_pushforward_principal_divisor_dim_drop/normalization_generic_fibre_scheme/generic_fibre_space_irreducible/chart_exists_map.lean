module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_map_nonempty

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Compatibility of the lift to a space representation: the fibre-product point
attached by the representing equivalence to the lifted point has first component the
first leg applied to the point and second component the second leg applied to it. -/
private theorem spaceRep_lift_compat {F G : SchPseudofunctor.{u}} {f : F ⟶ G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f t)
    {V : Scheme.{u}}
    {a₁ : (schemeStack V).toSchPseudofunctor ⟶ F}
    {a₂ : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    (e : a₁ ≫ f ≅ a₂ ≫ t)
    (liftT : (schemeStack V).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)
    (hliftT : liftT = TauCeti.Stack.twoFiberProduct.lift f t a₁ a₂ e)
    (ψs : (schemeStack V).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space)
    (hψs : ψs = liftT ≫ R.bicategoricalEquivalence.inv)
    (b : Scheme.{u}ᵒᵖ) (z : b.unop ⟶ V) :
    Nonempty ((R.objOf ((HodgeAtoms.Stack.homOfStrongTrans ψs).app b z)).fst ≅
      (a₁.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) ∧
    (R.objOf ((HodgeAtoms.Stack.homOfStrongTrans ψs).app b z)).snd =
      (a₂.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
  subst hψs
  have hψapp : (HodgeAtoms.Stack.homOfStrongTrans (liftT ≫
        R.bicategoricalEquivalence.inv)).app b z =
      Pseudofunctor.ofPresheaf.objEquiv b
        ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj
          ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩)) := by
    have happ := HodgeAtoms.Stack.homOfStrongTrans_app
      (liftT ≫ R.bicategoricalEquivalence.inv) b z
    rw [happ]
    exact congrArg _ (by
      rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor]
      rfl)
  have hobjOf : R.objOf ((HodgeAtoms.Stack.homOfStrongTrans
        (liftT ≫ R.bicategoricalEquivalence.inv)).app b z) =
      (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
        ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj
          ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩)) := by
    have e1 : ULift.up (Discrete.mk
          ((HodgeAtoms.Stack.homOfStrongTrans
            (liftT ≫ R.bicategoricalEquivalence.inv)).app b z)) =
        (R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj
          ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) := by
      rw [hψapp]
      exact (Pseudofunctor.ofPresheaf.objEquiv b).left_inv _
    rw [R.objOf_eq, e1]
    exact (R.bicategoricalEquivalence_hom_app_obj b _).symm
  have hiso : R.objOf ((HodgeAtoms.Stack.homOfStrongTrans
        (liftT ≫ R.bicategoricalEquivalence.inv)).app b z) ≅
      (liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
    rw [hobjOf]
    have hcomp := (CategoryTheory.Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp R.bicategoricalEquivalence.counit ⟨b⟩)).app
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩)
    rwa [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor,
      Functor.comp_obj] at hcomp
  have hfstiso : (liftT ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) ≅ a₁ := by
    rw [hliftT]
    exact TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t a₁ a₂ e
  have hfstapp := (CategoryTheory.Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp hfstiso ⟨b⟩)).app ⟨⟨z⟩⟩
  rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor] at hfstapp
  have hfstapp2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) ≅ (a₁.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩ := hfstapp
  have hsndiso : (liftT ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ≅ a₂ := by
    rw [hliftT]
    exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t a₁ a₂ e
  have hsndapp := (CategoryTheory.Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp hsndiso ⟨b⟩)).app ⟨⟨z⟩⟩
  rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor] at hsndapp
  have hsndapp2 : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) ≅ (a₂.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩ := hsndapp
  have hfstobj : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) =
      ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩).fst := rfl
  have hsndobj : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩) =
      ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩).snd := rfl
  refine ⟨⟨?_⟩, ?_⟩
  · have hfiso : (R.objOf ((HodgeAtoms.Stack.homOfStrongTrans
          (liftT ≫ R.bicategoricalEquivalence.inv)).app b z)).fst ≅
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩).fst :=
      (CategoryTheory.Limits.CategoricalPullback.π₁ _ _).mapIso hiso
    exact hfiso ≪≫ eqToIso hfstobj.symm ≪≫ hfstapp2
  · have h := Pseudofunctor.ofPresheaf.eq_of_hom
      (P := yoneda.obj T) hiso.hom.snd
    have hs1 : (R.objOf ((HodgeAtoms.Stack.homOfStrongTrans
          (liftT ≫ R.bicategoricalEquivalence.inv)).app b z)).snd =
        ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩).snd := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      exact h
    have hs2 : ((liftT.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩).snd =
        (a₂.app ⟨b⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
      have h2 := Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj T) hsndapp2.hom
      rw [hsndobj] at h2
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      exact h2
    rw [hs1, hs2]

/-- Chart map step: the generic fibre `V` of the restricted atlas `X₁ → B` (the pullback
of `f₁` along `Spec K(B) → B`) is nonempty, and the fibre-product representation `R` restricts
to a morphism `ψ : h_V ⟶ R.space` whose point over any test scheme has first component the
atlas composite of the `X₁`-point and second component the `K(B)`-point. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_map"]
theorem normalizationGenericFibre_space_irreducible_chart_exists_map {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (U : Scheme.{u}) (hUred : AlgebraicGeometry.IsReduced U)
    (pU : U ⟶ Spec (CommRingCat.of K)) (hpU : LocallyOfFiniteType pU)
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hUdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (hφ_dense : DenseRange (Points.map φ))
    (X₁ : Scheme.{u}) (hX₁red : AlgebraicGeometry.IsReduced X₁)
    (i₁ : X₁ ⟶ U) (hi₁ : IsOpenImmersion i₁)
    (f₁ : X₁ ⟶ B) (hf₁ : IsDominant f₁)
    (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
    (hpX₁ : LocallyOfFiniteType pX₁) (hpB : LocallyOfFiniteType pB)
    (hfp : f₁ ≫ pB = pX₁)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hX₁dim : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (ha₁E : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t)) :
    ∃ (V : Scheme.{u}) (ψ : yoneda.obj V ⟶ R.space) (q : V ⟶ X₁)
      (r : V ⟶ Spec (B.residueField (genericPoint B))),
      IsPullback q r f₁ (B.fromSpecResidueField (genericPoint B)) ∧ Nonempty V ∧
        ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj V).obj b),
          Nonempty ((R.objOf (ψ.app b z)).fst ≅
            ((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).app
              ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((yoneda.map (q ≫ i₁)).app b z)))) ∧
          (R.objOf (ψ.app b z)).snd =
            ULift.up (Discrete.mk ((yoneda.map r).app b z)) := by
  classical
  let V : Scheme.{u} :=
    CategoryTheory.Limits.pullback f₁ (B.fromSpecResidueField (genericPoint B))
  let q : V ⟶ X₁ :=
    CategoryTheory.Limits.pullback.fst f₁ (B.fromSpecResidueField (genericPoint B))
  let r : V ⟶ Spec (B.residueField (genericPoint B)) :=
    CategoryTheory.Limits.pullback.snd f₁ (B.fromSpecResidueField (genericPoint B))
  have hpull : IsPullback q r f₁ (B.fromSpecResidueField (genericPoint B)) :=
    CategoryTheory.IsPullback.of_hasPullback f₁ _
  have hVne : Nonempty V :=
    normalizationGenericFibre_space_irreducible_chart_exists_map_nonempty k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁
      pX₁ pB hpX₁ hpB hfp hsq hX₁dim ha₁E
  let atlasComp :=
    a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let F2G := Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  let t₂ : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let schQI : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (q ≫ i₁)
  let a₁ : (schemeStack V).toSchPseudofunctor ⟶ νM₁.source.X.toSchPseudofunctor :=
    schQI.vcomp atlasComp
  let schR : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r
  let a₂ : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor :=
    schR
  have heq : yoneda.map (q ≫ i₁) ≫ φ =
      yoneda.map r ≫ (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) := by
    calc yoneda.map (q ≫ i₁) ≫ φ = yoneda.map q ≫ (yoneda.map i₁ ≫ φ) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
      _ = yoneda.map q ≫ (yoneda.map f₁ ≫ jB) := by rw [hsq.w]
      _ = yoneda.map r ≫ (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) := by
          rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp, hpull.w,
            CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
  let θ : (schemeStack U).toSchPseudofunctor ⟶
      (StackOver.ofAlgSpace M₂).toOver.left.toSchPseudofunctor :=
    atlasComp ≫ F2G
  let atlasC : (schemeStack U).toSchPseudofunctor ⟶
      νM₁.source.toOver.left.toSchPseudofunctor := atlasComp
  let iνL : νM₁.source.toOver.left.toSchPseudofunctor ⟶
      (StackOver.ofAlgSpace M₁).toOver.left.toSchPseudofunctor := iν.left
  let gL : (StackOver.ofAlgSpace M₁).toOver.left.toSchPseudofunctor ⟶
      (StackOver.ofAlgSpace M₂).toOver.left.toSchPseudofunctor := gStack.left
  let θ' : (schemeStack U).toSchPseudofunctor ⟶
      (StackOver.ofAlgSpace M₂).toOver.left.toSchPseudofunctor :=
    (atlasC ≫ iνL) ≫ gL
  have hθ' : HodgeAtoms.Stack.homOfStrongTrans θ' = φ := hφ.symm
  have hα := (α_ atlasC iνL gL).symm
  have hθiso : θ ≅ θ' := hα
  have hθ : HodgeAtoms.Stack.homOfStrongTrans θ = φ :=
    (HodgeAtoms.Stack.homOfStrongTrans_functorial.2.2 hθiso).trans hθ'
  have keyL : a₁ ≫ F2G ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q ≫ i₁) ≫ φ) :=
    (α_ schQI atlasComp F2G) ≪≫
      Bicategory.whiskerLeftIso schQI
        (HodgeAtoms.Stack.mapNatTransHomOfStrongTransIso θ).symm ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (q ≫ i₁))
        (HodgeAtoms.Stack.homOfStrongTrans θ)).symm ≪≫
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom
        (congrArg (fun α => yoneda.map (q ≫ i₁) ≫ α) hθ))
  have keyR : a₂ ≫ t₂ ≅ HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map r ≫ (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map r)
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).symm
  have e : a₁ ≫ F2G ≅ a₂ ≫ t₂ :=
    keyL ≪≫ eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom heq) ≪≫ keyR.symm
  let liftT : (schemeStack V).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} F2G t₂ :=
    TauCeti.Stack.twoFiberProduct.lift F2G t₂ a₁ a₂ e
  let ψs : (schemeStack V).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    liftT ≫ R.bicategoricalEquivalence.inv
  let ψ : yoneda.obj V ⟶ R.space := HodgeAtoms.Stack.homOfStrongTrans ψs
  refine ⟨V, ψ, q, r, hpull, hVne, ?_⟩
  intro b z
  exact spaceRep_lift_compat R e liftT rfl ψs rfl b z

end HodgeAtoms.Stack
