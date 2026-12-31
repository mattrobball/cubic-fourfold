module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.alg_space_scheme_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.true_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_local_alg
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

/-!
# The iso-class presheaf of the refined atlas chart fibre product is algebraic

Step of `atlas_chart_lift_fibre_data`: the presheaf of isomorphism classes of the
2-fibre product of the lift with a test map is an algebraic space.
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Step of `atlas_chart_lift_fibre_data`: in the chart configuration, the presheaf of
isomorphism classes of the 2-fibre product of the lift `L` with any test map `t'` is an
algebraic space. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_fibre_data_algebraic"]
theorem atlasChartLiftFibreData_isoClassPresheaf_isAlgebraicSpace
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    {T Y : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (f : (schemeStack Y).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : (schemeStack Y).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor)
    (θ : (f ≫ p) ≅ (g ≫ t))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
    (L : (schemeStack Y).toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
    (hL : L = twoFibreProductLift p t f g θ)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (L.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor)))] :
    IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (L.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t' v)
      (fun b => twoFibreProductMapId.{u, u + 1} L t' b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} L t' v w (v ≫ w) rfl)) := by
  classical
  have hPresheafRep : ∀ {Y0 : Scheme.{u}} {Z : AlgSpace.{u}} (α0 : yoneda.obj Y0 ⟶ Z.obj),
      IsRepresentableWith (fun _ _ _ => True)
        (Pseudofunctor.ofPresheafMap.{u + 1} α0 :
          (schemeStack Y0).toSchPseudofunctor ⟶ (ofAlgSpace Z).toSchPseudofunctor) := by
    intro Y0 Z α0
    have eqOfDiscHom : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}, (x ⟶ y) → x = y := by
      intro F b x y h
      rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
      cases h with | mk h => cases h; rfl
    have hsubDisc : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)}
        (a b : x ⟶ y), a = b :=
      fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
    refine ⟨fun T => inferInstance, fun T => inferInstance, ?_⟩
    intro W κ
    obtain ⟨β, hβ⟩ := Pseudofunctor.exists_eq_ofPresheafMap
      ((κ : (schemeStack W).toSchPseudofunctor ⟶ (ofAlgSpace Z).toSchPseudofunctor) :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).StrongTrans
          (Pseudofunctor.ofPresheaf.{u + 1} Z.obj))
    have hκ : κ = Pseudofunctor.ofPresheafMap β := hβ
    subst hκ
    let P : SchemePresheaf.{u} := Limits.pullback α0 β
    have hP : IsAlgebraicSpace P :=
      isAlgebraicSpace_pullback α0 β (IsAlgebraicSpace.yoneda_obj Y0)
        (IsAlgebraicSpace.yoneda_obj W) Z.property
    have hcomm : ∀ (b : Scheme.{u}ᵒᵖ) (x : P.obj b),
        α0.app b ((Limits.pullback.fst α0 β).app b x) =
          β.app b ((Limits.pullback.snd α0 β).app b x) := by
      intro b x
      have h := congrArg (fun φ => φ.app b x)
        (Limits.pullback.condition :
          Limits.pullback.fst α0 β ≫ α0 = Limits.pullback.snd α0 β ≫ β)
      simpa using h
    have hPext : ∀ {b : Scheme.{u}ᵒᵖ} {p q : P.obj b},
        (Limits.pullback.fst α0 β).app b p = (Limits.pullback.fst α0 β).app b q →
        (Limits.pullback.snd α0 β).app b p = (Limits.pullback.snd α0 β).app b q →
        p = q := by
      intro b p q hp hq
      have hb := (Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback α0 β).app b)
      exact hb.2.1 p q ⟨hp, hq⟩
    let f0 : (schemeStack Y0).toSchPseudofunctor ⟶ (ofAlgSpace Z).toSchPseudofunctor :=
      Pseudofunctor.ofPresheafMap α0
    let κ0 : (schemeStack W).toSchPseudofunctor ⟶ (ofAlgSpace Z).toSchPseudofunctor :=
      Pseudofunctor.ofPresheafMap β
    let equivF (b : Scheme.{u}ᵒᵖ) :
        (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
          CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := ULift.up (Discrete.mk ((Limits.pullback.fst α0 β).app b x.down.as))
            snd := ULift.up (Discrete.mk ((Limits.pullback.snd α0 β).app b x.down.as))
            iso := eqToIso (congrArg
              (fun z => (ULift.up (Discrete.mk z) :
                ULift.{u + 1} (Discrete (Z.obj.obj b)))) (hcomm b x.down.as)) }
        map := fun {x y} k => by
          obtain rfl := eqOfDiscHom k
          exact 𝟙 _
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> exact hsubDisc _ _
        map_comp := fun {x y z} k₁ k₂ => by
          apply CategoricalPullback.hom_ext <;> exact hsubDisc _ _ }
    have hpt : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor),
        ∃ p : P.obj b, (Limits.pullback.fst α0 β).app b p = c.fst.down.as ∧
          (Limits.pullback.snd α0 β).app b p = c.snd.down.as := by
      intro b c
      have hc : α0.app b c.fst.down.as = β.app b c.snd.down.as :=
        hom_eq Z.obj c.iso.hom
      have hsq : yoneda.map c.fst.down.as ≫ α0 = yoneda.map c.snd.down.as ≫ β :=
        yonedaEquiv.injective (by simpa [yonedaEquiv] using hc)
      refine ⟨(Limits.pullback.lift (yoneda.map c.fst.down.as)
        (yoneda.map c.snd.down.as) hsq).app b (𝟙 b.unop), ?_, ?_⟩
      · calc (Limits.pullback.fst α0 β).app b
              ((Limits.pullback.lift (yoneda.map c.fst.down.as)
                (yoneda.map c.snd.down.as) hsq).app b (𝟙 b.unop))
            = ((Limits.pullback.lift
                (yoneda.map c.fst.down.as) (yoneda.map c.snd.down.as) hsq ≫
                Limits.pullback.fst α0 β).app b)
                (𝟙 b.unop) := rfl
          _ = (yoneda.map c.fst.down.as).app b (𝟙 b.unop) := by
              rw [Limits.pullback.lift_fst]
          _ = c.fst.down.as := by simp
      · calc (Limits.pullback.snd α0 β).app b
              ((Limits.pullback.lift (yoneda.map c.fst.down.as)
                (yoneda.map c.snd.down.as) hsq).app b (𝟙 b.unop))
            = ((Limits.pullback.lift
                (yoneda.map c.fst.down.as) (yoneda.map c.snd.down.as) hsq ≫
                Limits.pullback.snd α0 β).app b)
                (𝟙 b.unop) := rfl
          _ = (yoneda.map c.snd.down.as).app b (𝟙 b.unop) := by
              rw [Limits.pullback.lift_snd]
          _ = c.snd.down.as := by simp
    let ptOf (b : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor) : P.obj b :=
      Classical.choose (hpt b c)
    have hptFst : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor),
        (Limits.pullback.fst α0 β).app b (ptOf b c) = c.fst.down.as :=
      fun b c => (Classical.choose_spec (hpt b c)).1
    have hptSnd : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor),
        (Limits.pullback.snd α0 β).app b (ptOf b c) = c.snd.down.as :=
      fun b c => (Classical.choose_spec (hpt b c)).2
    let invF (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (κ0.app ⟨b⟩).toFunctor ⥤
          (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ :=
      { obj := fun c => ULift.up (Discrete.mk (ptOf b c))
        map := fun {c d} k => eqToHom (congrArg
          (fun p => (ULift.up (Discrete.mk p) :
            ULift.{u + 1} (Discrete (P.obj b))))
          (hPext (hptFst b c ▸ hptFst b d ▸ congrArg
            (fun z => z.down.as) (congrArg CategoricalPullback.fst
              (categoricalPullbackULift_eq_of_hom k)))
            (hptSnd b c ▸ hptSnd b d ▸ congrArg
              (fun z => z.down.as) (congrArg CategoricalPullback.snd
                (categoricalPullbackULift_eq_of_hom k)))))
        map_id := fun c => hsubDisc _ _
        map_comp := fun {c d e} k₁ k₂ => hsubDisc _ _ }
    have hequiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
      intro b
      refine Functor.IsEquivalence.mk' (invF b)
        (NatIso.ofComponents (fun x => eqToIso (congrArg
          (fun p => (ULift.up (Discrete.mk p) :
            ULift.{u + 1} (Discrete (P.obj b))))
          (hPext (hptFst b ((equivF b).obj x)).symm
            (hptSnd b ((equivF b).obj x)).symm))) (fun {x y} k => by
          obtain rfl := eqOfDiscHom k
          exact hsubDisc _ _))
        (NatIso.ofComponents (fun c =>
          CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z =>
              (ULift.up (Discrete.mk z) :
                ULift.{u + 1} (Discrete ((yoneda.obj Y0).obj b))))
              (hptFst b c)))
            (eqToIso (congrArg (fun z =>
              (ULift.up (Discrete.mk z) :
                ULift.{u + 1} (Discrete ((yoneda.obj W).obj b))))
              (hptSnd b c)))
            (hsubDisc _ _)) (fun {c d} k => by
          apply CategoricalPullback.hom_ext <;> exact hsubDisc _ _))
    refine ⟨{ space := P
              isAlgebraicSpace := hP
              equiv := equivF
              isEquivalence := hequiv
              naturality := fun {b b'} u => NatIso.ofComponents
                (fun x => CategoricalPullback.mkIso
                  (eqToIso (congrArg (fun z =>
                    (ULift.up (Discrete.mk z) :
                      ULift.{u + 1} (Discrete ((yoneda.obj Y0).obj b'))))
                    ((Limits.pullback.fst α0 β).naturality_apply u x.down.as)))
                  (eqToIso (congrArg (fun z =>
                    (ULift.up (Discrete.mk z) :
                      ULift.{u + 1} (Discrete ((yoneda.obj W).obj b'))))
                    ((Limits.pullback.snd α0 β).naturality_apply u x.down.as)))
                  (hsubDisc _ _))
                (fun {x y} k => by
                  obtain rfl := eqOfDiscHom k
                  apply CategoricalPullback.hom_ext <;> exact hsubDisc _ _) },
            trivial⟩
  have hS : IsAlgebraicStack S := SmoothAtlas.isAlgebraicStack S V
  let Yalg : AlgSpace.{u} := ⟨yoneda.obj Y, IsAlgebraicSpace.yoneda_obj Y⟩
  let qS : (ofAlgSpace Yalg).toSchPseudofunctor ⟶ S.toSchPseudofunctor := f ≫ p
  obtain ⟨Zalg, ⟨eK⟩⟩ := algSpaceSchemeTwoFibreProduct S hS qS t
    (fun _ _ _ => True) (hS.diagonal T t)
  subst hL
  let FsP : (twoFibreProductStack p t).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t
  let eφ : (𝟙 (schemeStack Y).toSchPseudofunctor ≫ f) ≅
      (twoFibreProductLift p t f g θ ≫ FsP) :=
    Bicategory.leftUnitor f ≪≫ (twoFibreProductLift_fstIso p t f g θ).symm
  let φL : (schemeStack Y).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f FsP :=
    twoFibreProductLift f FsP (𝟙 _) (twoFibreProductLift p t f g θ) eφ
  let ePast : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f FsP)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f ≫ p) t) :=
    (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst p t f).equivalenceOfIsEquivalence
  let φK : (schemeStack Y).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (f ≫ p) t :=
    φL ≫ ePast.hom
  have hψrep : IsRepresentableWith (fun _ _ _ => True) (φK ≫ eK.hom) := by
    obtain ⟨αψ, hαψ⟩ := Pseudofunctor.exists_eq_ofPresheafMap
      ((φK ≫ eK.hom) :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Y)).StrongTrans
          (Pseudofunctor.ofPresheaf.{u + 1} Zalg.obj))
    have h := hPresheafRep αψ
    rw [← hαψ] at h
    exact h
  have hφKrep : IsRepresentableWith (fun _ _ _ => True) φK := by
    have hpost := isRepresentableWith_postcomp_of_equivalenceData hψrep eK.inv eK.hom
      eK.counit eK.unit.symm
    exact isRepresentableWith_of_iso
      (α_ φK eK.hom eK.inv ≪≫ whiskerLeftIso φK eK.unit.symm ≪≫
        Bicategory.rightUnitor φK) hpost
  have hφLrep : IsRepresentableWith (fun _ _ _ => True) φL := by
    have hpost := isRepresentableWith_postcomp_of_equivalenceData hφKrep ePast.inv ePast.hom
      ePast.counit ePast.unit.symm
    exact isRepresentableWith_of_iso
      (α_ φL ePast.hom ePast.inv ≪≫ whiskerLeftIso φL ePast.unit.symm ≪≫
        Bicategory.rightUnitor φL) hpost
  have hsndrep : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f FsP) :=
    twoFibreProductSnd_isRepresentableWith f FsP hf
  have hcomp : IsRepresentableWith (fun _ _ _ => True) (φL ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f FsP) :=
    IsRepresentableWith.true_comp φL _ hφLrep hsndrep
  have hLrep : IsRepresentableWith (fun _ _ _ => True)
      (twoFibreProductLift p t f g θ) :=
    isRepresentableWith_of_iso (twoFibreProductLift_sndIso f FsP (𝟙 _)
      (twoFibreProductLift p t f g θ) eφ) hcomp
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff _).mp hLrep).2.2 T' t'
  exact space_rep_local_alg (twoFibreProductLift p t f g θ) t' R

end HodgeAtoms.Stack
