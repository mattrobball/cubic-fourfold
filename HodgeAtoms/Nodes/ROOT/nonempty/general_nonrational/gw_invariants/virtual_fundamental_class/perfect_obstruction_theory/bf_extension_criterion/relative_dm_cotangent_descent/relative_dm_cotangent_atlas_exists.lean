module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option maxHeartbeats 1500000 in
/-- Above a smooth base chart and an étale source atlas one can choose a scheme atlas
which maps étale and surjectively to the base change of the source. -/
@[blueprint "relative_dm_cotangent_atlas_exists"]
theorem relativeDmCotangentAtlas_exists
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {U : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack U) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hvsurj : IsRepresentableWith (HoldsViaSome @Surjective) v) :
    ∃ (b : SmoothAtlas X.toSchPseudofunctor) (k : b.U ⟶ a.U) (l : b.U ⟶ U)
      (r : (schemeStack b.U).toSchPseudofunctor ⟶ (twoFibreProductStack f a.map).toSchPseudofunctor),
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map ≅ b.map) ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map ≅
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)) ∧
      Nonempty (HodgeAtoms.Stack.ofPresheafHom (yoneda.map l) ≫ v ≅ b.map) ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
  classical
  have _ := hS
  open Opposite Limits TauCeti.AlgebraicGeometry.Spaces in
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have sub : ∀ (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
      (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩) (p q : M ⟶ N), p = q := by
    intro F b M N p q
    let M' : ULift.{u + 1} (Discrete (F.obj b)) := M
    let N' : ULift.{u + 1} (Discrete (F.obj b)) := N
    exact Subsingleton.elim (α := M'.down ⟶ N'.down) p q
  let isoEq : ∀ (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}, pt F (T := b.unop) M = pt F (T := b.unop) N → (M ≅ N) :=
    fun F b _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F b _ _ _ _, sub F b _ _ _ _⟩
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  -- Helper 1: Given two étale presentations of a presheaf `Y` with properties `P₁` and `P₂`
  -- stable under precomposition with étale surjective maps, their fibre product over `Y`
  -- gives a single étale presentation satisfying both `P₁` and `P₂`.
  have commonPresentation :
      ∀ {Y : SchemePresheaf.{u}} {T : Scheme.{u}} {q : Y ⟶ yoneda.obj T}
        {P₁ P₂ : MorphismProperty Scheme.{u}}
        (_hP₁ : ∀ {A B C : Scheme.{u}} (e : A ⟶ B) (g : B ⟶ C), Etale e → Surjective e → P₁ g → P₁ (e ≫ g))
        (_hP₂ : ∀ {A B C : Scheme.{u}} (e : A ⟶ B) (g : B ⟶ C), Etale e → Surjective e → P₂ g → P₂ (e ≫ g)),
        HoldsViaSome P₁ q → HoldsViaSome P₂ q →
        ∃ π : EtalePresentation Y, P₁ (yoneda.preimage (π.a ≫ q)) ∧ P₂ (yoneda.preimage (π.a ≫ q)) := by
    intro Y T q P₁ P₂ hP₁ hP₂ ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
    obtain ⟨W₀, p₂, p₁_pres, hpb⟩ := π₁.isEtaleAtlas.etale.1 π₂.a
    obtain ⟨p₁, hp₁⟩ := yoneda.map_surjective p₁_pres
    have hpb' : IsPullback (yoneda.map p₁) (yoneda.map p₂) π₁.a π₂.a := by
      simpa [hp₁] using hpb
    have hp₂_et : Etale p₂ := π₁.isEtaleAtlas.etale.2 π₂.a p₁_pres p₂ hpb
    have hp₂_surj : Surjective p₂ := π₁.isEtaleAtlas.surjective.2 π₂.a p₁_pres p₂ hpb
    have hp₁_et : Etale p₁ := π₂.isEtaleAtlas.etale.2 π₁.a (yoneda.map p₂) p₁ hpb'.flip
    have hp₁_surj : Surjective p₁ := π₂.isEtaleAtlas.surjective.2 π₁.a (yoneda.map p₂) p₁ hpb'.flip
    have hEt_comp : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition @Etale.{u}
    have hSurj_comp : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition @Surjective.{u}
    have hEt_p₂ : MorphismProperty.presheaf @Etale.{u} (yoneda.map p₂) :=
      MorphismProperty.relative_map_iff.2 hp₂_et
    have hSurj_p₂ : MorphismProperty.presheaf @Surjective.{u} (yoneda.map p₂) :=
      MorphismProperty.relative_map_iff.2 hp₂_surj
    let π : EtalePresentation Y :=
      { U := W₀
        a := yoneda.map p₂ ≫ π₂.a
        isEtaleAtlas :=
          ⟨hEt_comp.comp_mem _ _ hEt_p₂ π₂.isEtaleAtlas.etale,
           hSurj_comp.comp_mem _ _ hSurj_p₂ π₂.isEtaleAtlas.surjective⟩ }
    refine ⟨π, ?_, ?_⟩
    · have heq : yoneda.preimage (π.a ≫ q) = p₁ ≫ yoneda.preimage (π₁.a ≫ q) := by
        apply yoneda.map_injective
        simp only [π, Functor.map_comp, Functor.map_preimage, Category.assoc]
        rw [← hpb'.w_assoc]
      rw [heq]
      exact hP₁ p₁ _ hp₁_et hp₁_surj h₁
    · have heq : yoneda.preimage (π.a ≫ q) = p₂ ≫ yoneda.preimage (π₂.a ≫ q) := by
        apply yoneda.map_injective
        simp only [π, Functor.map_comp, Functor.map_preimage, Category.assoc]
      rw [heq]
      exact hP₂ p₂ _ hp₂_et hp₂_surj h₂
  -- Helper 2: Pulling back a representable morphism `a : h_W ⟶ Z` (with scheme base changes in `P₁` and `P₂`)
  -- along `ψ : Y ⟶ Z` where `Y` has an étale presentation `πY` yields an étale presentation of `pullback a ψ`
  -- whose composite to `T` via `pullback.snd a ψ ≫ q` factors as `p₂ ≫ yoneda.preimage (πY.a ≫ q)`
  -- with `p₂` satisfying `P₁` and `P₂`.
  have pullbackPresentation :
      ∀ {W T : Scheme.{u}} {Y Z : SchemePresheaf.{u}}
        (a : yoneda.obj W ⟶ Z) (ψ : Y ⟶ Z) (q : Y ⟶ yoneda.obj T)
        (πY : EtalePresentation Y)
        {P₁ P₂ : MorphismProperty Scheme.{u}}
        (_ha₁ : MorphismProperty.presheaf P₁ a) (_ha₂ : MorphismProperty.presheaf P₂ a),
        ∃ (πP : EtalePresentation (pullback a ψ)) (p₂ : πP.U ⟶ πY.U),
          P₁ p₂ ∧ P₂ p₂ ∧
          yoneda.preimage (πP.a ≫ pullback.snd a ψ ≫ q) = p₂ ≫ yoneda.preimage (πY.a ≫ q) := by
    intro W T Y Z a ψ q πY P₁ P₂ ha₁ ha₂
    obtain ⟨E, p₂, p₁_pres, hpb⟩ := ha₁.1 (πY.a ≫ ψ)
    have hp₂₁ : P₁ p₂ := ha₁.2 (πY.a ≫ ψ) p₁_pres p₂ hpb
    have hp₂₂ : P₂ p₂ := ha₂.2 (πY.a ≫ ψ) p₁_pres p₂ hpb
    let e₁ : yoneda.obj E ≅ pullback a (πY.a ≫ ψ) := hpb.isoPullback
    let e₂ : pullback a (πY.a ≫ ψ) ≅ pullback (pullback.snd a ψ) πY.a :=
      (pullbackLeftPullbackSndIso a ψ πY.a).symm
    let e : yoneda.obj E ≅ pullback (pullback.snd a ψ) πY.a := e₁ ≪≫ e₂
    let p_att : yoneda.obj E ⟶ pullback a ψ := e.hom ≫ pullback.fst (pullback.snd a ψ) πY.a
    let p_U : yoneda.obj E ⟶ yoneda.obj πY.U := e.hom ≫ pullback.snd (pullback.snd a ψ) πY.a
    have hpU : p_U = yoneda.map p₂ := by
      have hinv : e₂.hom ≫ pullback.snd (pullback.snd a ψ) πY.a = pullback.snd a (πY.a ≫ ψ) := by
        rw [← Iso.eq_inv_comp]
        exact (pullbackLeftPullbackSndIso_hom_snd a ψ πY.a).symm
      calc
        p_U = e₁.hom ≫ e₂.hom ≫ pullback.snd (pullback.snd a ψ) πY.a := by
          simp [p_U, e, Category.assoc]
        _ = e₁.hom ≫ pullback.snd a (πY.a ≫ ψ) := by rw [hinv]
        _ = yoneda.map p₂ := hpb.isoPullback_hom_snd
    have hpull : IsPullback p_att p_U (pullback.snd a ψ) πY.a :=
      IsPullback.of_iso_pullback
        ⟨by simpa [p_att, p_U, Category.assoc] using
          (pullback.condition (f := pullback.snd a ψ) (g := πY.a))⟩ e rfl rfl
    have hEt : EtaleAtlas p_att :=
      ⟨(MorphismProperty.relative_isStableUnderBaseChange (P := @Etale.{u}) (F := yoneda)).of_isPullback
          hpull.flip πY.isEtaleAtlas.etale,
       (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective.{u}) (F := yoneda)).of_isPullback
          hpull.flip πY.isEtaleAtlas.surjective⟩
    refine ⟨⟨E, p_att, hEt⟩, p₂, hp₂₁, hp₂₂, ?_⟩
    apply yoneda.map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    calc
      p_att ≫ pullback.snd a ψ ≫ q = (p_att ≫ pullback.snd a ψ) ≫ q := by rw [← Category.assoc]
      _ = (p_U ≫ πY.a) ≫ q := by rw [hpull.w]
      _ = yoneda.map p₂ ≫ πY.a ≫ q := by rw [hpU, Category.assoc]
  -- Step 1: Build `R : SpaceRep a.map (v.vcomp f)` and common étale presentation `π` of `R.space`
  -- giving `W := π.U`, `l : W ⟶ U` (Smooth and Surjective), `k : W ⟶ a.U`.
  obtain ⟨R, hR_smooth⟩ := a.isSmooth.2.2 U (v.vcomp f)
  obtain ⟨R', hR'_surj⟩ := a.isSurjective.2.2 U (v.vcomp f)
  have hR_surj : HoldsViaSome @Surjective R.toBase :=
    (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R R').2 hR'_surj
  obtain ⟨π, hl_smooth, hl_surj⟩ := commonPresentation
    (fun e g he _ hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Smooth e g inferInstance inferInstance)
    (fun e g _ he hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Surjective e g inferInstance inferInstance)
    hR_smooth hR_surj
  let W : Scheme.{u} := π.U
  let l : W ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
  let k : W ⟶ a.U := yoneda.preimage (π.a ≫ R.toSource)
  have hl_map : yoneda.map l = π.a ≫ R.toBase := yoneda.map_preimage _
  have hk_map : yoneda.map k = π.a ≫ R.toSource := yoneda.map_preimage _
  -- Step 2: Build `b : SmoothAtlas X.toSchPseudofunctor` with `b.U = W`, `b.map = ofPresheafMap (yoneda.map l) ≫ v`.
  let mL : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map l)
  let bMap : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor := mL ≫ v
  have hbSmoothAndSurj :
      IsRepresentableWith (HoldsViaSome @Smooth) bMap ∧
      IsRepresentableWith (HoldsViaSome @Surjective) bMap := by
    have hrep : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor),
        ∃ RP : SpaceRep bMap t,
          HoldsViaSome @Smooth RP.toBase ∧ HoldsViaSome @Surjective RP.toBase := by
      intro T t
      obtain ⟨Q, hQ_et⟩ := hv.2.2 T t
      obtain ⟨Q', hQ'_surj⟩ := hvsurj.2.2 T t
      have hQ_surj : HoldsViaSome @Surjective Q.toBase :=
        (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) Q Q').2 hQ'_surj
      obtain ⟨πQ, hq_et, hq_surj⟩ := commonPresentation
        (fun e g he _ hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Etale e g inferInstance inferInstance)
        (fun e g _ he hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Surjective e g inferInstance inferInstance)
        hQ_et hQ_surj
      let P : SchemePresheaf.{u} := pullback (yoneda.map l) Q.toSource
      have hP_alg : IsAlgebraicSpace P :=
        isAlgebraicSpace_pullback (yoneda.map l) Q.toSource
          (IsAlgebraicSpace.yoneda_obj W) Q.isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj U)
      let p₁ : P ⟶ yoneda.obj W := pullback.fst (yoneda.map l) Q.toSource
      let p₂ : P ⟶ Q.space := pullback.snd (yoneda.map l) Q.toSource
      have hpb_app : ∀ (b : Scheme.{u}ᵒᵖ),
          IsPullback (p₁.app b) (p₂.app b) ((yoneda.map l).app b) (Q.toSource.app b) :=
        fun b => (IsPullback.of_hasPullback (yoneda.map l) Q.toSource).app b
      have hw_cond : ∀ (b : Scheme.{u}ᵒᵖ) (x : P.obj b),
          ((yoneda.map l).app b) (p₁.app b x) = Q.toSource.app b (p₂.app b x) := fun b x =>
        ConcreteCategory.congr_hom ((Types.isPullback_iff _ _ _ _).1 (hpb_app b)).1 x
      let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
          CategoricalPullback (bMap.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
        let objW (x : P.obj b) := mk (P := yoneda.obj W) (b := b) (p₁.app b x)
        let objQ (x : P.obj b) := (Q.equiv b).obj (mk (p₂.app b x))
        let uIso (x : P.obj b) :
            (mL.app ⟨b⟩).toFunctor.obj (objW x) ≅ (objQ x).fst :=
          isoEq (yoneda.obj U) b (M := (mL.app ⟨b⟩).toFunctor.obj (objW x)) (N := (objQ x).fst) (hw_cond b x)
        { obj := fun z =>
            let x := pt P (T := b.unop) z
            ⟨objW x, (objQ x).snd,
              (v.app ⟨b⟩).toFunctor.mapIso (uIso x) ≪≫ (objQ x).iso⟩
          map := fun {z z'} h => by
            rcases z with ⟨⟨x⟩⟩
            rcases z' with ⟨⟨x'⟩⟩
            cases hom_eq P h
            exact 𝟙 _
          map_id := fun z => by
            rcases z with ⟨⟨x⟩⟩
            rfl
          map_comp := fun {z₁ z₂ z₃} h₁ h₂ => by
            rcases z₁ with ⟨⟨x₁⟩⟩
            rcases z₂ with ⟨⟨x₂⟩⟩
            rcases z₃ with ⟨⟨x₃⟩⟩
            cases hom_eq P h₁
            cases hom_eq P h₂
            simp }
      have hE_equiv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := by
        intro b
        have := Q.isEquivalence b
        refine
          { faithful := ⟨fun _ => sub P b _ _ _ _⟩
            full := ⟨fun {z z'} k => ?_⟩
            essSurj := ⟨fun c => ?_⟩ }
        · have hx : p₁.app b (pt P (T := b.unop) z) = p₁.app b (pt P (T := b.unop) z') :=
            hom_eq (yoneda.obj W) k.fst
          let uIso_z : (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b (pt P (T := b.unop) z))) ≅
              ((Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z)))).fst :=
            isoEq (yoneda.obj U) b (M := (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b (pt P (T := b.unop) z))))
              (N := ((Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z)))).fst) (hw_cond b (pt P (T := b.unop) z))
          let uIso_z' : (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b (pt P (T := b.unop) z'))) ≅
              ((Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z')))).fst :=
            isoEq (yoneda.obj U) b (M := (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b (pt P (T := b.unop) z'))))
              (N := ((Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z')))).fst) (hw_cond b (pt P (T := b.unop) z'))
          let kQ : (Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z))) ⟶
              (Q.equiv b).obj (mk (p₂.app b (pt P (T := b.unop) z'))) :=
            { fst := uIso_z.inv ≫ (mL.app ⟨b⟩).toFunctor.map k.fst ≫ uIso_z'.hom
              snd := k.snd
              w := by
                have kw := k.w
                change (v.app ⟨b⟩).toFunctor.map ((mL.app ⟨b⟩).toFunctor.map k.fst) ≫
                    ((v.app ⟨b⟩).toFunctor.map uIso_z'.hom ≫ ((Q.equiv b).obj _).iso.hom) =
                    ((v.app ⟨b⟩).toFunctor.map uIso_z.hom ≫ ((Q.equiv b).obj _).iso.hom) ≫
                    (t.app ⟨b⟩).toFunctor.map k.snd at kw
                rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
                rw [← ((v.app ⟨b⟩).toFunctor.mapIso uIso_z).inv_hom_id_assoc
                  (((Q.equiv b).obj _).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map k.snd)]
                change (v.app ⟨b⟩).toFunctor.map uIso_z.inv ≫ _ =
                  (v.app ⟨b⟩).toFunctor.map uIso_z.inv ≫ _
                congr 1
                simpa [Category.assoc] using kw }
          have hq : p₂.app b (pt P (T := b.unop) z) = p₂.app b (pt P (T := b.unop) z') :=
            hom_eq Q.space ((Q.equiv b).preimage kQ)
          have hzz' : pt P (T := b.unop) z = pt P (T := b.unop) z' :=
            ((Types.isPullback_iff _ _ _ _).1 (hpb_app b)).2.1 _ _ ⟨hx, hq⟩
          refine ⟨homOfEq P hzz', ?_⟩
          apply CategoricalPullback.hom_ext
          · exact sub (yoneda.obj W) b _ _ _ _
          · exact sub (yoneda.obj T) b _ _ _ _
        · let cQ : CategoricalPullback (v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
            ⟨(mL.app ⟨b⟩).toFunctor.obj c.fst, c.snd, c.iso⟩
          let q0 : Q.space.obj b := pt Q.space (T := b.unop) ((Q.equiv b).asEquivalence.inverse.obj cQ)
          let iQ : (Q.equiv b).obj (mk q0) ≅ cQ := (Q.equiv b).asEquivalence.counitIso.app cQ
          have hcond : ((yoneda.map l).app b) (pt (yoneda.obj W) (T := b.unop) c.fst) = Q.toSource.app b q0 :=
            (hom_eq (yoneda.obj U) iQ.hom.fst).symm
          obtain ⟨x, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hpb_app b)).2.2
            (pt (yoneda.obj W) (T := b.unop) c.fst) q0 hcond
          let hq_iso : mk (p₂.app b x) ≅ mk q0 := isoEq Q.space b hx₂
          let hfst_iso : mk (P := yoneda.obj W) (b := b) (p₁.app b x) ≅ c.fst :=
            isoEq (yoneda.obj W) b (M := mk (p₁.app b x)) (N := c.fst) hx₁
          let hsnd_iso : ((Q.equiv b).obj (mk (p₂.app b x))).snd ≅ c.snd :=
            isoEq (yoneda.obj T) b (hom_eq (yoneda.obj T) (((Q.equiv b).map hq_iso.hom).snd ≫ iQ.hom.snd))
          refine ⟨mk x, ⟨CategoricalPullback.mkIso hfst_iso hsnd_iso ?_⟩⟩
          let uIso_x : (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x)) ≅ ((Q.equiv b).obj (mk (p₂.app b x))).fst :=
            isoEq (yoneda.obj U) b (M := (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x)))
              (N := ((Q.equiv b).obj (mk (p₂.app b x))).fst) (hw_cond b x)
          have hfst_eq :
              (mL.app ⟨b⟩).toFunctor.map hfst_iso.hom =
              uIso_x.hom ≫ ((Q.equiv b).map hq_iso.hom).fst ≫ iQ.hom.fst :=
            sub (yoneda.obj U) b _ _ _ _
          have hsnd_eq : hsnd_iso.hom = ((Q.equiv b).map hq_iso.hom).snd ≫ iQ.hom.snd :=
            sub (yoneda.obj T) b _ _ _ _
          change (v.app ⟨b⟩).toFunctor.map ((mL.app ⟨b⟩).toFunctor.map hfst_iso.hom) ≫ c.iso.hom =
            ((v.app ⟨b⟩).toFunctor.map uIso_x.hom ≫ ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom) ≫
            (t.app ⟨b⟩).toFunctor.map hsnd_iso.hom
          rw [hfst_eq, hsnd_eq]
          have hw1 := ((Q.equiv b).map hq_iso.hom).w
          have hw2 := iQ.hom.w
          change (v.app ⟨b⟩).toFunctor.map ((Q.equiv b).map hq_iso.hom).fst ≫
              ((Q.equiv b).obj (mk q0)).iso.hom =
            ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map ((Q.equiv b).map hq_iso.hom).snd at hw1
          change (v.app ⟨b⟩).toFunctor.map iQ.hom.fst ≫ c.iso.hom =
            ((Q.equiv b).obj (mk q0)).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map iQ.hom.snd at hw2
          simp only [Functor.map_comp, Category.assoc]
          erw [Category.assoc, Category.assoc, hw2, reassoc_of% hw1]
      have hE_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u.toLoc).toFunctor ⋙ E b' ≅
            E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bMap t u := by
        intro b b' u
        refine NatIso.ofComponents (fun z => ?_) (fun {z z'} h => by
          apply CategoricalPullback.hom_ext
          · exact sub (yoneda.obj W) b' _ _ _ _
          · exact sub (yoneda.obj T) b' _ _ _ _)
        let x := pt P (T := b.unop) z
        have hfst_nat : p₁.app b' (P.map u x) = u.unop ≫ p₁.app b x :=
          NatTrans.naturality_apply p₁ u x
        let qNat := (Q.naturality u).app (mk (p₂.app b x))
        have hq_nat : p₂.app b' (P.map u x) = Q.space.map u (p₂.app b x) :=
          NatTrans.naturality_apply p₂ u x
        let qIso : (Q.equiv b').obj (mk (p₂.app b' (P.map u x))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t u).obj ((Q.equiv b).obj (mk (p₂.app b x))) :=
          (Q.equiv b').mapIso (isoEq Q.space b' (M := mk (p₂.app b' (P.map u x)))
            (N := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q.space).map u.toLoc).toFunctor.obj (mk (p₂.app b x))) hq_nat) ≪≫ qNat
        let qSndIso : ((Q.equiv b').obj (mk (p₂.app b' (P.map u x)))).snd ≅
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t u).obj ((Q.equiv b).obj (mk (p₂.app b x)))).snd :=
          (CategoricalPullback.π₂ _ _).mapIso qIso
        let fIso : mk (P := yoneda.obj W) (b := b') (p₁.app b' (P.map u x)) ≅
            ((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mk (p₁.app b x)) :=
          isoEq (yoneda.obj W) b' (M := mk (p₁.app b' (P.map u x)))
            (N := ((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mk (p₁.app b x))) hfst_nat
        refine CategoricalPullback.mkIso fIso qSndIso ?_
        let uIso_x : (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x)) ≅ ((Q.equiv b).obj (mk (p₂.app b x))).fst :=
          isoEq (yoneda.obj U) b (M := (mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x)))
            (N := ((Q.equiv b).obj (mk (p₂.app b x))).fst) (hw_cond b x)
        let uIso_ux : (mL.app ⟨b'⟩).toFunctor.obj (mk (p₁.app b' (P.map u x))) ≅
            ((Q.equiv b').obj (mk (p₂.app b' (P.map u x)))).fst :=
          isoEq (yoneda.obj U) b' (M := (mL.app ⟨b'⟩).toFunctor.obj (mk (p₁.app b' (P.map u x))))
            (N := ((Q.equiv b').obj (mk (p₂.app b' (P.map u x)))).fst) (hw_cond b' (P.map u x))
        have h_pb_bMap := twoFibreProduct_map_obj_iso_hom.{u, u + 1} bMap t u ((E b).obj z)
        have h_pb_v := twoFibreProduct_map_obj_iso_hom.{u, u + 1} v t u ((Q.equiv b).obj (mk (p₂.app b x)))
        change (bMap.app ⟨b'⟩).toFunctor.map fIso.hom ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bMap t u).obj ((E b).obj z)).iso.hom =
          ((v.app ⟨b'⟩).toFunctor.map uIso_ux.hom ≫ ((Q.equiv b').obj (mk (p₂.app b' (P.map u x)))).iso.hom) ≫
            (t.app ⟨b'⟩).toFunctor.map qIso.hom.snd
        erw [h_pb_bMap]
        have hv_nat := (v.naturality u.toLoc).hom.toNatTrans.naturality uIso_x.hom
        have h_bMap_nat : (bMap.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x)) =
            (v.app ⟨b'⟩).toFunctor.map ((mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x))) ≫
              (v.naturality u.toLoc).hom.toNatTrans.app ((mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x))) := by
          change 𝟙 _ ≫ (v.app ⟨b'⟩).toFunctor.map ((mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x))) ≫
            𝟙 _ ≫ (v.naturality u.toLoc).hom.toNatTrans.app ((mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x))) ≫ 𝟙 _ = _
          simp
        have h_u_eq : (mL.app ⟨b'⟩).toFunctor.map fIso.hom ≫
              (mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x)) ≫
              ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map uIso_x.hom =
            uIso_ux.hom ≫ qIso.hom.fst :=
          sub (yoneda.obj U) b' _ _ _ _
        have hq_w := qIso.hom.w
        erw [h_pb_v] at hq_w
        change (v.app ⟨b'⟩).toFunctor.map ((mL.app ⟨b'⟩).toFunctor.map fIso.hom) ≫
          (bMap.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((v.app ⟨b⟩).toFunctor.map uIso_x.hom ≫ ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom) ≫
          (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).snd = _
        rw [h_bMap_nat]
        have hXcomp : (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((v.app ⟨b⟩).toFunctor.map uIso_x.hom ≫ ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom) =
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map uIso_x.hom) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom :=
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp _ _
        erw [hXcomp]
        have hv_nat' : (v.naturality u.toLoc).hom.toNatTrans.app ((mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x))) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map uIso_x.hom) =
            (v.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map uIso_x.hom) ≫
            (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).fst := hv_nat.symm
        have hmap : (v.app ⟨b'⟩).toFunctor.map ((mL.app ⟨b'⟩).toFunctor.map fIso.hom) ≫
            (v.app ⟨b'⟩).toFunctor.map ((mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x))) ≫
            (v.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map uIso_x.hom) =
            (v.app ⟨b'⟩).toFunctor.map uIso_ux.hom ≫ (v.app ⟨b'⟩).toFunctor.map qIso.hom.fst := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h_u_eq]
          exact (v.app ⟨b'⟩).toFunctor.map_comp _ _
        have hstep1 :
            (v.app ⟨b'⟩).toFunctor.map ((mL.app ⟨b'⟩).toFunctor.map fIso.hom) ≫
              ((v.app ⟨b'⟩).toFunctor.map ((mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x))) ≫
                (v.naturality u.toLoc).hom.toNatTrans.app ((mL.app ⟨b⟩).toFunctor.obj (mk (p₁.app b x)))) ≫
              ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map uIso_x.hom) ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).snd =
            ((v.app ⟨b'⟩).toFunctor.map uIso_ux.hom ≫ ((Q.equiv b').obj (mk (p₂.app b' (P.map u x)))).iso.hom) ≫
              (t.app ⟨b'⟩).toFunctor.map qIso.hom.snd := by
          simp only [Category.assoc]
          rw [reassoc_of% hv_nat']
          have h1 :
              (v.app ⟨b'⟩).toFunctor.map ((mL.app ⟨b'⟩).toFunctor.map fIso.hom) ≫
                (v.app ⟨b'⟩).toFunctor.map ((mL.naturality u.toLoc).hom.toNatTrans.app (mk (p₁.app b x))) ≫
                (v.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map uIso_x.hom) ≫
                (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).fst ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).snd =
              (v.app ⟨b'⟩).toFunctor.map uIso_ux.hom ≫
                ((v.app ⟨b'⟩).toFunctor.map qIso.hom.fst ≫
                  (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).fst ≫
                  (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).snd) := by
            have h1' := congrArg (· ≫ (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).fst ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (p₂.app b x))).iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (p₂.app b x))).snd) hmap
            dsimp only at h1'
            erw [Category.assoc, Category.assoc] at h1'
            exact h1'.trans (Category.assoc _ _ _)
          exact h1.trans (congrArg ((v.app ⟨b'⟩).toFunctor.map uIso_ux.hom ≫ ·) hq_w)
        exact hstep1
      let RP : SpaceRep bMap t :=
        { space := P
          isAlgebraicSpace := hP_alg
          equiv := E
          isEquivalence := hE_equiv
          naturality := hE_nat }
      have hRP_toBase : RP.toBase = p₂ ≫ Q.toBase := by
        ext b x
        rfl
      obtain ⟨πP, s₂, hs₂_sm, hs₂_su, hcomp⟩ := pullbackPresentation (yoneda.map l) Q.toSource Q.toBase πQ
        (MorphismProperty.relative_map_iff.2 hl_smooth) (MorphismProperty.relative_map_iff.2 hl_surj)
      refine ⟨RP, ⟨πP, ?_⟩, ⟨πP, ?_⟩⟩
      · rw [hRP_toBase, hcomp]
        have := hs₂_sm
        have := hq_et
        exact MorphismProperty.comp_mem @Smooth s₂ _ inferInstance inferInstance
      · rw [hRP_toBase, hcomp]
        have := hs₂_su
        have := hq_surj
        exact MorphismProperty.comp_mem @Surjective s₂ _ inferInstance inferInstance
    refine ⟨⟨fun T => isGroupoid (yoneda.obj W) T, X.isGroupoid, fun T t => ?_⟩,
            ⟨fun T => isGroupoid (yoneda.obj W) T, X.isGroupoid, fun T t => ?_⟩⟩
    · obtain ⟨RP, hsm, -⟩ := hrep T t; exact ⟨RP, hsm⟩
    · obtain ⟨RP, -, hsu⟩ := hrep T t; exact ⟨RP, hsu⟩
  let b : SmoothAtlas X.toSchPseudofunctor :=
    { U := W
      map := bMap
      isSmooth := hbSmoothAndSurj.1
      isSurjective := hbSmoothAndSurj.2 }
  -- Step 3: Construct `r : h_W ⟶ TauCeti.Stack.twoFiberProduct f a.map` and verify the 2-isos.
  let swapV : TauCeti.Stack.twoFiberProduct.{u + 1, u} a.map (v.vcomp f) ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map :=
    { app := fun b => Cat.Hom.ofFunctor
        { obj := fun c => ⟨(v.app b).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
          map := fun {c c'} h =>
            { fst := (v.app b).toFunctor.map h.snd
              snd := h.fst
              w := by
                have hw := h.w
                change (a.map.app b).toFunctor.map h.fst ≫ c'.iso.hom =
                  c.iso.hom ≫ (f.app b).toFunctor.map ((v.app b).toFunctor.map h.snd) at hw
                change (f.app b).toFunctor.map ((v.app b).toFunctor.map h.snd) ≫ c'.iso.inv =
                  c.iso.inv ≫ (a.map.app b).toFunctor.map h.fst
                exact (Iso.comp_inv_eq _).2 (by erw [Category.assoc, hw, Iso.inv_hom_id_assoc]; rfl) }
          map_id := fun c => by
            apply CategoricalPullback.hom_ext
            · exact (v.app b).toFunctor.map_id c.snd
            · rfl
          map_comp := fun {c₁ c₂ c₃} h₁ h₂ => by
            apply CategoricalPullback.hom_ext
            · exact (v.app b).toFunctor.map_comp h₁.snd h₂.snd
            · rfl }
      naturality := fun {b b'} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun c => CategoricalPullback.mkIso
          (Cat.Hom.toNatIso (v.naturality u) |>.app c.snd)
          (Iso.refl _)
          (by
            have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f a.map u.as
              ⟨(v.app b).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
            have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a.map (v.vcomp f) u.as c
            have hnat : ((v.vcomp f).naturality u).hom.toNatTrans.app c.snd =
                (f.app b').toFunctor.map ((v.naturality u).hom.toNatTrans.app c.snd) ≫
                  (f.naturality u).hom.toNatTrans.app ((v.app b).toFunctor.obj c.snd) := by
              change 𝟙 _ ≫ (f.app b').toFunctor.map ((v.naturality u).hom.toNatTrans.app c.snd) ≫
                𝟙 _ ≫ (f.naturality u).hom.toNatTrans.app ((v.app b).toFunctor.obj c.snd) ≫ 𝟙 _ = _
              simp
            have hinv : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u.as).obj c).iso).inv =
                ((v.vcomp f).naturality u).hom.toNatTrans.app c.snd ≫
                  (S.toSchPseudofunctor.map u).toFunctor.map c.iso.inv ≫
                  (a.map.naturality u).inv.toNatTrans.app c.fst := by
              apply (cancel_epi (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u.as).obj c).iso).hom).1
              rw [Iso.hom_inv_id]
              erw [h2]
              have h1' : ((v.vcomp f).naturality u).inv.toNatTrans.app c.snd ≫
                  ((v.vcomp f).naturality u).hom.toNatTrans.app c.snd = 𝟙 _ :=
                Cat.Hom.inv_hom_id_toNatTrans_app _ _
              have h2' : (a.map.naturality u).hom.toNatTrans.app c.fst ≫
                  (a.map.naturality u).inv.toNatTrans.app c.fst = 𝟙 _ :=
                Cat.Hom.hom_inv_id_toNatTrans_app _ _
              calc
                𝟙 _ = (a.map.naturality u).hom.toNatTrans.app c.fst ≫
                      (a.map.naturality u).inv.toNatTrans.app c.fst := h2'.symm
                _ = (a.map.naturality u).hom.toNatTrans.app c.fst ≫
                      ((S.toSchPseudofunctor.map u).toFunctor.map c.iso.hom ≫
                        (S.toSchPseudofunctor.map u).toFunctor.map c.iso.inv) ≫
                      (a.map.naturality u).inv.toNatTrans.app c.fst := by
                    erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                      CategoryTheory.Functor.map_id, Category.id_comp]
                _ = ((a.map.naturality u).hom.toNatTrans.app c.fst ≫
                      (S.toSchPseudofunctor.map u).toFunctor.map c.iso.hom ≫
                      ((v.vcomp f).naturality u).inv.toNatTrans.app c.snd) ≫
                    ((v.vcomp f).naturality u).hom.toNatTrans.app c.snd ≫
                      (S.toSchPseudofunctor.map u).toFunctor.map c.iso.inv ≫
                      (a.map.naturality u).inv.toNatTrans.app c.fst := by
                    simp only [Category.assoc]
                    rw [reassoc_of% h1']
            change (f.app b').toFunctor.map ((v.naturality u).hom.toNatTrans.app c.snd) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a.map u.as).obj
                  ⟨(v.app b).toFunctor.obj c.snd, c.fst, c.iso.symm⟩).iso.hom =
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u.as).obj c).iso).inv ≫
                (a.map.app b').toFunctor.map (𝟙 _)
            erw [h1, hinv, hnat, (a.map.app b').toFunctor.map_id, Category.comp_id, Category.assoc]
            rfl))
        (fun {c c'} h => by
          apply CategoricalPullback.hom_ext
          · exact (v.naturality u).hom.toNatTrans.naturality h.snd
          · exact sub (yoneda.obj a.U) b'.as _ _ _ _))
      naturality_naturality := fun {a₀ b₀ u₁ u₂} η => by
        obtain rfl : u₁ = u₂ := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext c
        apply CategoricalPullback.hom_ext
        · change (v.app b₀).toFunctor.map (𝟙 _) ≫ (v.naturality u₁).hom.toNatTrans.app c.snd =
            (v.naturality u₁).hom.toNatTrans.app c.snd ≫ 𝟙 _
          simp
        · exact sub (yoneda.obj a.U) b₀.as _ _ _ _
      naturality_id := fun b₀ => by
        ext c
        let iF := (twoFibreProductMapId.{u, u + 1} a.map (v.vcomp f) b₀.as).hom.app c
        let iG := (twoFibreProductMapId.{u, u + 1} f a.map b₀.as).hom.app
          ⟨(v.app b₀).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
        have hF := twoFibreProductMapId_app.{u, u + 1} a.map (v.vcomp f) b₀.as c
        have hG := twoFibreProductMapId_app.{u, u + 1} f a.map b₀.as
          ⟨(v.app b₀).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
        apply CategoricalPullback.hom_ext
        · change (v.naturality (𝟙 b₀)).hom.toNatTrans.app c.snd ≫ iG.fst =
            (v.app b₀).toFunctor.map iF.snd ≫ 𝟙 _ ≫ 𝟙 _
          have h := congrArg (fun m => m.toNatTrans.app c.snd) (v.naturality_id b₀)
          change (v.naturality (𝟙 b₀)).hom.toNatTrans.app c.snd ≫
              (X.toSchPseudofunctor.mapId b₀).hom.toNatTrans.app ((v.app b₀).toFunctor.obj c.snd) =
            (v.app b₀).toFunctor.map (((schemeStack U).toSchPseudofunctor.mapId b₀).hom.toNatTrans.app c.snd) ≫
              𝟙 _ ≫ 𝟙 _ at h
          rw [hG.1, hF.2.1]
          exact h
        · exact sub (yoneda.obj a.U) b₀.as _ _ _ _
      naturality_comp := fun {a₀ b₀ c₀} u₁ u₂ => by
        ext c
        let cF := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} a.map (v.vcomp f) u₁.as u₂.as (u₁.as ≫ u₂.as) rfl).hom.app c
        let cG := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f a.map u₁.as u₂.as (u₁.as ≫ u₂.as) rfl).hom.app
          ⟨(v.app a₀).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
        have hF := twoFibreProductMapComp_app.{u, u + 1} a.map (v.vcomp f) u₁.as u₂.as c
        have hG := twoFibreProductMapComp_app.{u, u + 1} f a.map u₁.as u₂.as
          ⟨(v.app a₀).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
        apply CategoricalPullback.hom_ext
        · let p := (v.naturality (u₁ ≫ u₂)).hom.toNatTrans.app c.snd
          let q := (v.naturality u₂).hom.toNatTrans.app (((schemeStack U).toSchPseudofunctor.map u₁).toFunctor.obj c.snd)
          let s := (X.toSchPseudofunctor.map u₂).toFunctor.map ((v.naturality u₁).hom.toNatTrans.app c.snd)
          change p ≫ cG.fst = (v.app c₀).toFunctor.map cF.snd ≫ 𝟙 _ ≫ q ≫ 𝟙 _ ≫ s ≫ 𝟙 _
          have h := congrArg (fun m => m.toNatTrans.app c.snd) (v.naturality_comp u₁ u₂)
          change p ≫ (X.toSchPseudofunctor.mapComp u₁ u₂).hom.toNatTrans.app ((v.app a₀).toFunctor.obj c.snd) =
            (v.app c₀).toFunctor.map (((schemeStack U).toSchPseudofunctor.mapComp u₁ u₂).hom.toNatTrans.app c.snd) ≫
              𝟙 _ ≫ q ≫ 𝟙 _ ≫ s ≫ 𝟙 _ at h
          rw [hG.1, hF.2.1]
          exact h
        · exact sub (yoneda.obj a.U) c₀.as _ _ _ _ }
  let mPi : (schemeStack W).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom π.a
  let r : (schemeStack W).toSchPseudofunctor ⟶ (twoFibreProductStack f a.map).toSchPseudofunctor :=
    mPi ≫ R.bicategoricalEquivalence.hom ≫ swapV
  have hfst : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map ≅ b.map) := by
    have hswapFst : swapV ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map (v.vcomp f) ≫ v :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b₀ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
        (fun {a₀ b₀} u => by
          ext c
          change 𝟙 _ ≫ (𝟙 _ ≫ (v.app b₀).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
              (v.naturality u).hom.toNatTrans.app c.snd ≫ 𝟙 _) =
            (𝟙 _ ≫ (v.naturality u).hom.toNatTrans.app c.snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
              (X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
          simp)
    have hbase : mPi ≫ R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map (v.vcomp f) ≅ mL := by
      let g : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) :=
        mPi ≫ R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map (v.vcomp f)
      have hhom : homOfStrongTrans g = yoneda.map l := by
        rw [hl_map]
        ext b₀ w
        rfl
      exact (mapNatTransHomOfStrongTransIso g).symm.trans
        (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hhom))
    refine ⟨?_⟩
    calc
      r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map
        ≅ mPi ≫ R.bicategoricalEquivalence.hom ≫ (swapV ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map) :=
          (α_ _ _ _).trans (Bicategory.whiskerLeftIso mPi (α_ _ _ _))
      _ ≅ mPi ≫ R.bicategoricalEquivalence.hom ≫
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map (v.vcomp f) ≫ v) :=
          Bicategory.whiskerLeftIso mPi (Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom hswapFst)
      _ ≅ (mPi ≫ R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map (v.vcomp f)) ≫ v :=
          (Bicategory.whiskerLeftIso mPi (α_ _ _ _).symm).trans (α_ _ _ _).symm
      _ ≅ mL ≫ v := Bicategory.whiskerRightIso hbase v
  have hsnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)) := by
    let g : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.U) :=
      r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map
    have hhom : homOfStrongTrans g = yoneda.map k := by
      rw [hk_map]
      ext b₀ w
      rfl
    exact ⟨(mapNatTransHomOfStrongTransIso g).symm.trans
      (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hhom))⟩
  have hret_surj :
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
    have hrep : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans (twoFibreProductStack f a.map).toSchPseudofunctor),
        ∃ RM : SpaceRep r t,
          HoldsViaSome @Etale RM.toBase ∧ HoldsViaSome @Surjective RM.toBase := by
      intro T t
      let t₁ : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
        t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map
      obtain ⟨Q, hQ_et⟩ := hv.2.2 T t₁
      obtain ⟨Q', hQ'_surj⟩ := hvsurj.2.2 T t₁
      have hQ_surj : HoldsViaSome @Surjective Q.toBase :=
        (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) Q Q').2 hQ'_surj
      obtain ⟨πQ, hq_et, hq_surj⟩ := commonPresentation
        (fun e g he _ hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Etale e g inferInstance inferInstance)
        (fun e g _ he hg => by have := he; have := hg; exact MorphismProperty.comp_mem @Surjective e g inferInstance inferInstance)
        hQ_et hQ_surj
      let toR_obj (b : Scheme.{u}ᵒᵖ) (q : Q.space.obj b) :
          CategoricalPullback (a.map.app ⟨b⟩).toFunctor ((v.vcomp f).app ⟨b⟩).toFunctor :=
        let objQ := (Q.equiv b).obj (mk q)
        let tObj : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.map.app ⟨b⟩).toFunctor :=
          (t.app ⟨b⟩).toFunctor.obj objQ.snd
        ⟨tObj.snd, objQ.fst, tObj.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso objQ.iso.symm⟩
      let ψ : Q.space ⟶ R.space :=
        { app := fun b => TypeCat.ofHom fun q =>
            have := R.isEquivalence b
            pt R.space (T := b.unop) ((R.equiv b).asEquivalence.inverse.obj (toR_obj b q))
          naturality := fun {b b'} u => by
            ext q
            have := R.isEquivalence b
            have := R.isEquivalence b'
            let objQ := (Q.equiv b).obj (mk q)
            let objQ' := (Q.equiv b').obj (mk (Q.space.map u q))
            let tObj : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.map.app ⟨b⟩).toFunctor :=
              (t.app ⟨b⟩).toFunctor.obj objQ.snd
            let tObj' : CategoricalPullback (f.app ⟨b'⟩).toFunctor (a.map.app ⟨b'⟩).toFunctor :=
              (t.app ⟨b'⟩).toFunctor.obj objQ'.snd
            let qNat : objQ' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t₁ u).obj objQ := (Q.naturality u).app (mk q)
            let qSndIso : objQ'.snd ≅ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj objQ.snd :=
              (CategoricalPullback.π₂ _ _).mapIso qNat
            let qFstIso : objQ'.fst ≅ ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj objQ.fst :=
              (CategoricalPullback.π₁ _ _).mapIso qNat
            let tNat : tObj' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a.map u).obj tObj :=
              (t.app ⟨b'⟩).toFunctor.mapIso qSndIso ≪≫ (Cat.Hom.toNatIso (t.naturality u.toLoc) |>.app objQ.snd)
            let tSndIso : tObj'.snd ≅ ((schemeStack a.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj tObj.snd :=
              (CategoricalPullback.π₂ _ _).mapIso tNat
            have toR_nat : toR_obj b' (Q.space.map u q) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u).obj (toR_obj b q) := by
              refine CategoricalPullback.mkIso tSndIso qFstIso ?_
              have hpb_vf := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a.map (v.vcomp f) u (toR_obj b q)
              have hpb_fa := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f a.map u tObj
              have hpb_vt := twoFibreProduct_map_obj_iso_hom.{u, u + 1} v t₁ u objQ
              have ht_w := tNat.hom.w
              erw [hpb_fa] at ht_w
              have hq_w := qNat.hom.w
              erw [hpb_vt] at hq_w
              have ht1_nat_hom : (t₁.naturality u.toLoc).hom.toNatTrans.app objQ.snd =
                  ((t.naturality u.toLoc).hom.toNatTrans.app objQ.snd).fst := by
                change 𝟙 _ ≫ ((t.naturality u.toLoc).hom.toNatTrans.app objQ.snd).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
                simp
              have ht_fst : tNat.hom.fst =
                  (t₁.app ⟨b'⟩).toFunctor.map qNat.hom.snd ≫ (t₁.naturality u.toLoc).hom.toNatTrans.app objQ.snd := by
                change ((t.app ⟨b'⟩).toFunctor.map qNat.hom.snd).fst ≫
                    ((t.naturality u.toLoc).hom.toNatTrans.app objQ.snd).fst = _
                rw [ht1_nat_hom]; rfl
              have hvf_inv : ((v.vcomp f).naturality u.toLoc).inv.toNatTrans.app objQ.fst =
                  (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                    (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst) := by
                apply (cancel_epi (((v.vcomp f).naturality u.toLoc).hom.toNatTrans.app objQ.fst)).1
                have hvf_hom : ((v.vcomp f).naturality u.toLoc).hom.toNatTrans.app objQ.fst =
                    (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app objQ.fst) ≫
                      (f.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) := by
                  change 𝟙 _ ≫ (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app objQ.fst) ≫
                    𝟙 _ ≫ (f.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫ 𝟙 _ = _
                  simp
                have h1 : ((v.vcomp f).naturality u.toLoc).hom.toNatTrans.app objQ.fst ≫
                    ((v.vcomp f).naturality u.toLoc).inv.toNatTrans.app objQ.fst = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app _ _
                have hf_hi : (f.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                    (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app _ _
                have hv_hi : (v.naturality u.toLoc).hom.toNatTrans.app objQ.fst ≫
                    (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app _ _
                rw [h1]
                erw [hvf_hom, Category.assoc, reassoc_of% hf_hi, ← CategoryTheory.Functor.map_comp, hv_hi,
                  CategoryTheory.Functor.map_id]
                rfl
              have hstep_t : (a.map.app ⟨b'⟩).toFunctor.map tNat.hom.snd ≫
                    (a.map.naturality u.toLoc).hom.toNatTrans.app tObj.snd ≫
                    (S.toSchPseudofunctor.map u.toLoc).toFunctor.map tObj.iso.inv =
                  tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map tNat.hom.fst ≫
                    (f.naturality u.toLoc).hom.toNatTrans.app tObj.fst := by
                have ha_ih : (a.map.naturality u.toLoc).inv.toNatTrans.app tObj.snd ≫
                    (a.map.naturality u.toLoc).hom.toNatTrans.app tObj.snd = 𝟙 _ :=
                  Cat.Hom.inv_hom_id_toNatTrans_app _ _
                apply (cancel_epi tObj'.iso.hom).1
                rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← ht_w]
                erw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% ha_ih,
                  ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.comp_id]
              have hstep_q : tNat.hom.fst ≫
                    (X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv ≫
                    (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst =
                  objQ'.iso.inv ≫ (v.app ⟨b'⟩).toFunctor.map qNat.hom.fst := by
                have ht1_ih : (t₁.naturality u.toLoc).inv.toNatTrans.app objQ.snd ≫
                    (t₁.naturality u.toLoc).hom.toNatTrans.app objQ.snd = 𝟙 _ :=
                  Cat.Hom.inv_hom_id_toNatTrans_app _ _
                have hv_hi : (v.naturality u.toLoc).hom.toNatTrans.app objQ.fst ≫
                    (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app _ _
                apply (cancel_epi objQ'.iso.hom).1
                erw [Iso.hom_inv_id_assoc, ht_fst]
                have hq1 : objQ'.iso.hom ≫
                    ((t₁.app ⟨b'⟩).toFunctor.map qNat.hom.snd ≫
                      (t₁.naturality u.toLoc).hom.toNatTrans.app objQ.snd) =
                    (v.app ⟨b'⟩).toFunctor.map qNat.hom.fst ≫
                      (v.naturality u.toLoc).hom.toNatTrans.app objQ.fst ≫
                      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.hom := by
                  have h := congrArg (· ≫ (t₁.naturality u.toLoc).hom.toNatTrans.app objQ.snd) hq_w.symm
                  refine (Category.assoc _ _ _).symm.trans (h.trans ?_)
                  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                      ((Category.assoc _ _ _).trans (by rw [ht1_ih]; exact Category.comp_id _)))))
                erw [← Category.assoc, hq1, Category.assoc, Category.assoc,
                  ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.id_comp, hv_hi, Category.comp_id]
              have hf_nat_iso : (f.naturality u.toLoc).hom.toNatTrans.app tObj.fst ≫
                    (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv) ≫
                    (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) =
                  (f.app ⟨b'⟩).toFunctor.map ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv) := by
                have hf_nat := (f.naturality u.toLoc).hom.toNatTrans.naturality objQ.iso.inv
                have hf_hi : (f.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                    (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app _ _
                erw [← Category.assoc, ← hf_nat, Category.assoc, hf_hi, Category.comp_id]
                rfl
              change (a.map.app ⟨b'⟩).toFunctor.map tNat.hom.snd ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u).obj (toR_obj b q)).iso.hom =
                (tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map objQ'.iso.inv) ≫
                  (f.app ⟨b'⟩).toFunctor.map ((v.app ⟨b'⟩).toFunctor.map qNat.hom.fst)
              erw [hpb_vf]
              have hScomp : (S.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    (tObj.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map objQ.iso.inv) =
                  (S.toSchPseudofunctor.map u.toLoc).toFunctor.map tObj.iso.inv ≫
                    (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv) :=
                (S.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp _ _
              erw [hScomp, hvf_inv]
              have h_alg :
                  (a.map.app ⟨b'⟩).toFunctor.map tNat.hom.snd ≫
                    (a.map.naturality u.toLoc).hom.toNatTrans.app tObj.snd ≫
                    ((S.toSchPseudofunctor.map u.toLoc).toFunctor.map tObj.iso.inv ≫
                      (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv)) ≫
                    ((f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                      (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst)) =
                  (tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map objQ'.iso.inv) ≫
                    (f.app ⟨b'⟩).toFunctor.map ((v.app ⟨b'⟩).toFunctor.map qNat.hom.fst) := by
                have hs1 :
                    (a.map.app ⟨b'⟩).toFunctor.map tNat.hom.snd ≫
                      (a.map.naturality u.toLoc).hom.toNatTrans.app tObj.snd ≫
                      ((S.toSchPseudofunctor.map u.toLoc).toFunctor.map tObj.iso.inv ≫
                        (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv)) ≫
                      ((f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                        (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst)) =
                    tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map tNat.hom.fst ≫
                      ((f.naturality u.toLoc).hom.toNatTrans.app tObj.fst ≫
                        (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv) ≫
                        (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst)) ≫
                      (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst) := by
                  have h := congrArg (· ≫
                    (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv) ≫
                    (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst) ≫
                    (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst)) hstep_t
                  repeat erw [Category.assoc] at h
                  repeat erw [Category.assoc]
                  exact h
                have hs2 :
                    tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map tNat.hom.fst ≫
                      ((f.naturality u.toLoc).hom.toNatTrans.app tObj.fst ≫
                        (S.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map objQ.iso.inv) ≫
                        (f.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj objQ.fst)) ≫
                      (f.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst) =
                    tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map
                      (tNat.hom.fst ≫ (X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv ≫
                        (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst) := by
                  have hm1 := (f.app ⟨b'⟩).toFunctor.map_comp tNat.hom.fst
                    ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv ≫
                      (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst)
                  have hm2 := (f.app ⟨b'⟩).toFunctor.map_comp
                    ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv)
                    ((v.naturality u.toLoc).inv.toNatTrans.app objQ.fst)
                  erw [hf_nat_iso, hm1, hm2]
                  rfl
                have hs3 :
                    tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map
                      (tNat.hom.fst ≫ (X.toSchPseudofunctor.map u.toLoc).toFunctor.map objQ.iso.inv ≫
                        (v.naturality u.toLoc).inv.toNatTrans.app objQ.fst) =
                    (tObj'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map objQ'.iso.inv) ≫
                      (f.app ⟨b'⟩).toFunctor.map ((v.app ⟨b'⟩).toFunctor.map qNat.hom.fst) := by
                  erw [hstep_q, (f.app ⟨b'⟩).toFunctor.map_comp, Category.assoc]
                  rfl
                exact hs1.trans (hs2.trans hs3)
              exact h_alg
            let isoR : (R.equiv b').obj (mk (pt R.space (T := b'.unop)
                ((R.equiv b').asEquivalence.inverse.obj (toR_obj b' (Q.space.map u q))))) ≅
                (R.equiv b').obj (mk (R.space.map u (pt R.space (T := b.unop)
                ((R.equiv b).asEquivalence.inverse.obj (toR_obj b q))))) :=
              (R.equiv b').asEquivalence.counitIso.app (toR_obj b' (Q.space.map u q)) ≪≫
                toR_nat ≪≫
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map (v.vcomp f) u).mapIso
                  ((R.equiv b).asEquivalence.counitIso.app (toR_obj b q)).symm ≪≫
                ((R.naturality u).app (mk (pt R.space (T := b.unop)
                  ((R.equiv b).asEquivalence.inverse.obj (toR_obj b q))))).symm
            exact hom_eq R.space ((R.equiv b').preimage isoR.hom) }
      let M : SchemePresheaf.{u} := pullback π.a ψ
      have hM_alg : IsAlgebraicSpace M :=
        isAlgebraicSpace_pullback π.a ψ
          (IsAlgebraicSpace.yoneda_obj W) Q.isAlgebraicSpace R.isAlgebraicSpace
      let m₁ : M ⟶ yoneda.obj W := pullback.fst π.a ψ
      let m₂ : M ⟶ Q.space := pullback.snd π.a ψ
      have hpbM_app : ∀ (b : Scheme.{u}ᵒᵖ),
          IsPullback (m₁.app b) (m₂.app b) (π.a.app b) (ψ.app b) :=
        fun b => (IsPullback.of_hasPullback π.a ψ).app b
      have hm_cond : ∀ (b : Scheme.{u}ᵒᵖ) (x : M.obj b),
          π.a.app b (m₁.app b x) = ψ.app b (m₂.app b x) := fun b x =>
        ConcreteCategory.congr_hom ((Types.isPullback_iff _ _ _ _).1 (hpbM_app b)).1 x
      -- Helper iso from `(R.equiv b).obj (mk (π.a.app b (m₁.app b x)))` to `toR_obj b (m₂.app b x)`
      let rIso (b : Scheme.{u}ᵒᵖ) (x : M.obj b) :
          (R.equiv b).obj (mk (π.a.app b (m₁.app b x))) ≅ toR_obj b (m₂.app b x) :=
        have := R.isEquivalence b
        (R.equiv b).mapIso (isoEq R.space b (hm_cond b x)) ≪≫
          (R.equiv b).asEquivalence.counitIso.app (toR_obj b (m₂.app b x))
      let rtIso (b : Scheme.{u}ᵒᵖ) (x : M.obj b) :
          (r.app ⟨b⟩).toFunctor.obj (mk (m₁.app b x)) ≅
            (t.app ⟨b⟩).toFunctor.obj ((Q.equiv b).obj (mk (m₂.app b x))).snd := by
        let objQ := (Q.equiv b).obj (mk (m₂.app b x))
        let tObj : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.map.app ⟨b⟩).toFunctor :=
          (t.app ⟨b⟩).toFunctor.obj objQ.snd
        let rObj := (R.equiv b).obj (mk (π.a.app b (m₁.app b x)))
        let eR := rIso b x
        refine CategoricalPullback.mkIso
          ((v.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso eR) ≪≫ objQ.iso)
          ((CategoricalPullback.π₁ _ _).mapIso eR) ?_
        have hw := eR.hom.w
        change (a.map.app ⟨b⟩).toFunctor.map eR.hom.fst ≫
            (tObj.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map objQ.iso.inv) =
          rObj.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd) at hw
        change (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd ≫ objQ.iso.hom) ≫
            tObj.iso.hom =
          rObj.iso.inv ≫ (a.map.app ⟨b⟩).toFunctor.map eR.hom.fst
        rw [CategoryTheory.Functor.map_comp]
        apply (cancel_epi rObj.iso.hom).1
        erw [Iso.hom_inv_id_assoc]
        calc
          rObj.iso.hom ≫ ((f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd) ≫
              (f.app ⟨b⟩).toFunctor.map objQ.iso.hom) ≫ tObj.iso.hom
            = (rObj.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd)) ≫
                (f.app ⟨b⟩).toFunctor.map objQ.iso.hom ≫ tObj.iso.hom := by
              erw [Category.assoc, Category.assoc]
          _ = ((a.map.app ⟨b⟩).toFunctor.map eR.hom.fst ≫
                (tObj.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map objQ.iso.inv)) ≫
                (f.app ⟨b⟩).toFunctor.map objQ.iso.hom ≫ tObj.iso.hom := by
              rw [← hw]
          _ = (a.map.app ⟨b⟩).toFunctor.map eR.hom.fst := by
              erw [Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
      let EM : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M).obj ⟨b⟩ ⥤
          CategoricalPullback (r.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
        { obj := fun z =>
            let x := pt M (T := b.unop) z
            ⟨mk (m₁.app b x), ((Q.equiv b).obj (mk (m₂.app b x))).snd, rtIso b x⟩
          map := fun {z z'} h => by
            rcases z with ⟨⟨x⟩⟩
            rcases z' with ⟨⟨x'⟩⟩
            cases hom_eq M h
            exact 𝟙 _
          map_id := fun z => by rcases z with ⟨⟨x⟩⟩; rfl
          map_comp := fun {z₁ z₂ z₃} h₁ h₂ => by
            rcases z₁ with ⟨⟨x₁⟩⟩; rcases z₂ with ⟨⟨x₂⟩⟩; rcases z₃ with ⟨⟨x₃⟩⟩
            cases hom_eq M h₁; cases hom_eq M h₂; simp }
      have hEM_equiv : ∀ b : Scheme.{u}ᵒᵖ, (EM b).IsEquivalence := by
        intro b
        have := Q.isEquivalence b
        have := R.isEquivalence b
        refine
          { faithful := ⟨fun _ => sub M b _ _ _ _⟩
            full := ⟨fun {z z'} k => ?_⟩
            essSurj := ⟨fun c => ?_⟩ }
        · let x := pt M (T := b.unop) z
          let x' := pt M (T := b.unop) z'
          have hw : m₁.app b x = m₁.app b x' := hom_eq (yoneda.obj W) k.fst
          let eR := rIso b x
          let eR' := rIso b x'
          let rMap : (R.equiv b).obj (mk (π.a.app b (m₁.app b x))) ⟶
              (R.equiv b).obj (mk (π.a.app b (m₁.app b x'))) :=
            (R.equiv b).map ((mPi.app ⟨b⟩).toFunctor.map k.fst)
          let kQ : (Q.equiv b).obj (mk (m₂.app b x)) ⟶ (Q.equiv b).obj (mk (m₂.app b x')) :=
            { fst := eR.inv.snd ≫ rMap.snd ≫ eR'.hom.snd
              snd := k.snd
              w := by
                have kw := congrArg (·.fst) k.w
                change (v.app ⟨b⟩).toFunctor.map rMap.snd ≫
                    ((v.app ⟨b⟩).toFunctor.map eR'.hom.snd ≫
                      ((Q.equiv b).obj (mk (m₂.app b x'))).iso.hom) =
                  ((v.app ⟨b⟩).toFunctor.map eR.hom.snd ≫
                    ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom) ≫
                    (t₁.app ⟨b⟩).toFunctor.map k.snd at kw
                rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
                  Category.assoc, Category.assoc]
                have hinv_eR : (v.app ⟨b⟩).toFunctor.map eR.inv.snd ≫
                    (v.app ⟨b⟩).toFunctor.map eR.hom.snd = 𝟙 _ := by
                  rw [← CategoryTheory.Functor.map_comp]
                  have : eR.inv.snd ≫ eR.hom.snd = 𝟙 _ := congrArg (·.snd) eR.inv_hom_id
                  rw [this, CategoryTheory.Functor.map_id]
                calc
                  _ = (v.app ⟨b⟩).toFunctor.map eR.inv.snd ≫
                        ((v.app ⟨b⟩).toFunctor.map rMap.snd ≫
                          ((v.app ⟨b⟩).toFunctor.map eR'.hom.snd ≫
                            ((Q.equiv b).obj (mk (m₂.app b x'))).iso.hom)) := rfl
                  _ = ((v.app ⟨b⟩).toFunctor.map eR.inv.snd ≫
                        (v.app ⟨b⟩).toFunctor.map eR.hom.snd) ≫
                        ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom ≫
                        (t₁.app ⟨b⟩).toFunctor.map k.snd := by
                    rw [kw, Category.assoc, Category.assoc]
                  _ = _ := by rw [hinv_eR, Category.id_comp] }
          have hq : m₂.app b x = m₂.app b x' := hom_eq Q.space ((Q.equiv b).preimage kQ)
          have hxx' : x = x' := ((Types.isPullback_iff _ _ _ _).1 (hpbM_app b)).2.1 _ _ ⟨hw, hq⟩
          refine ⟨homOfEq M hxx', ?_⟩
          apply CategoricalPullback.hom_ext
          · exact sub (yoneda.obj W) b _ _ _ _
          · exact sub (yoneda.obj T) b _ _ _ _
        · let w₀ := pt (yoneda.obj W) (T := b.unop) c.fst
          let rObj₀ := (R.equiv b).obj (mk (π.a.app b w₀))
          let cQ : CategoricalPullback (v.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor :=
            ⟨rObj₀.snd, c.snd, (CategoricalPullback.π₁ _ _).mapIso c.iso⟩
          let q₀ : Q.space.obj b := pt Q.space (T := b.unop) ((Q.equiv b).asEquivalence.inverse.obj cQ)
          let iQ : (Q.equiv b).obj (mk q₀) ≅ cQ := (Q.equiv b).asEquivalence.counitIso.app cQ
          let tObj_c : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.map.app ⟨b⟩).toFunctor :=
            (t.app ⟨b⟩).toFunctor.obj c.snd
          let tObj_q : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.map.app ⟨b⟩).toFunctor :=
            (t.app ⟨b⟩).toFunctor.obj ((Q.equiv b).obj (mk q₀)).snd
          let tIso_q : tObj_c ≅ tObj_q :=
            (t.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso iQ).symm
          have hisoR₀ : rObj₀ ≅ toR_obj b q₀ := by
            refine CategoricalPullback.mkIso
              ((CategoricalPullback.π₂ _ _).mapIso c.iso ≪≫ (CategoricalPullback.π₂ _ _).mapIso tIso_q)
              ((CategoricalPullback.π₁ _ _).mapIso iQ).symm ?_
            have hcw := c.iso.hom.w
            have htw := tIso_q.hom.w
            have hqw := iQ.inv.w
            change (f.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫ tObj_c.iso.hom =
              rObj₀.iso.inv ≫ (a.map.app ⟨b⟩).toFunctor.map c.iso.hom.snd at hcw
            change (f.app ⟨b⟩).toFunctor.map tIso_q.hom.fst ≫ tObj_q.iso.hom =
              tObj_c.iso.hom ≫ (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd at htw
            change (v.app ⟨b⟩).toFunctor.map iQ.inv.fst ≫ ((Q.equiv b).obj (mk q₀)).iso.hom =
              c.iso.hom.fst ≫ tIso_q.hom.fst at hqw
            change (a.map.app ⟨b⟩).toFunctor.map (c.iso.hom.snd ≫ tIso_q.hom.snd) ≫
                (tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv) =
              rObj₀.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map iQ.inv.fst)
            rw [CategoryTheory.Functor.map_comp]
            apply (cancel_epi rObj₀.iso.inv).1
            erw [Iso.inv_hom_id_assoc]
            have hs1 :
                rObj₀.iso.inv ≫ ((a.map.app ⟨b⟩).toFunctor.map c.iso.hom.snd ≫
                    (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd) ≫
                    tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv =
                (rObj₀.iso.inv ≫ (a.map.app ⟨b⟩).toFunctor.map c.iso.hom.snd) ≫
                    (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd ≫
                    tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv := by
              erw [Category.assoc, Category.assoc]
            have hs2 :
                (rObj₀.iso.inv ≫ (a.map.app ⟨b⟩).toFunctor.map c.iso.hom.snd) ≫
                    (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd ≫
                    tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv =
                (f.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫
                    (tObj_c.iso.hom ≫ (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd) ≫
                    tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv := by
              erw [← hcw]
              repeat erw [Category.assoc]
              rfl
            have hs3 :
                (f.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫
                    (tObj_c.iso.hom ≫ (a.map.app ⟨b⟩).toFunctor.map tIso_q.hom.snd) ≫
                    tObj_q.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv =
                (f.app ⟨b⟩).toFunctor.map (c.iso.hom.fst ≫ tIso_q.hom.fst) ≫
                    (tObj_q.iso.hom ≫ tObj_q.iso.inv) ≫
                    (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv := by
              erw [← htw, (f.app ⟨b⟩).toFunctor.map_comp]
              repeat erw [Category.assoc]
            have hs4 :
                (f.app ⟨b⟩).toFunctor.map (c.iso.hom.fst ≫ tIso_q.hom.fst) ≫
                    (tObj_q.iso.hom ≫ tObj_q.iso.inv) ≫
                    (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv =
                (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map iQ.inv.fst ≫
                    ((Q.equiv b).obj (mk q₀)).iso.hom) ≫
                    (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv := by
              erw [Iso.hom_inv_id, Category.id_comp, ← hqw]
              rfl
            have hs5 :
                (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map iQ.inv.fst ≫
                    ((Q.equiv b).obj (mk q₀)).iso.hom) ≫
                    (f.app ⟨b⟩).toFunctor.map ((Q.equiv b).obj (mk q₀)).iso.inv =
                (f.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map iQ.inv.fst) := by
              rw [CategoryTheory.Functor.map_comp, Category.assoc, ← CategoryTheory.Functor.map_comp,
                Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
            exact hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
          have hcond : π.a.app b w₀ = ψ.app b q₀ :=
            hom_eq R.space ((R.equiv b).preimage (hisoR₀.hom ≫
              ((R.equiv b).asEquivalence.counitIso.app (toR_obj b q₀)).inv))
          obtain ⟨x, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hpbM_app b)).2.2 w₀ q₀ hcond
          let hq_iso : mk (m₂.app b x) ≅ mk q₀ := isoEq Q.space b hx₂
          let hfst_iso : mk (P := yoneda.obj W) (b := b) (m₁.app b x) ≅ c.fst :=
            isoEq (yoneda.obj W) b (M := mk (m₁.app b x)) (N := c.fst) hx₁
          let hsnd_iso : ((Q.equiv b).obj (mk (m₂.app b x))).snd ≅ c.snd :=
            isoEq (yoneda.obj T) b (hom_eq (yoneda.obj T) (((Q.equiv b).map hq_iso.hom).snd ≫ iQ.hom.snd))
          refine ⟨mk x, ⟨CategoricalPullback.mkIso hfst_iso hsnd_iso ?_⟩⟩
          apply CategoricalPullback.hom_ext
          · -- First component in `X(b)`
            let eR := rIso b x
            let rMap_hom := ((R.equiv b).map ((mPi.app ⟨b⟩).toFunctor.map hfst_iso.hom)).snd
            have hfst_u : rMap_hom = eR.hom.snd ≫ ((Q.equiv b).map hq_iso.hom).fst ≫ iQ.hom.fst :=
              sub (yoneda.obj U) b _ _ _ _
            have hsnd_t : hsnd_iso.hom = ((Q.equiv b).map hq_iso.hom).snd ≫ iQ.hom.snd :=
              sub (yoneda.obj T) b _ _ _ _
            change (v.app ⟨b⟩).toFunctor.map rMap_hom ≫ c.iso.hom.fst =
              ((v.app ⟨b⟩).toFunctor.map eR.hom.snd ≫ ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom) ≫
              (t₁.app ⟨b⟩).toFunctor.map hsnd_iso.hom
            rw [hfst_u, hsnd_t]
            have hw1 := ((Q.equiv b).map hq_iso.hom).w
            have hw2 := iQ.hom.w
            change (v.app ⟨b⟩).toFunctor.map ((Q.equiv b).map hq_iso.hom).fst ≫
                ((Q.equiv b).obj (mk q₀)).iso.hom =
              ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom ≫
                (t₁.app ⟨b⟩).toFunctor.map ((Q.equiv b).map hq_iso.hom).snd at hw1
            change (v.app ⟨b⟩).toFunctor.map iQ.hom.fst ≫ c.iso.hom.fst =
              ((Q.equiv b).obj (mk q₀)).iso.hom ≫ (t₁.app ⟨b⟩).toFunctor.map iQ.hom.snd at hw2
            have hm1 := (v.app ⟨b⟩).toFunctor.map_comp eR.hom.snd
              (((Q.equiv b).map hq_iso.hom).fst ≫ iQ.hom.fst)
            have hm2 := (v.app ⟨b⟩).toFunctor.map_comp
              ((Q.equiv b).map hq_iso.hom).fst iQ.hom.fst
            erw [hm1, hm2, (t₁.app ⟨b⟩).toFunctor.map_comp, Category.assoc, Category.assoc,
              Category.assoc, hw2, reassoc_of% hw1]
            rfl
          · exact sub (yoneda.obj a.U) b _ _ _ _
      have hEM_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M).map u.toLoc).toFunctor ⋙ EM b' ≅
            EM b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r t u := by
        intro b b' u
        refine NatIso.ofComponents (fun z => ?_) (fun {z z'} h => by
          apply CategoricalPullback.hom_ext
          · exact sub (yoneda.obj W) b' _ _ _ _
          · exact sub (yoneda.obj T) b' _ _ _ _)
        let x := pt M (T := b.unop) z
        have hfst_nat : m₁.app b' (M.map u x) = u.unop ≫ m₁.app b x :=
          NatTrans.naturality_apply m₁ u x
        have hq_nat : m₂.app b' (M.map u x) = Q.space.map u (m₂.app b x) :=
          NatTrans.naturality_apply m₂ u x
        let qNat := (Q.naturality u).app (mk (m₂.app b x))
        let qIso : (Q.equiv b').obj (mk (m₂.app b' (M.map u x))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t₁ u).obj ((Q.equiv b).obj (mk (m₂.app b x))) :=
          (Q.equiv b').mapIso (isoEq Q.space b' (M := mk (m₂.app b' (M.map u x)))
            (N := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q.space).map u.toLoc).toFunctor.obj (mk (m₂.app b x))) hq_nat) ≪≫ qNat
        let qSndIso : ((Q.equiv b').obj (mk (m₂.app b' (M.map u x)))).snd ≅
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t₁ u).obj ((Q.equiv b).obj (mk (m₂.app b x)))).snd :=
          (CategoricalPullback.π₂ _ _).mapIso qIso
        let fIso : mk (P := yoneda.obj W) (b := b') (m₁.app b' (M.map u x)) ≅
            ((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mk (m₁.app b x)) :=
          isoEq (yoneda.obj W) b' (M := mk (m₁.app b' (M.map u x)))
            (N := ((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mk (m₁.app b x))) hfst_nat
        refine CategoricalPullback.mkIso fIso qSndIso ?_
        apply CategoricalPullback.hom_ext
        · -- First component in `X(b')`
          let rObj := (R.equiv b).obj (mk (π.a.app b (m₁.app b x)))
          let eR := rIso b x
          let eR' := rIso b' (M.map u x)
          have h_pb_rt := twoFibreProduct_map_obj_iso_hom.{u, u + 1} r t u ((EM b).obj z)
          have h_pb_v := twoFibreProduct_map_obj_iso_hom.{u, u + 1} v t₁ u ((Q.equiv b).obj (mk (m₂.app b x)))
          have hq_w := qIso.hom.w
          erw [h_pb_v] at hq_w
          let rNat_u : ((R.equiv b').obj (mk (π.a.app b' (u.unop ≫ m₁.app b x)))).snd ⟶
              ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj rObj.snd :=
            ((R.equiv b').map ((mPi.naturality u.toLoc).hom.toNatTrans.app (mk (m₁.app b x)))).snd ≫
              ((R.naturality u).hom.app (mk (π.a.app b (m₁.app b x)))).snd
          have hr_nat_fst : ((r.naturality u.toLoc).hom.toNatTrans.app (mk (m₁.app b x))).fst =
              (v.app ⟨b'⟩).toFunctor.map rNat_u ≫ (v.naturality u.toLoc).hom.toNatTrans.app rObj.snd := by
            change 𝟙 _ ≫ (v.app ⟨b'⟩).toFunctor.map
                ((R.equiv b').map ((mPi.naturality u.toLoc).hom.toNatTrans.app (mk (m₁.app b x)))).snd ≫
              𝟙 _ ≫ (𝟙 _ ≫ (v.app ⟨b'⟩).toFunctor.map
                ((R.naturality u).hom.app (mk (π.a.app b (m₁.app b x)))).snd ≫
              𝟙 _ ≫ (v.naturality u.toLoc).hom.toNatTrans.app rObj.snd ≫ 𝟙 _) ≫ 𝟙 _ = _
            erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
              Category.comp_id, Category.comp_id, (v.app ⟨b'⟩).toFunctor.map_comp, Category.assoc]
            rfl
          have ht1_nat_inv : ((t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd).fst =
              (t₁.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd := by
            apply (cancel_epi ((t₁.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd)).1
            have ht1_hom : (t₁.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd =
                ((t.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd).fst := by
              change 𝟙 _ ≫ ((t.naturality u.toLoc).hom.toNatTrans.app _).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
              simp
            have h1 : (t₁.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd ≫
                (t₁.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd = 𝟙 _ :=
              Cat.Hom.hom_inv_id_toNatTrans_app _ _
            have h2 : ((t.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd ≫
                (t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd).fst = 𝟙 _ :=
              congrArg (·.fst) (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc)
                ((Q.equiv b).obj (mk (m₂.app b x))).snd)
            erw [h1, ht1_hom]
            exact h2
          have hv_nat := (v.naturality u.toLoc).hom.toNatTrans.naturality eR.hom.snd
          have hv_nat' : (v.naturality u.toLoc).hom.toNatTrans.app rObj.snd ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd) =
              (v.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map eR.hom.snd) ≫
              (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).fst := hv_nat.symm
          let rMap_f := ((R.equiv b').map ((mPi.app ⟨b'⟩).toFunctor.map fIso.hom)).snd
          have h_u_eq : rMap_f ≫ rNat_u ≫
                ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map eR.hom.snd =
              eR'.hom.snd ≫ qIso.hom.fst :=
            sub (yoneda.obj U) b' _ _ _ _
          have hmap : (v.app ⟨b'⟩).toFunctor.map rMap_f ≫
              (v.app ⟨b'⟩).toFunctor.map rNat_u ≫
              (v.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map eR.hom.snd) =
              (v.app ⟨b'⟩).toFunctor.map eR'.hom.snd ≫ (v.app ⟨b'⟩).toFunctor.map qIso.hom.fst := by
            erw [← (v.app ⟨b'⟩).toFunctor.map_comp, ← (v.app ⟨b'⟩).toFunctor.map_comp, h_u_eq,
              (v.app ⟨b'⟩).toFunctor.map_comp]
            rfl
          have h_pb_rt_fst := congrArg (·.fst) h_pb_rt
          change ((r.app ⟨b'⟩).toFunctor.map fIso.hom).fst ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r t u).obj ((EM b).obj z)).iso.hom).fst =
            ((v.app ⟨b'⟩).toFunctor.map eR'.hom.snd ≫
              ((Q.equiv b').obj (mk (m₂.app b' (M.map u x)))).iso.hom) ≫
              (t₁.app ⟨b'⟩).toFunctor.map qIso.hom.snd
          erw [h_pb_rt_fst]
          change (v.app ⟨b'⟩).toFunctor.map rMap_f ≫
              ((r.naturality u.toLoc).hom.toNatTrans.app (mk (m₁.app b x))).fst ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((v.app ⟨b⟩).toFunctor.map eR.hom.snd ≫ ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom) ≫
              ((t.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd).fst = _
          rw [hr_nat_fst, ht1_nat_inv]
          have hXcomp : (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((v.app ⟨b⟩).toFunctor.map eR.hom.snd ≫ ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom) =
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd) ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom :=
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp _ _
          erw [hXcomp]
          have hstep_m :
              (v.app ⟨b'⟩).toFunctor.map rMap_f ≫
                ((v.app ⟨b'⟩).toFunctor.map rNat_u ≫ (v.naturality u.toLoc).hom.toNatTrans.app rObj.snd) ≫
                ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((v.app ⟨b⟩).toFunctor.map eR.hom.snd) ≫
                  (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom) ≫
                (t₁.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd =
              ((v.app ⟨b'⟩).toFunctor.map eR'.hom.snd ≫
                ((Q.equiv b').obj (mk (m₂.app b' (M.map u x)))).iso.hom) ≫
                (t₁.app ⟨b'⟩).toFunctor.map qIso.hom.snd := by
            simp only [Category.assoc]
            rw [reassoc_of% hv_nat']
            have h1' := congrArg (· ≫ (v.naturality u.toLoc).hom.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).fst ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Q.equiv b).obj (mk (m₂.app b x))).iso.hom ≫
                (t₁.naturality u.toLoc).inv.toNatTrans.app ((Q.equiv b).obj (mk (m₂.app b x))).snd) hmap
            dsimp only at h1'
            erw [Category.assoc, Category.assoc] at h1'
            exact (h1'.trans (Category.assoc _ _ _)).trans
              (congrArg ((v.app ⟨b'⟩).toFunctor.map eR'.hom.snd ≫ ·) hq_w)
          exact hstep_m
        · exact sub (yoneda.obj a.U) b' _ _ _ _
      let RM : SpaceRep r t :=
        { space := M
          isAlgebraicSpace := hM_alg
          equiv := EM
          isEquivalence := hEM_equiv
          naturality := hEM_nat }
      have hRM_toBase : RM.toBase = m₂ ≫ Q.toBase := by
        ext b x
        rfl
      obtain ⟨πM, s₂, hs₂_et, hs₂_su, hcomp⟩ := pullbackPresentation π.a ψ Q.toBase πQ
        π.isEtaleAtlas.etale π.isEtaleAtlas.surjective
      refine ⟨RM, ⟨πM, ?_⟩, ⟨πM, ?_⟩⟩
      · rw [hRM_toBase, hcomp]
        have := hs₂_et
        have := hq_et
        exact MorphismProperty.comp_mem @Etale s₂ _ inferInstance inferInstance
      · rw [hRM_toBase, hcomp]
        have := hs₂_su
        have := hq_surj
        exact MorphismProperty.comp_mem @Surjective s₂ _ inferInstance inferInstance
    refine ⟨⟨fun T => isGroupoid (yoneda.obj W) T, (twoFibreProductStack f a.map).isGroupoid,
              fun T t => ?_⟩,
            ⟨fun T => isGroupoid (yoneda.obj W) T, (twoFibreProductStack f a.map).isGroupoid,
              fun T t => ?_⟩⟩
    · obtain ⟨RM, het, -⟩ := hrep T t; exact ⟨RM, het⟩
    · obtain ⟨RM, -, hsu⟩ := hrep T t; exact ⟨RM, hsu⟩
  exact ⟨b, k, l, r, hfst, hsnd, ⟨Iso.refl _⟩, hret_surj.1, hret_surj.2⟩

end HodgeAtoms.Stack
