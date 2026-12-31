module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_fiberwise_transport
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma disc_hom_eq {B : Type u} {x y : ULift.{u + 1} (Discrete B)} (p q : x ⟶ y) : p = q :=
  Discrete.hom_eq

private lemma ofPresheaf_hom_eq {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (p q : x ⟶ y) : p = q :=
  Discrete.hom_eq

private lemma schemeStack_mor_eq {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y) : p = q :=
  Discrete.hom_eq

private lemma twoFiber_iso_hom {F₁ G₁ H₁ : SchPseudofunctor.{u}} (p : F₁.StrongTrans G₁)
    (q : H₁.StrongTrans G₁) {b₀ b₁ : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁)
    (x : CategoricalPullback (p.app ⟨b₀⟩).toFunctor (q.app ⟨b₀⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u).obj x).iso.hom =
      (p.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
        (G₁.map u.toLoc).toFunctor.map x.iso.hom ≫
          (q.naturality u.toLoc).inv.toNatTrans.app x.snd :=
  rfl

private theorem isAlgebraicSpace_of_pullback {P X : SchemePresheaf.{u}} (proj : P ⟶ X)
    (hX : IsAlgebraicSpace X)
    (hPB : ∀ (S : Scheme.{u}) (x : yoneda.obj S ⟶ X), IsAlgebraicSpace (pullback proj x)) :
    IsAlgebraicSpace P where
  isSheaf := by
    rw [isSheaf_iff_isSheaf_of_type]
    have hX_sh : Presieve.IsSheaf Scheme.fppfTopology X :=
      (isSheaf_iff_isSheaf_of_type _ _).mp hX.isSheaf
    intro S R hR s hs
    let sX : Presieve.FamilyOfElements X R.arrows := fun Y f hf => proj.app (op Y) (s f hf)
    have hsX : sX.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hgf => by
      dsimp only [sX]
      rw [← NatTrans.naturality_apply proj g₁.op, ← NatTrans.naturality_apply proj g₂.op,
        hs g₁ g₂ hf₁ hf₂ hgf]
    obtain ⟨x₀, hx₀, hx₀_uniq⟩ := hX_sh R hR sX hsX
    let x : yoneda.obj S ⟶ X := yonedaEquiv.symm x₀
    let Q : SchemePresheaf.{u} := pullback proj x
    let mkQHom : ∀ {Y : Scheme.{u}} (p : P.obj (op Y)) (f : Y ⟶ S),
        proj.app (op Y) p = x.app (op Y) f → (yoneda.obj Y ⟶ Q) := fun {Y} p f hpf =>
      pullback.lift (f := proj) (g := x) (yonedaEquiv.symm p) (yoneda.map f) (by
        apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
        exact hpf)
    let mkQ : ∀ {Y : Scheme.{u}} (p : P.obj (op Y)) (f : Y ⟶ S),
        proj.app (op Y) p = x.app (op Y) f → Q.obj (op Y) := fun {Y} p f hpf =>
      (mkQHom p f hpf).app (op Y) (𝟙 Y)
    have mkQ_fst : ∀ {Y : Scheme.{u}} (p : P.obj (op Y)) (f : Y ⟶ S)
        (hpf : proj.app (op Y) p = x.app (op Y) f),
        (pullback.fst proj x).app (op Y) (mkQ p f hpf) = p := fun {Y} p f hpf => by
      have h : mkQHom p f hpf ≫ pullback.fst proj x = yonedaEquiv.symm p :=
        pullback.lift_fst _ _ _
      have h' := congrArg (fun φ : yoneda.obj Y ⟶ P => φ.app (op Y) (𝟙 Y)) h
      simpa [mkQ, yonedaEquiv] using h'
    have mkQ_snd : ∀ {Y : Scheme.{u}} (p : P.obj (op Y)) (f : Y ⟶ S)
        (hpf : proj.app (op Y) p = x.app (op Y) f),
        (pullback.snd proj x).app (op Y) (mkQ p f hpf) = f := fun {Y} p f hpf => by
      have h : mkQHom p f hpf ≫ pullback.snd proj x = yoneda.map f :=
        pullback.lift_snd _ _ _
      have h' := congrArg (fun φ : yoneda.obj Y ⟶ yoneda.obj S => φ.app (op Y) (𝟙 Y)) h
      exact h'.trans (Category.id_comp f)
    have q_ext : ∀ {Y : Scheme.{u}} {q₁ q₂ : Q.obj (op Y)},
        (pullback.fst proj x).app (op Y) q₁ = (pullback.fst proj x).app (op Y) q₂ →
        (pullback.snd proj x).app (op Y) q₁ = (pullback.snd proj x).app (op Y) q₂ →
        q₁ = q₂ := fun {Y} {q₁ q₂} h1 h2 => by
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact h1
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact h2
    let sQ : Presieve.FamilyOfElements Q R.arrows := fun Y f hf =>
      mkQ (s f hf) f (hx₀ f hf).symm
    have hsQ : sQ.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hgf
      apply q_ext
      · exact (NatTrans.naturality_apply (pullback.fst proj x) g₁.op (sQ f₁ hf₁)).trans
          ((congrArg (P.map g₁.op) (mkQ_fst (s f₁ hf₁) f₁ (hx₀ f₁ hf₁).symm)).trans
            ((hs g₁ g₂ hf₁ hf₂ hgf).trans
              ((congrArg (P.map g₂.op) (mkQ_fst (s f₂ hf₂) f₂ (hx₀ f₂ hf₂).symm).symm).trans
                (NatTrans.naturality_apply (pullback.fst proj x) g₂.op (sQ f₂ hf₂)).symm)))
      · exact (NatTrans.naturality_apply (pullback.snd proj x) g₁.op (sQ f₁ hf₁)).trans
          ((congrArg ((yoneda.obj S).map g₁.op) (mkQ_snd (s f₁ hf₁) f₁ (hx₀ f₁ hf₁).symm)).trans
            (hgf.trans
              ((congrArg ((yoneda.obj S).map g₂.op) (mkQ_snd (s f₂ hf₂) f₂ (hx₀ f₂ hf₂).symm).symm).trans
                (NatTrans.naturality_apply (pullback.snd proj x) g₂.op (sQ f₂ hf₂)).symm)))
    have hQ_sh : Presieve.IsSheaf Scheme.fppfTopology Q :=
      (isSheaf_iff_isSheaf_of_type _ _).mp (hPB S x).isSheaf
    obtain ⟨q₀, hq₀, hq₀_uniq⟩ := hQ_sh R hR sQ hsQ
    refine ⟨(pullback.fst proj x).app (op S) q₀, ?_, ?_⟩
    · intro Y f hf
      exact (NatTrans.naturality_apply (pullback.fst proj x) f.op q₀).symm.trans
        ((congrArg ((pullback.fst proj x).app (op Y)) (hq₀ f hf)).trans
          (mkQ_fst (s f hf) f (hx₀ f hf).symm))
    · intro p₁ hp₁
      have hp₁X : proj.app (op S) p₁ = x₀ := by
        refine hx₀_uniq (proj.app (op S) p₁) fun Y f hf => ?_
        rw [← NatTrans.naturality_apply proj f.op p₁]
        exact congrArg (proj.app (op Y)) (hp₁ f hf)
      have hp₁_id : proj.app (op S) p₁ = x.app (op S) (𝟙 S) := by
        change proj.app (op S) p₁ = X.map (𝟙 S).op x₀
        rw [op_id, X.map_id]
        exact hp₁X
      let q₁ : Q.obj (op S) := mkQ p₁ (𝟙 S) hp₁_id
      have hq₁_amalg : sQ.IsAmalgamation q₁ := by
        intro Y f hf
        apply q_ext
        · exact (NatTrans.naturality_apply (pullback.fst proj x) f.op q₁).trans
            ((congrArg (P.map f.op) (mkQ_fst p₁ (𝟙 S) hp₁_id)).trans
              ((hp₁ f hf).trans (mkQ_fst (s f hf) f (hx₀ f hf).symm).symm))
        · exact (NatTrans.naturality_apply (pullback.snd proj x) f.op q₁).trans
            ((congrArg ((yoneda.obj S).map f.op) (mkQ_snd p₁ (𝟙 S) hp₁_id)).trans
              ((Category.comp_id f).trans (mkQ_snd (s f hf) f (hx₀ f hf).symm).symm))
      have hq_eq : q₁ = q₀ := hq₀_uniq q₁ hq₁_amalg
      exact (mkQ_fst p₁ (𝟙 S) hp₁_id).symm.trans
        (congrArg ((pullback.fst proj x).app (op S)) hq_eq)
  representableDiagonal := by
    rw [representableDiagonal_iff]
    intro S s S' s'
    have hX_rep : yoneda.relativelyRepresentable (s ≫ proj) :=
      hX.representableDiagonal.relativelyRepresentable (s ≫ proj)
    let W : Scheme.{u} := hX_rep.pullback (s' ≫ proj)
    let w₁ : W ⟶ S := hX_rep.fst' (s' ≫ proj)
    let w₂ : W ⟶ S' := hX_rep.snd (s' ≫ proj)
    have hsqW : IsPullback (yoneda.map w₁) (yoneda.map w₂) (s ≫ proj) (s' ≫ proj) := by
      simpa [w₁, w₂] using hX_rep.isPullback (s' ≫ proj)
    let xW : yoneda.obj W ⟶ X := yoneda.map w₁ ≫ s ≫ proj
    let QW : SchemePresheaf.{u} := pullback proj xW
    let u₁ : yoneda.obj W ⟶ QW := pullback.lift (yoneda.map w₁ ≫ s) (𝟙 (yoneda.obj W))
      (by simp [xW])
    let u₂ : yoneda.obj W ⟶ QW := pullback.lift (yoneda.map w₂ ≫ s') (𝟙 (yoneda.obj W))
      (by simp [xW, hsqW.w])
    have hQW_rep : yoneda.relativelyRepresentable u₁ :=
      (hPB W xW).representableDiagonal.relativelyRepresentable u₁
    let V : Scheme.{u} := hQW_rep.pullback u₂
    let v₁ : V ⟶ W := hQW_rep.fst' u₂
    let v₂ : V ⟶ W := hQW_rep.snd u₂
    have hsqV : IsPullback (yoneda.map v₁) (yoneda.map v₂) u₁ u₂ := by
      simpa [v₁, v₂] using hQW_rep.isPullback u₂
    have hv_eq : v₁ = v₂ := by
      apply yoneda.map_injective
      have h := congrArg (· ≫ pullback.snd proj xW) hsqV.w
      simp only [Category.assoc, u₁, u₂, pullback.lift_snd, Category.comp_id] at h
      exact h
    refine ⟨V, v₂ ≫ w₂, yoneda.map (v₁ ≫ w₁), ?_⟩
    have hw : yoneda.map (v₁ ≫ w₁) ≫ s = yoneda.map (v₂ ≫ w₂) ≫ s' := by
      have h := congrArg (· ≫ pullback.fst proj xW) hsqV.w
      simp only [Category.assoc, u₁, u₂, pullback.lift_fst] at h
      simpa only [yoneda.map_comp, Category.assoc] using h
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (yoneda.map (v₁ ≫ w₁)) (yoneda.map (v₂ ≫ w₂)) hw) fun c => ?_)
    have hX_eq : c.fst ≫ s ≫ proj = c.snd ≫ s' ≫ proj := by
      rw [← Category.assoc, c.condition, Category.assoc]
    let kW : c.pt ⟶ yoneda.obj W := hsqW.lift c.fst c.snd hX_eq
    have hkW1 : kW ≫ yoneda.map w₁ = c.fst := hsqW.lift_fst c.fst c.snd hX_eq
    have hkW2 : kW ≫ yoneda.map w₂ = c.snd := hsqW.lift_snd c.fst c.snd hX_eq
    have hQ_eq : kW ≫ u₁ = kW ≫ u₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          ← Category.assoc, hkW1, ← Category.assoc, hkW2]
        exact c.condition
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    let kV : c.pt ⟶ yoneda.obj V := hsqV.lift kW kW hQ_eq
    refine ⟨kV, ?_, ?_, ?_⟩
    · calc
        kV ≫ (PullbackCone.mk (yoneda.map (v₁ ≫ w₁)) (yoneda.map (v₂ ≫ w₂)) hw).fst
            = kV ≫ yoneda.map v₁ ≫ yoneda.map w₁ := congrArg (kV ≫ ·) (yoneda.map_comp v₁ w₁)
        _ = (kV ≫ yoneda.map v₁) ≫ yoneda.map w₁ := (Category.assoc _ _ _).symm
        _ = kW ≫ yoneda.map w₁ := congrArg (· ≫ yoneda.map w₁) (hsqV.lift_fst kW kW hQ_eq)
        _ = c.fst := hkW1
    · calc
        kV ≫ (PullbackCone.mk (yoneda.map (v₁ ≫ w₁)) (yoneda.map (v₂ ≫ w₂)) hw).snd
            = kV ≫ yoneda.map v₂ ≫ yoneda.map w₂ := congrArg (kV ≫ ·) (yoneda.map_comp v₂ w₂)
        _ = (kV ≫ yoneda.map v₂) ≫ yoneda.map w₂ := (Category.assoc _ _ _).symm
        _ = kW ≫ yoneda.map w₂ := congrArg (· ≫ yoneda.map w₂) (hsqV.lift_snd kW kW hQ_eq)
        _ = c.snd := hkW2
    · intro m hm1 hm2
      have hm1' : m ≫ yoneda.map v₁ ≫ yoneda.map w₁ = c.fst :=
        (congrArg (m ≫ ·) (yoneda.map_comp v₁ w₁).symm).trans hm1
      have hm2' : m ≫ yoneda.map v₂ ≫ yoneda.map w₂ = c.snd :=
        (congrArg (m ≫ ·) (yoneda.map_comp v₂ w₂).symm).trans hm2
      have hm_eqW : m ≫ yoneda.map v₁ = kW := by
        apply hsqW.hom_ext
        · exact ((Category.assoc _ _ _).trans hm1').trans hkW1.symm
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (fun v : V ⟶ W => m ≫ yoneda.map v ≫ yoneda.map w₂) hv_eq).trans hm2')).trans hkW2.symm
      apply hsqV.hom_ext
      · exact hm_eqW.trans (hsqV.lift_fst kW kW hQ_eq).symm
      · exact ((congrArg (fun v : V ⟶ W => m ≫ yoneda.map v) hv_eq.symm).trans hm_eqW).trans
          (hsqV.lift_snd kW kW hQ_eq).symm
  exists_etaleAtlas := by
    obtain ⟨U, π, hπ⟩ := hX.exists_etaleAtlas
    obtain ⟨W, πQ, hπQ⟩ := (hPB U π).exists_etaleAtlas
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Etale.{u})
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Surjective.{u})
    have hfst_et : MorphismProperty.presheaf @Etale.{u} (pullback.fst proj π) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback proj π).flip hπ.etale
    have hfst_surj : MorphismProperty.presheaf @Surjective.{u} (pullback.fst proj π) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback proj π).flip hπ.surjective
    refine ⟨W, πQ ≫ pullback.fst proj π,
      ⟨MorphismProperty.comp_mem _ _ _ hπQ.etale hfst_et,
       MorphismProperty.comp_mem _ _ _ hπQ.surjective hfst_surj⟩⟩

private abbrev twoFiberObj {X : SchemePresheaf.{u}} {A : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A) (b : Scheme.{u}ᵒᵖ) : Type u :=
  Σ (x : X.obj b) (g : b.unop ⟶ T),
    (f.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅ (a.app ⟨b⟩).toFunctor.obj ⟨⟨g⟩⟩

private def twoFiberObjToPB {X : SchemePresheaf.{u}} {A : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A) {b : Scheme.{u}ᵒᵖ}
    (s : twoFiberObj f a b) :
    CategoricalPullback (f.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
  ⟨⟨⟨s.1⟩⟩, ⟨⟨s.2.1⟩⟩, s.2.2⟩

private lemma twoFiberObj_eq_of_hom {X : SchemePresheaf.{u}} {A : SchPseudofunctor.{u}}
    {T : Scheme.{u}} (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A) {b : Scheme.{u}ᵒᵖ}
    {s₁ s₂ : twoFiberObj f a b}
    (φ : twoFiberObjToPB f a s₁ ⟶ twoFiberObjToPB f a s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨x₁, g₁, e₁⟩
  rcases s₂ with ⟨x₂, g₂, e₂⟩
  have hx : x₁ = x₂ := Pseudofunctor.ofPresheaf.eq_of_hom (P := X) φ.fst
  have hg : g₁ = g₂ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) φ.snd
  subst hx
  subst hg
  have hfst : φ.fst = 𝟙 _ := ofPresheaf_hom_eq _ _
  have hsnd : φ.snd = 𝟙 _ := schemeStack_mor_eq _ _
  have h1 : (f.app ⟨b⟩).toFunctor.map φ.fst = 𝟙 _ :=
    (congrArg (f.app ⟨b⟩).toFunctor.map hfst).trans ((f.app ⟨b⟩).toFunctor.map_id _)
  have h2 : (a.app ⟨b⟩).toFunctor.map φ.snd = 𝟙 _ :=
    (congrArg (a.app ⟨b⟩).toFunctor.map hsnd).trans ((a.app ⟨b⟩).toFunctor.map_id _)
  have hw' : e₂.hom = e₁.hom :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ e₂.hom) h1.symm).trans
      (φ.w.trans ((congrArg (e₁.hom ≫ ·) h2).trans (Category.comp_id _))))
  have he : e₁ = e₂ := Iso.ext hw'.symm
  subst he
  rfl

private noncomputable def twoFiberPresheaf {X : SchemePresheaf.{u}} {A : SchPseudofunctor.{u}}
    {T : Scheme.{u}} (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A) : SchemePresheaf.{u} where
  obj b := twoFiberObj f a b
  map u := TypeCat.ofHom fun s =>
    ⟨X.map u s.1, u.unop ≫ s.2.1,
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a u).obj (twoFiberObjToPB f a s)).iso⟩
  map_id b := by
    apply ConcreteCategory.hom_ext
    intro s
    let s1 : twoFiberObj f a b :=
      ⟨X.map (𝟙 b) s.1, (𝟙 b).unop ≫ s.2.1,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a (𝟙 b)).obj (twoFiberObjToPB f a s)).iso⟩
    exact twoFiberObj_eq_of_hom f a (s₁ := s1) (s₂ := s)
      ((Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f a).mapId ⟨b⟩)).hom.app
        (twoFiberObjToPB f a s))
  map_comp {b₁ b₂ b₃} u v := by
    apply ConcreteCategory.hom_ext
    intro s
    let sL : twoFiberObj f a b₃ :=
      ⟨X.map (u ≫ v) s.1, (u ≫ v).unop ≫ s.2.1,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a (u ≫ v)).obj (twoFiberObjToPB f a s)).iso⟩
    let sMid : twoFiberObj f a b₂ :=
      ⟨X.map u s.1, u.unop ≫ s.2.1,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a u).obj (twoFiberObjToPB f a s)).iso⟩
    let sR : twoFiberObj f a b₃ :=
      ⟨X.map v sMid.1, v.unop ≫ sMid.2.1,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a v).obj (twoFiberObjToPB f a sMid)).iso⟩
    exact twoFiberObj_eq_of_hom f a (s₁ := sL) (s₂ := sR)
      ((Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f a).mapComp u.toLoc v.toLoc)).hom.app
        (twoFiberObjToPB f a s))

private noncomputable def twoFiberPresheafProj {X : SchemePresheaf.{u}} {A : SchPseudofunctor.{u}}
    {T : Scheme.{u}} (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A) :
    twoFiberPresheaf f a ⟶ X where
  app _ := TypeCat.ofHom fun s => s.1
  naturality := fun {_ _} _ => rfl

private noncomputable def twoFiberPresheafPullbackIso {X : SchemePresheaf.{u}}
    {A : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A)
    {S : Scheme.{u}} (x : yoneda.obj S ⟶ X)
    (Rx : SpaceRep ((Pseudofunctor.ofPresheafMap.{u + 1} x).vcomp f) a) :
    pullback (twoFiberPresheafProj f a) x ≅ Rx.space := by
  let P := twoFiberPresheaf f a
  let proj := twoFiberPresheafProj f a
  let fx : (schemeStack S).toSchPseudofunctor.StrongTrans A :=
    (Pseudofunctor.ofPresheafMap.{u + 1} x).vcomp f
  let mkPB : ∀ (b : Scheme.{u}ᵒᵖ) (p : P.obj b) (k : b.unop ⟶ S),
      p.1 = x.app b k →
      CategoricalPullback (fx.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor := fun b p k hpk =>
    ⟨⟨⟨k⟩⟩, ⟨⟨p.2.1⟩⟩,
      (f.app ⟨b⟩).toFunctor.mapIso
        (Pseudofunctor.ofPresheaf.isoMk (P := X) (X := b)
          (M := ((Pseudofunctor.ofPresheafMap.{u + 1} x).app ⟨b⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.unop ⟶ S)) from ⟨⟨k⟩⟩))
          (N := ⟨⟨p.1⟩⟩) hpk.symm) ≪≫ p.2.2⟩
  let toPB : ∀ (b : Scheme.{u}ᵒᵖ) (q : (pullback proj x).obj b),
      CategoricalPullback (fx.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor := fun b q =>
    mkPB b ((pullback.fst proj x).app b q) ((pullback.snd proj x).app b q)
      (congrArg (fun ψ : pullback proj x ⟶ X => ψ.app b q) (pullback.condition (f := proj) (g := x)))
  let mkPB_iso_of_eq : ∀ {b : Scheme.{u}ᵒᵖ} {p₁ p₂ : P.obj b} {k₁ k₂ : b.unop ⟶ S}
      (h₁ : p₁.1 = x.app b k₁) (h₂ : p₂.1 = x.app b k₂),
      p₁ = p₂ → k₁ = k₂ → (mkPB b p₁ k₁ h₁ ≅ mkPB b p₂ k₂ h₂) := by
    intro b p₁ p₂ k₁ k₂ h₁ h₂ hp hk
    subst hp; subst hk; exact Iso.refl _
  have hnat_fx : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (k : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩),
      (fx.naturality u.toLoc).hom.toNatTrans.app k =
        (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
          (M := ⟨⟨x.app b' (u.unop ≫ Pseudofunctor.ofPresheaf.objEquiv b k)⟩⟩)
          (N := ⟨⟨X.map u (x.app b (Pseudofunctor.ofPresheaf.objEquiv b k))⟩⟩)
          (NatTrans.naturality_apply x u (Pseudofunctor.ofPresheaf.objEquiv b k))) ≫
        (f.naturality u.toLoc).hom.toNatTrans.app
          ⟨⟨x.app b (Pseudofunctor.ofPresheaf.objEquiv b k)⟩⟩ := by
    intro b b' u k
    have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (Pseudofunctor.ofPresheafMap.{u + 1} x) f u.toLoc k
    refine hc.trans ?_
    exact congrArg (· ≫ _) (congrArg (f.app ⟨b'⟩).toFunctor.map (ofPresheaf_hom_eq _ _))
  let toRx : pullback proj x ⟶ Rx.space :=
    { app := fun b => TypeCat.ofHom fun q =>
        have := Rx.isEquivalence b
        ((Rx.equiv b).asEquivalence.inverse.obj (toPB b q)).down.as
      naturality := fun {b b'} u => by
        ext q
        have := Rx.isEquivalence b
        have := Rx.isEquivalence b'
        let c := toPB b q
        let y := (Rx.equiv b).asEquivalence.inverse.obj c
        let c' := toPB b' ((pullback proj x).map u q)
        let y' := (Rx.equiv b').asEquivalence.inverse.obj c'
        have h1 : (Rx.equiv b').obj ⟨⟨Rx.space.map u y.down.as⟩⟩ ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj ((Rx.equiv b).obj y) :=
          (Rx.naturality u).app y
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj ((Rx.equiv b).obj y) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).mapIso
            ((Rx.equiv b).asEquivalence.counitIso.app c)
        have h3 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c ≅ c' := by
          let p := (pullback.fst proj x).app b q
          let k := (pullback.snd proj x).app b q
          have hpk : p.1 = x.app b k :=
            congrArg (fun ψ : pullback proj x ⟶ X => ψ.app b q)
              (pullback.condition (f := proj) (g := x))
          have hp_nat : (pullback.fst proj x).app b' ((pullback proj x).map u q) = P.map u p :=
            NatTrans.naturality_apply (pullback.fst proj x) u q
          have hk_nat : (pullback.snd proj x).app b' ((pullback proj x).map u q) = u.unop ≫ k :=
            NatTrans.naturality_apply (pullback.snd proj x) u q
          have hpk' : (P.map u p).1 = x.app b' (u.unop ≫ k) :=
            (congrArg (X.map u) hpk).trans (NatTrans.naturality_apply x u k).symm
          have hIsoEq : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c ≅
              mkPB b' (P.map u p) (u.unop ≫ k) hpk' := by
            refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
            have hLHS : (fx.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom ≫
                (mkPB b' (P.map u p) (u.unop ≫ k) hpk').iso.hom =
                (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
                  (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨X.map u p.1⟩⟩) hpk'.symm) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a u).obj (twoFiberObjToPB f a p)).iso.hom := by
              exact (congrArg (· ≫ _) ((fx.app ⟨b'⟩).toFunctor.map_id _)).trans (Category.id_comp _)
            have hRHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c).iso.hom ≫
                (a.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom =
                (fx.naturality u.toLoc).hom.toNatTrans.app (show ULift.{u + 1} (Discrete (b.unop ⟶ S)) from ⟨⟨k⟩⟩) ≫
                (A.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b)
                  (M := ⟨⟨x.app b k⟩⟩) (N := ⟨⟨p.1⟩⟩) hpk.symm) ≫ p.2.2.hom) ≫
                (a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨p.2.1⟩⟩ := by
              exact (congrArg (_ ≫ ·) ((a.app ⟨b'⟩).toFunctor.map_id _)).trans
                ((Category.comp_id _).trans (twoFiber_iso_hom fx a u c))
            refine hLHS.trans (Eq.symm (hRHS.trans ?_))
            let ι_b : (⟨⟨x.app b k⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} X).obj ⟨b⟩) ⟶ ⟨⟨p.1⟩⟩ :=
              Pseudofunctor.ofPresheaf.homMk (P := X) (X := b) (M := ⟨⟨x.app b k⟩⟩) (N := ⟨⟨p.1⟩⟩) hpk.symm
            let ι_nat : (⟨⟨x.app b' (u.unop ≫ k)⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} X).obj ⟨b'⟩) ⟶
                ⟨⟨X.map u (x.app b k)⟩⟩ :=
              Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
                (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨X.map u (x.app b k)⟩⟩)
                (NatTrans.naturality_apply x u k)
            let ι_b' : (⟨⟨x.app b' (u.unop ≫ k)⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} X).obj ⟨b'⟩) ⟶
                ⟨⟨X.map u p.1⟩⟩ :=
              Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
                (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨X.map u p.1⟩⟩) hpk'.symm
            have hAmap := (A.map u.toLoc).toFunctor.map_comp ((f.app ⟨b⟩).toFunctor.map ι_b) p.2.2.hom
            have hfnat := (f.naturality u.toLoc).hom.toNatTrans.naturality ι_b
            have hhom : ι_nat ≫ ((Pseudofunctor.ofPresheaf.{u + 1} X).map u.toLoc).toFunctor.map ι_b = ι_b' :=
              ofPresheaf_hom_eq _ _
            have hfcomp : (f.app ⟨b'⟩).toFunctor.map ι_nat ≫
                (f.app ⟨b'⟩).toFunctor.map (((Pseudofunctor.ofPresheaf.{u + 1} X).map u.toLoc).toFunctor.map ι_b) =
                (f.app ⟨b'⟩).toFunctor.map ι_b' :=
              ((f.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans (congrArg (f.app ⟨b'⟩).toFunctor.map hhom)
            let m1 := (f.app ⟨b'⟩).toFunctor.map ι_nat
            let m2 := (f.naturality u.toLoc).hom.toNatTrans.app ⟨⟨x.app b k⟩⟩
            let m3 := (A.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map ι_b)
            let m4 := (A.map u.toLoc).toFunctor.map p.2.2.hom
            let m5 := (a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨p.2.1⟩⟩
            let m2' := (f.app ⟨b'⟩).toFunctor.map (((Pseudofunctor.ofPresheaf.{u + 1} X).map u.toLoc).toFunctor.map ι_b)
            let m3' := (f.naturality u.toLoc).hom.toNatTrans.app ⟨⟨p.1⟩⟩
            have hstep1 : (fx.naturality u.toLoc).hom.toNatTrans.app
                    (show ULift.{u + 1} (Discrete (b.unop ⟶ S)) from ⟨⟨k⟩⟩) ≫
                  (A.map u.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map ι_b ≫ p.2.2.hom) ≫ m5 =
                (m1 ≫ m2) ≫ (m3 ≫ m4) ≫ m5 :=
              (congrArg (· ≫ _) (hnat_fx u ⟨⟨k⟩⟩)).trans (congrArg (fun m => (m1 ≫ m2) ≫ m ≫ m5) hAmap)
            have hstep2 : (m1 ≫ m2) ≫ (m3 ≫ m4) ≫ m5 =
                (m1 ≫ m2') ≫ (m3' ≫ m4 ≫ m5) := by
              calc
                (m1 ≫ m2) ≫ (m3 ≫ m4) ≫ m5
                    = m1 ≫ (m2 ≫ m3) ≫ m4 ≫ m5 :=
                      (Category.assoc m1 m2 ((m3 ≫ m4) ≫ m5)).trans
                        (congrArg (m1 ≫ ·) ((congrArg (m2 ≫ ·) (Category.assoc m3 m4 m5)).trans
                          (Category.assoc m2 m3 (m4 ≫ m5)).symm))
                _ = m1 ≫ (m2' ≫ m3') ≫ m4 ≫ m5 := congrArg (fun l => m1 ≫ l ≫ m4 ≫ m5) hfnat.symm
                _ = (m1 ≫ m2') ≫ (m3' ≫ m4 ≫ m5) :=
                      (congrArg (m1 ≫ ·) (Category.assoc m2' m3' (m4 ≫ m5))).trans
                        (Category.assoc m1 m2' (m3' ≫ m4 ≫ m5)).symm
            exact hstep1.trans (hstep2.trans
              ((congrArg (· ≫ (m3' ≫ m4 ≫ m5)) hfcomp).trans
                (congrArg ((f.app ⟨b'⟩).toFunctor.map ι_b' ≫ ·)
                  (twoFiber_iso_hom f a u (twoFiberObjToPB f a p)).symm)))
          have hpk_q' : ((pullback.fst proj x).app b' ((pullback proj x).map u q)).1 =
              x.app b' ((pullback.snd proj x).app b' ((pullback proj x).map u q)) :=
            congrArg (fun ψ : pullback proj x ⟶ X => ψ.app b' ((pullback proj x).map u q))
              (pullback.condition (f := proj) (g := x))
          exact hIsoEq ≪≫ (mkPB_iso_of_eq hpk_q' hpk' hp_nat hk_nat).symm
        have h4 : c' ≅ (Rx.equiv b').obj y' :=
          ((Rx.equiv b').asEquivalence.counitIso.app c').symm
        exact (Pseudofunctor.ofPresheaf.eq_of_hom ((Rx.equiv b').preimageIso (h1 ≪≫ h2 ≪≫ h3 ≪≫ h4)).hom).symm }
  let fromRx_p : Rx.space ⟶ P :=
    { app := fun b => TypeCat.ofHom fun z =>
        let c := (Rx.equiv b).obj ⟨⟨z⟩⟩
        ⟨x.app b (Pseudofunctor.ofPresheaf.objEquiv b c.fst),
          Pseudofunctor.ofPresheaf.objEquiv b c.snd, c.iso⟩
      naturality := fun {b b'} u => by
        ext z
        let c := (Rx.equiv b).obj ⟨⟨z⟩⟩
        let c' := (Rx.equiv b').obj ⟨⟨Rx.space.map u z⟩⟩
        let k : b.unop ⟶ S := Pseudofunctor.ofPresheaf.objEquiv b c.fst
        let g : b.unop ⟶ T := Pseudofunctor.ofPresheaf.objEquiv b c.snd
        let k' : b'.unop ⟶ S := Pseudofunctor.ofPresheaf.objEquiv b' c'.fst
        let g' : b'.unop ⟶ T := Pseudofunctor.ofPresheaf.objEquiv b' c'.snd
        have hnat := (Rx.naturality u).app ⟨⟨z⟩⟩
        have h1 : (twoFiberObjToPB f a (P.map u ⟨x.app b k, g, c.iso⟩)) ⟶
            twoFiberObjToPB f a ⟨x.app b' (u.unop ≫ k), u.unop ≫ g,
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c).iso⟩ := by
          refine ⟨Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
              (M := ⟨⟨X.map u (x.app b k)⟩⟩) (N := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩)
              (NatTrans.naturality_apply x u k).symm,
            𝟙 _, ?_⟩
          have hR := twoFiber_iso_hom f a u (twoFiberObjToPB f a ⟨x.app b k, g, c.iso⟩)
          have hL := twoFiber_iso_hom fx a u c
          have hL' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c).iso.hom =
              (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
                (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨X.map u (x.app b k)⟩⟩)
                (NatTrans.naturality_apply x u k)) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a u).obj
                (twoFiberObjToPB f a ⟨x.app b k, g, c.iso⟩)).iso.hom := by
            refine hL.trans ?_
            exact (congrArg (· ≫ _) (hnat_fx u c.fst)).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hR.symm))
          have hcomp : (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
              (M := ⟨⟨X.map u (x.app b k)⟩⟩) (N := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩)
              (NatTrans.naturality_apply x u k).symm) ≫
            (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
              (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨X.map u (x.app b k)⟩⟩)
              (NatTrans.naturality_apply x u k)) = 𝟙 _ :=
            ((f.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
              ((congrArg (f.app ⟨b'⟩).toFunctor.map (ofPresheaf_hom_eq _ _)).trans
                ((f.app ⟨b'⟩).toFunctor.map_id _))
          exact (congrArg (_ ≫ ·) hL').trans
            (((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hcomp).trans (Category.id_comp _))).trans
              ((Category.comp_id _).symm.trans
                (congrArg (_ ≫ ·) ((a.app ⟨b'⟩).toFunctor.map_id _).symm)))
        have h2 : twoFiberObjToPB f a ⟨x.app b' (u.unop ≫ k), u.unop ≫ g,
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fx a u).obj c).iso⟩ ⟶
            twoFiberObjToPB f a ⟨x.app b' k', g', c'.iso⟩ :=
          ⟨Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
              (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨x.app b' k'⟩⟩)
              (congrArg (x.app b') (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) hnat.inv.fst)),
            hnat.inv.snd, by
            have hw := hnat.inv.w
            have hmap : ((fx.app ⟨b'⟩).toFunctor.map hnat.inv.fst) =
                (f.app ⟨b'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b')
                  (M := ⟨⟨x.app b' (u.unop ≫ k)⟩⟩) (N := ⟨⟨x.app b' k'⟩⟩)
                  (congrArg (x.app b') (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) hnat.inv.fst))) :=
              congrArg (f.app ⟨b'⟩).toFunctor.map (ofPresheaf_hom_eq _ _)
            exact (congrArg (· ≫ c'.iso.hom) hmap.symm).trans hw⟩
        exact (twoFiberObj_eq_of_hom f a (h1 ≫ h2)).symm }
  let fromRx_s : Rx.space ⟶ yoneda.obj S :=
    { app := fun b => TypeCat.ofHom fun z => Pseudofunctor.ofPresheaf.objEquiv b ((Rx.equiv b).obj ⟨⟨z⟩⟩).fst
      naturality := fun {b b'} u => by
        ext z
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
          ((Rx.naturality u).app ⟨⟨z⟩⟩).hom.fst }
  let fromRx : Rx.space ⟶ pullback proj x :=
    pullback.lift fromRx_p fromRx_s (by ext b z; rfl)
  refine ⟨toRx, fromRx, ?_, ?_⟩
  · apply pullback.hom_ext
    · ext b q
      have := Rx.isEquivalence b
      let c := toPB b q
      let counit := (Rx.equiv b).asEquivalence.counitIso.app c
      change (pullback.fst proj x).app b (fromRx.app b (toRx.app b q)) = (pullback.fst proj x).app b q
      have h1 : (pullback.fst proj x).app b (fromRx.app b (toRx.app b q)) =
          fromRx_p.app b (toRx.app b q) :=
        congrArg (fun ψ : Rx.space ⟶ P => ψ.app b (toRx.app b q))
          (pullback.lift_fst fromRx_p fromRx_s _)
      rw [h1]
      let p := (pullback.fst proj x).app b q
      let k := (pullback.snd proj x).app b q
      have hpk : p.1 = x.app b k :=
        congrArg (fun ψ : pullback proj x ⟶ X => ψ.app b q)
          (pullback.condition (f := proj) (g := x))
      refine twoFiberObj_eq_of_hom f a ⟨Pseudofunctor.ofPresheaf.homMk (P := X) (X := b)
          (M := ⟨⟨(fromRx_p.app b (toRx.app b q)).1⟩⟩) (N := ⟨⟨p.1⟩⟩)
          ((congrArg (x.app b) (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) counit.hom.fst)).trans hpk.symm),
        counit.hom.snd, ?_⟩
      have hw := counit.hom.w
      have hcomp : (f.app ⟨b⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b)
            (M := ⟨⟨(fromRx_p.app b (toRx.app b q)).1⟩⟩) (N := ⟨⟨p.1⟩⟩)
            ((congrArg (x.app b) (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) counit.hom.fst)).trans hpk.symm)) =
          (fx.app ⟨b⟩).toFunctor.map counit.hom.fst ≫
          (f.app ⟨b⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b)
            (M := ⟨⟨x.app b k⟩⟩) (N := ⟨⟨p.1⟩⟩) hpk.symm) :=
        (congrArg (f.app ⟨b⟩).toFunctor.map (ofPresheaf_hom_eq _ _)).trans
          ((f.app ⟨b⟩).toFunctor.map_comp _ _)
      exact ((congrArg (· ≫ p.2.2.hom) hcomp).trans (Category.assoc _ _ _)).trans hw
    · ext b q
      have := Rx.isEquivalence b
      let c := toPB b q
      let counit := (Rx.equiv b).asEquivalence.counitIso.app c
      change (pullback.snd proj x).app b (fromRx.app b (toRx.app b q)) = (pullback.snd proj x).app b q
      have h1 : (pullback.snd proj x).app b (fromRx.app b (toRx.app b q)) =
          fromRx_s.app b (toRx.app b q) :=
        congrArg (fun ψ : Rx.space ⟶ yoneda.obj S => ψ.app b (toRx.app b q))
          (pullback.lift_snd fromRx_p fromRx_s _)
      rw [h1]
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) counit.hom.fst
  · ext b z
    have := Rx.isEquivalence b
    let c := (Rx.equiv b).obj ⟨⟨z⟩⟩
    have hfst : (pullback.fst proj x).app b (fromRx.app b z) = fromRx_p.app b z :=
      congrArg (fun ψ : Rx.space ⟶ P => ψ.app b z) (pullback.lift_fst fromRx_p fromRx_s _)
    have hsnd : (pullback.snd proj x).app b (fromRx.app b z) = fromRx_s.app b z :=
      congrArg (fun ψ : Rx.space ⟶ yoneda.obj S => ψ.app b z) (pullback.lift_snd fromRx_p fromRx_s _)
    have hPB_eq : toPB b (fromRx.app b z) ≅ c := by
      have hpk_from : ((pullback.fst proj x).app b (fromRx.app b z)).1 =
          x.app b ((pullback.snd proj x).app b (fromRx.app b z)) :=
        congrArg (fun ψ : pullback proj x ⟶ X => ψ.app b (fromRx.app b z))
          (pullback.condition (f := proj) (g := x))
      have h1 : toPB b (fromRx.app b z) ≅ mkPB b (fromRx_p.app b z) (fromRx_s.app b z) rfl :=
        mkPB_iso_of_eq hpk_from rfl hfst hsnd
      refine h1 ≪≫ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      have hmap : (f.app ⟨b⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := X) (X := b)
          (M := ⟨⟨(fromRx_p.app b z).1⟩⟩) (N := ⟨⟨(fromRx_p.app b z).1⟩⟩) rfl) = 𝟙 _ :=
        (congrArg (f.app ⟨b⟩).toFunctor.map (ofPresheaf_hom_eq _ _)).trans ((f.app ⟨b⟩).toFunctor.map_id _)
      exact ((congrArg (· ≫ c.iso.hom) ((fx.app ⟨b⟩).toFunctor.map_id _)).trans (Category.id_comp _)).trans
        (((Category.id_comp _).symm.trans (congrArg (· ≫ c.iso.hom) hmap.symm)).trans
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ((a.app ⟨b⟩).toFunctor.map_id _).symm)))
    have hunit : (Rx.equiv b).obj ((Rx.equiv b).asEquivalence.inverse.obj (toPB b (fromRx.app b z))) ≅
        (Rx.equiv b).obj ⟨⟨z⟩⟩ :=
      ((Rx.equiv b).asEquivalence.counitIso.app (toPB b (fromRx.app b z))) ≪≫ hPB_eq
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((Rx.equiv b).preimageIso hunit).hom

private noncomputable def spaceRep_of_algSpace {X : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X)
    {A : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (f : (Pseudofunctor.ofPresheaf.{u + 1} X).StrongTrans A)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans A)
    (hrep : ∀ (S : Scheme.{u}) (b : (schemeStack S).toSchPseudofunctor.StrongTrans A),
      Nonempty (SpaceRep b a)) :
    SpaceRep f a where
  space := twoFiberPresheaf f a
  isAlgebraicSpace := isAlgebraicSpace_of_pullback (twoFiberPresheafProj f a) hX fun S x => by
    obtain ⟨Rx⟩ := hrep S ((Pseudofunctor.ofPresheafMap.{u + 1} x).vcomp f)
    exact Rx.isAlgebraicSpace.of_iso (twoFiberPresheafPullbackIso f a x Rx).symm
  equiv b :=
    { obj := fun s => twoFiberObjToPB f a (Pseudofunctor.ofPresheaf.objEquiv b s)
      map := fun {s₁ s₂} φ =>
        eqToHom (congrArg (twoFiberObjToPB f a)
          (Pseudofunctor.ofPresheaf.eq_of_hom (P := twoFiberPresheaf f a) φ))
      map_id := fun _ => by simp
      map_comp := fun {s₁ s₂ s₃} φ ψ => by
        have h1 := Pseudofunctor.ofPresheaf.eq_of_hom (P := twoFiberPresheaf f a) φ
        have h2 := Pseudofunctor.ofPresheaf.eq_of_hom (P := twoFiberPresheaf f a) ψ
        rcases s₁ with ⟨⟨s₁⟩⟩; rcases s₂ with ⟨⟨s₂⟩⟩; rcases s₃ with ⟨⟨s₃⟩⟩
        dsimp [Pseudofunctor.ofPresheaf.objEquiv] at h1 h2
        subst h1; subst h2; simp }
  isEquivalence b := by
    let invF : CategoricalPullback (f.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor ⥤
        (Pseudofunctor.ofPresheaf.{u + 1} (twoFiberPresheaf f a)).obj ⟨b⟩ :=
      { obj := fun c => ⟨⟨⟨Pseudofunctor.ofPresheaf.objEquiv b c.fst,
          Pseudofunctor.ofPresheaf.objEquiv b c.snd, c.iso⟩⟩⟩
        map := fun {c₁ c₂} φ =>
          Pseudofunctor.ofPresheaf.homMk (P := twoFiberPresheaf f a)
            (twoFiberObj_eq_of_hom f a (s₁ := ⟨Pseudofunctor.ofPresheaf.objEquiv b c₁.fst,
              Pseudofunctor.ofPresheaf.objEquiv b c₁.snd, c₁.iso⟩)
              (s₂ := ⟨Pseudofunctor.ofPresheaf.objEquiv b c₂.fst,
                Pseudofunctor.ofPresheaf.objEquiv b c₂.snd, c₂.iso⟩) φ)
        map_id := fun _ => ofPresheaf_hom_eq _ _
        map_comp := fun _ _ => ofPresheaf_hom_eq _ _ }
    refine Functor.IsEquivalence.mk' invF ?_ ?_
    · exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => ofPresheaf_hom_eq _ _)
    · exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
        CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (schemeStack_mor_eq _ _))
  naturality _ :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
      CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (schemeStack_mor_eq _ _))

/-- Pulling a representable map along a represented 2-fibre product is represented. Let
`F` be a pseudofunctor on schemes and `G` a scheme, let `β : F ⟶ H` and
`γ : h_G ⟶ H` be strong transformations whose 2-fibre product `F ×_H h_G` is represented by
the algebraic space of `R` and whose fibres have at most one morphism between any two objects;
let `a : h_T ⟶ A` be representable by algebraic spaces with the property that always holds,
so in particular `A` has groupoid fibres; and let
`σ : F ×_H h_G ⟶ A` be a strong transformation. Then the 2-fibre product of `σ` and `a` over
`A` is represented by an algebraic space. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_lift_fiber_representation"]
theorem chart_lift_fiber_representation
    {F : SchPseudofunctor.{u}} {G : Scheme.{u}} {H : SchPseudofunctor.{u}}
    (β : F.StrongTrans H)
    (γ : (schemeStack G).toSchPseudofunctor.StrongTrans H)
    {A : SchPseudofunctor.{u}}
    {T : Scheme.{u}} (a : (schemeStack T).toSchPseudofunctor.StrongTrans A)
    (σ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} β γ).StrongTrans A)
    (R : SpaceRep β γ)
    (ha : IsRepresentableWith (fun _ _ _ => True) a)
    (hthinK : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : (TauCeti.Stack.twoFiberProduct.{u + 1, u} β γ).obj ⟨b⟩), Subsingleton (c ⟶ d)) :
    Nonempty (SpaceRep σ a) := by
  let E := R.bicategoricalEquivalence
  let f : (Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans A := E.hom ≫ σ
  have hrep : ∀ (S : Scheme.{u})
      (b : (schemeStack S).toSchPseudofunctor.StrongTrans A), Nonempty (SpaceRep b a) := by
    intro S b
    obtain ⟨Rswap, _⟩ := ha.2.2 S b
    obtain ⟨Srep, _, _⟩ := chart_fiberwise_transport Rswap
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} a b) (fun _ => inferInstance)
    exact ⟨Srep⟩
  let Rf : SpaceRep f a := spaceRep_of_algSpace R.isAlgebraicSpace f a hrep
  let θmod : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) ≫ E.hom) ≫ σ ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a) ≫ a :=
    α_ _ _ _ ≪≫ TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f a
  let e2 : TauCeti.Stack.twoFiberProduct.{u + 1, u} f a ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} σ a :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} σ a
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) ≫ E.hom)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a) θmod
  have he2 : ∀ b : Scheme.{u}ᵒᵖ, ((e2.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    let Eb : CategoryTheory.Equivalence
        ((Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩)
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} β γ).obj ⟨b⟩) :=
      CategoryTheory.Equivalence.mk (E.hom.app ⟨b⟩).toFunctor (E.inv.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.unit ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨b⟩))
    haveI : ((E.hom.app ⟨b⟩).toFunctor).IsEquivalence := Eb.isEquivalence_functor
    let αind : (𝟭 _ ⋙ (a.app ⟨b⟩).toFunctor) ≅ ((a.app ⟨b⟩).toFunctor ⋙ 𝟭 _) :=
      Iso.refl _
    let βind : ((f.app ⟨b⟩).toFunctor ⋙ 𝟭 _) ≅
        ((E.hom.app ⟨b⟩).toFunctor ⋙ (σ.app ⟨b⟩).toFunctor) := Iso.refl _
    let Φind := Stacks.CategoryTheory.Limits.CategoricalPullback.map (f.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor
      (E.hom.app ⟨b⟩).toFunctor (𝟭 _) (𝟭 (A.obj ⟨b⟩)) (σ.app ⟨b⟩).toFunctor
      (a.app ⟨b⟩).toFunctor αind βind
    have hΦind : Φind.IsEquivalence :=
      Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence _ _ _ _ _
    have hnat : Φind ≅ (e2.app ⟨b⟩).toFunctor :=
      NatIso.ofComponents
        (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (σ.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (𝟙 _ ≫ k.iso.hom) =
            (𝟙 _ ≫ k.iso.hom ≫ 𝟙 _) ≫ (a.app ⟨b⟩).toFunctor.map (𝟙 _)
          simp
          exact Category.id_comp _))
        (fun {x y} φ => CategoricalPullback.hom_ext (by
          change (E.hom.app ⟨b⟩).toFunctor.map φ.fst ≫ 𝟙 _ =
            𝟙 _ ≫ (E.hom.app ⟨b⟩).toFunctor.map φ.fst
          simp) (by
          change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd
          simp))
    exact (Functor.isEquivalence_iff_of_iso hnat).1 hΦind
  obtain ⟨S, _, _⟩ := chart_fiberwise_transport Rf e2 he2
  exact ⟨S⟩

end HodgeAtoms.Stack
