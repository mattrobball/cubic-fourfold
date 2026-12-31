module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Representability with a property is preserved by precomposition with an equivalence. -/
@[blueprint "space_rep_precomp_equivalence_representable"]
theorem IsRepresentableWith.comp_equivalence
    {F G H : SchPseudofunctor.{u}} (e : Bicategory.Equivalence F G)
    {f : G.StrongTrans H} {P : BaseHomProperty.{u}}
    (hf : IsRepresentableWith P f) :
    IsRepresentableWith P (e.hom.vcomp f) := by
  let fibreIsoApp : ∀ {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {F₁ F₂ : A ⥤ B},
      (F₁ ≅ F₂) → ∀ X : A, F₁.obj X ≅ F₂.obj X := fun α X =>
    Iso.mk (α.hom.app X) (α.inv.app X)
      (by rw [← NatTrans.comp_app, α.hom_inv_id]; rfl)
      (by rw [← NatTrans.comp_app, α.inv_hom_id]; rfl)
  let bicatCounitIso (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
      (e.inv.app ⟨b⟩).toFunctor ⋙ (e.hom.app ⟨b⟩).toFunctor ≅ 𝟭 (G.obj ⟨b⟩) :=
    Cat.Hom.toNatIso
      (Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
        (congrArg (fun m => m.as.app ⟨b⟩) e.counit.hom_inv_id)
        (congrArg (fun m => m.as.app ⟨b⟩) e.counit.inv_hom_id))
  let bicatUnitIso (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
      𝟭 (F.obj ⟨b⟩) ≅ (e.hom.app ⟨b⟩).toFunctor ⋙ (e.inv.app ⟨b⟩).toFunctor :=
    Cat.Hom.toNatIso
      (Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
        (congrArg (fun m => m.as.app ⟨b⟩) e.unit.hom_inv_id)
        (congrArg (fun m => m.as.app ⟨b⟩) e.unit.inv_hom_id))
  have comp_nat_app : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}} (η : F₁ ⟶ F₂) (θ : F₂ ⟶ F₃)
      {b b' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : b ⟶ b') (X : F₁.obj ⟨b⟩),
      ((η ≫ θ).naturality u.toLoc).hom.toNatTrans.app X =
        (θ.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).hom.toNatTrans.app X) ≫
          (θ.naturality u.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj X) := by
    intro F₁ F₂ F₃ η θ b b' u X
    let T : F₁.obj ⟨b⟩ ⟶ F₁.obj ⟨b'⟩ := F₁.map u.toLoc
    let U : F₂.obj ⟨b⟩ ⟶ F₂.obj ⟨b'⟩ := F₂.map u.toLoc
    let V : F₃.obj ⟨b⟩ ⟶ F₃.obj ⟨b'⟩ := F₃.map u.toLoc
    let ηa : F₁.obj ⟨b⟩ ⟶ F₂.obj ⟨b⟩ := η.app ⟨b⟩
    let ηb : F₁.obj ⟨b'⟩ ⟶ F₂.obj ⟨b'⟩ := η.app ⟨b'⟩
    let θa : F₂.obj ⟨b⟩ ⟶ F₃.obj ⟨b⟩ := θ.app ⟨b⟩
    let θb : F₂.obj ⟨b'⟩ ⟶ F₃.obj ⟨b'⟩ := θ.app ⟨b'⟩
    let m : T ≫ ηb ⟶ ηa ≫ U := (η.naturality u.toLoc).hom
    let n : U ≫ θb ⟶ θa ≫ V := (θ.naturality u.toLoc).hom
    have h : ((α_ T ηb θb).inv ≫ m ▷ θb ≫ (α_ ηa U θb).hom ≫
          ηa ◁ n ≫ (α_ ηa θa V).inv).toNatTrans.app X =
        θb.toFunctor.map (m.toNatTrans.app X) ≫ n.toNatTrans.app (ηa.toFunctor.obj X) := by
      simp
    exact (congrArg (fun k => k.toNatTrans.app X)
      (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom η θ u.toLoc)).trans h
  have twoFibre_iso_hom : ∀ {F₁ G₁ H₁ : SchPseudofunctor.{u}} (p : F₁ ⟶ G₁) (q : H₁ ⟶ G₁)
      {b₀ b₁ : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁)
      (x : Limits.CategoricalPullback (p.app ⟨b₀⟩).toFunctor (q.app ⟨b₀⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u).obj x).iso.hom =
        (p.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (G₁.map u.toLoc).toFunctor.map x.iso.hom ≫
            (q.naturality u.toLoc).inv.toNatTrans.app x.snd := by
    intro F₁ G₁ H₁ p q b₀ b₁ u x
    rfl
  let precompPullbackFunctor : ∀ {A A' B C : Type (u + 1)} [Category.{u} A] [Category.{u} A']
      [Category.{u} B] [Category.{u} C] {P : A ⥤ B} {Q : C ⥤ B} {V : A' ⥤ A} {W : A ⥤ A'},
      (W ⋙ V ≅ 𝟭 A) → Limits.CategoricalPullback P Q ⥤ Limits.CategoricalPullback (V ⋙ P) Q :=
    fun {A A' B C} _ _ _ _ {P Q V W} ε =>
      { obj := fun x => ⟨W.obj x.fst, x.snd, Functor.mapIso P (fibreIsoApp ε x.fst) ≪≫ x.iso⟩
        map := fun φ =>
          ⟨W.map φ.fst, φ.snd, by
            have hε := ε.hom.naturality φ.fst
            dsimp only [Functor.comp_map, Functor.id_map] at hε
            dsimp only [Functor.comp_map]
            simp only [fibreIsoApp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
            rw [← Category.assoc, ← Functor.map_comp, hε, Functor.map_comp, Category.assoc, φ.w]⟩
        map_id := fun x => by
          apply Limits.CategoricalPullback.hom_ext <;> simp
        map_comp := fun φ ψ => by
          apply Limits.CategoricalPullback.hom_ext <;> simp }
  let precompPullbackInv : ∀ {A A' B C : Type (u + 1)} [Category.{u} A] [Category.{u} A']
      [Category.{u} B] [Category.{u} C] {P : A ⥤ B} {Q : C ⥤ B} {V : A' ⥤ A},
      Limits.CategoricalPullback (V ⋙ P) Q ⥤ Limits.CategoricalPullback P Q :=
    fun {A A' B C} _ _ _ _ {P Q V} =>
      { obj := fun x => ⟨V.obj x.fst, x.snd, (x.iso : P.obj (V.obj x.fst) ≅ Q.obj x.snd)⟩
        map := fun φ => Limits.CategoricalPullback.Hom.mk (V.map φ.fst) φ.snd φ.w
        map_id := fun x => by
          apply Limits.CategoricalPullback.hom_ext <;> simp
        map_comp := fun φ ψ => by
          apply Limits.CategoricalPullback.hom_ext <;> simp }
  have precompPullback_isEquiv : ∀ {A A' B C : Type (u + 1)} [Category.{u} A] [Category.{u} A']
      [Category.{u} B] [Category.{u} C] {P : A ⥤ B} {Q : C ⥤ B} {V : A' ⥤ A} {W : A ⥤ A'}
      (ε : W ⋙ V ≅ 𝟭 A) (η : 𝟭 A' ≅ V ⋙ W),
      (∀ x' : A', V.map (η.inv.app x') = ε.hom.app (V.obj x')) →
      (precompPullbackFunctor (P := P) (Q := Q) ε).IsEquivalence := by
    intro A A' B C _ _ _ _ P Q V W ε η tri
    apply Functor.IsEquivalence.mk' (G := precompPullbackInv)
    · refine @NatIso.ofComponents _ _ _ _ (𝟭 (Limits.CategoricalPullback P Q))
        ((precompPullbackFunctor ε) ⋙ precompPullbackInv)
        (fun x => Limits.CategoricalPullback.mkIso (fibreIsoApp ε x.fst).symm (Iso.refl _) ?_) ?_
      · dsimp only [precompPullbackFunctor, precompPullbackInv, Functor.comp_obj, Functor.id_obj]
        simp only [fibreIsoApp, Iso.symm_hom, Iso.trans_hom, Functor.mapIso_hom]
        simp
      · intro x y φ
        apply Limits.CategoricalPullback.hom_ext
        · exact ε.inv.naturality φ.fst
        · dsimp only [precompPullbackFunctor, precompPullbackInv, Functor.comp_map]
          simp
    · refine @NatIso.ofComponents _ _ _ _
        ((precompPullbackInv (P := P) (Q := Q) (V := V)) ⋙ precompPullbackFunctor ε)
        (𝟭 (Limits.CategoricalPullback (V ⋙ P) Q))
        (fun x => Limits.CategoricalPullback.mkIso (fibreIsoApp η x.fst).symm (Iso.refl _) ?_) ?_
      · dsimp only [precompPullbackFunctor, precompPullbackInv, Functor.comp_obj]
        simp only [fibreIsoApp, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
          Iso.symm_hom, Category.assoc]
        rw [tri x.fst]
        simp
      · intro x y φ
        apply Limits.CategoricalPullback.hom_ext
        · exact η.inv.naturality φ.fst
        · dsimp only [precompPullbackFunctor, precompPullbackInv, Functor.comp_map]
          simp
  have bicatTriangle : ∀ (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      (e.hom.app ⟨b⟩).toFunctor.map
        ((Equivalence.adjointifyη (bicatUnitIso b) (bicatCounitIso b)).inv.app x) =
        (bicatCounitIso b).hom.app ((e.hom.app ⟨b⟩).toFunctor.obj x) := by
    intro b x
    have key := Equivalence.adjointify_η_ε (bicatUnitIso b) (bicatCounitIso b) x
    have h2 : ((e.hom.app ⟨b⟩).toFunctor).map
        (inv ((Equivalence.adjointifyη (bicatUnitIso b) (bicatCounitIso b)).hom.app x)) =
        inv ((e.hom.app ⟨b⟩).toFunctor.map
          ((Equivalence.adjointifyη (bicatUnitIso b) (bicatCounitIso b)).hom.app x)) :=
      (IsIso.inv_eq_of_hom_inv_id (by rw [← Functor.map_comp, IsIso.hom_inv_id]; simp)).symm
    rw [← IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id_app _ x), h2,
      IsIso.inv_eq_of_hom_inv_id key]
  have bicatCounit_coh : ∀ {b b' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : b ⟶ b') (y : G.obj ⟨b⟩),
      (e.hom.app ⟨b'⟩).toFunctor.map
        ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app y) ≫
        ((e.hom.naturality u.toLoc).hom.toNatTrans.app
          ((e.inv.app ⟨b⟩).toFunctor.obj y)) ≫
        ((G.map u.toLoc).toFunctor.map ((bicatCounitIso b).hom.app y)) =
        (bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj y) := by
    intro b b' u y
    have hc := congrArg (fun m => m.toNatTrans.app y)
      (e.counit.hom.as.naturality u.toLoc).symm
    simp only [Cat.Hom₂.comp_app, comp_nat_app, Cat.whiskerRight_app, Cat.whiskerLeft_app] at hc
    simp only [Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom, Cat.Hom₂.comp_app,
      Cat.rightUnitor_hom_toNatTrans, Cat.leftUnitor_inv_toNatTrans] at hc
    dsimp only [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.StrongTrans.categoryStruct_id_app,
      Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor, Functor.comp_obj, Functor.id_obj,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app] at hc
    rw [Category.comp_id, Category.assoc] at hc
    exact hc.trans (Category.comp_id _)
  refine ⟨?_, hf.2.1, ?_⟩
  · intro T
    have : (e.hom.app ⟨Opposite.op T⟩).toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' (e.inv.app ⟨Opposite.op T⟩).toFunctor
        (bicatUnitIso (Opposite.op T)) (bicatCounitIso (Opposite.op T))
    exact @isGroupoid_of_reflects_iso (F.obj ⟨Opposite.op T⟩) (G.obj ⟨Opposite.op T⟩)
      inferInstance inferInstance (e.hom.app ⟨Opposite.op T⟩).toFunctor inferInstance (hf.1 T)
  · intro T t
    obtain ⟨R, hP⟩ := hf.2.2 T t
    refine ⟨⟨R.space, R.isAlgebraicSpace, ?_, ?_, ?_⟩, ?_⟩
    · exact fun b => R.equiv b ⋙ precompPullbackFunctor (bicatCounitIso b)
    · exact fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b)
          (precompPullback_isEquiv (bicatCounitIso b)
            (Equivalence.adjointifyη (bicatUnitIso b) (bicatCounitIso b)) (bicatTriangle b))
    · intro b b' u
      have hnatIso :
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u ⋙
              precompPullbackFunctor (V := (e.hom.app ⟨b'⟩).toFunctor)
                (W := (e.inv.app ⟨b'⟩).toFunctor) (bicatCounitIso b') ≅
            precompPullbackFunctor (V := (e.hom.app ⟨b⟩).toFunctor)
              (W := (e.inv.app ⟨b⟩).toFunctor) (bicatCounitIso b) ⋙
              TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (e.hom.vcomp f) t u := by
        refine NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso
            (fibreIsoApp (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) x.fst) (Iso.refl _) ?_) ?_
        · have hcomp := comp_nat_app e.hom f u ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)
          have hnat := (f.naturality u.toLoc).hom.toNatTrans.naturality
            ((bicatCounitIso b).hom.app x.fst)
          have hcoh := bicatCounit_coh u x.fst
          have e1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (e.hom.vcomp f) t u).obj
              ((precompPullbackFunctor (bicatCounitIso b)).obj x)).iso.hom =
              ((e.hom.vcomp f).naturality u.toLoc).hom.toNatTrans.app
                ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst) ≫ x.iso.hom) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            twoFibre_iso_hom (e.hom.vcomp f) t u ((precompPullbackFunctor (bicatCounitIso b)).obj x)
          have e2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom =
              (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (H.map u.toLoc).toFunctor.map x.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            twoFibre_iso_hom f t u x
          have hnat' :
              (f.naturality u.toLoc).hom.toNatTrans.app
                  ((e.hom.app ⟨b⟩).toFunctor.obj ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)) ≫
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) =
              (f.app ⟨b'⟩).toFunctor.map
                  ((G.map u.toLoc).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app x.fst :=
            hnat.symm
          have hstep :
              (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                  ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                  ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) =
              (f.app ⟨b'⟩).toFunctor.map
                  ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app x.fst := by
            calc
              _ = (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((f.app ⟨b'⟩).toFunctor.map
                    ((e.hom.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)) ≫
                    (f.naturality u.toLoc).hom.toNatTrans.app
                      ((e.hom.app ⟨b⟩).toFunctor.obj ((e.inv.app ⟨b⟩).toFunctor.obj x.fst))) ≫
                  (H.map u.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) := by
                rw [hcomp]
                rfl
              _ = (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  (f.app ⟨b'⟩).toFunctor.map
                    ((e.hom.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)) ≫
                  ((f.naturality u.toLoc).hom.toNatTrans.app
                      ((e.hom.app ⟨b⟩).toFunctor.obj ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)) ≫
                    (H.map u.toLoc).toFunctor.map
                      ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst))) := by
                rw [Category.assoc ((f.app ⟨b'⟩).toFunctor.map
                  ((e.hom.naturality u.toLoc).hom.toNatTrans.app _))]
              _ = (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  (f.app ⟨b'⟩).toFunctor.map
                    ((e.hom.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj x.fst)) ≫
                  (f.app ⟨b'⟩).toFunctor.map
                    ((G.map u.toLoc).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                  (f.naturality u.toLoc).hom.toNatTrans.app x.fst := by
                rw [hnat']
              _ = (f.app ⟨b'⟩).toFunctor.map (
                    (e.hom.app ⟨b'⟩).toFunctor.map
                      ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst) ≫
                    (e.hom.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                    (G.map u.toLoc).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                  (f.naturality u.toLoc).hom.toNatTrans.app x.fst := by
                simp only [Functor.map_comp, Category.assoc]
              _ = _ := by
                rw [hcoh]
          have hmain :
              (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                  ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                  ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst) ≫ x.iso.hom) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
              (f.app ⟨b'⟩).toFunctor.map
                  ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (H.map u.toLoc).toFunctor.map x.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
            have hH : (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst) ≫ x.iso.hom) =
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                (H.map u.toLoc).toFunctor.map x.iso.hom :=
              (H.map u.toLoc).toFunctor.map_comp _ _
            have h1 :
                (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                  (H.map u.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst) ≫ x.iso.hom) ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
                (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                  ((H.map u.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                    (H.map u.toLoc).toFunctor.map x.iso.hom) ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
              congrArg (fun k =>
                (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                  k ≫ (t.naturality u.toLoc).inv.toNatTrans.app x.snd) hH
            refine h1.trans ?_
            have h2 := congrArg (· ≫ ((H.map u.toLoc).toFunctor.map x.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd)) hstep
            have hL :
                (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                  ((H.map u.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst)) ≫
                    (H.map u.toLoc).toFunctor.map x.iso.hom) ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
                ((f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                    ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                  ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                  (H.map u.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst))) ≫
                  ((H.map u.toLoc).toFunctor.map x.iso.hom ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
              exact (congrArg ((f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫ ·)
                ((congrArg (((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                  ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫ ·) (Category.assoc _ _ _)).trans
                  (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm
            exact (hL.trans h2).trans (Category.assoc _ _ _)
          have s1 :
              ((e.hom.app ⟨b'⟩).toFunctor ⋙ (f.app ⟨b'⟩).toFunctor).map
                  (fibreIsoApp (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) x.fst).hom ≫
                ((precompPullbackFunctor (bicatCounitIso b) ⋙
                  TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (e.hom.vcomp f) t u).obj x).iso.hom =
              (f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
                  ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫
                ((e.hom ≫ f).naturality u.toLoc).hom.toNatTrans.app
                  ((e.inv.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (H.map u.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map ((bicatCounitIso b).hom.app x.fst) ≫ x.iso.hom) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            congrArg ((f.app ⟨b'⟩).toFunctor.map ((e.hom.app ⟨b'⟩).toFunctor.map
              ((Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.app x.fst)) ≫ ·) e1
          have s3 :
              (f.app ⟨b'⟩).toFunctor.map
                  ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (H.map u.toLoc).toFunctor.map x.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
              (f.app ⟨b'⟩).toFunctor.map
                  ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom :=
            (congrArg ((f.app ⟨b'⟩).toFunctor.map
              ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫ ·) e2).symm
          have s4 :
              (f.app ⟨b'⟩).toFunctor.map
                  ((bicatCounitIso b').hom.app ((G.map u.toLoc).toFunctor.obj x.fst)) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u ⋙
                precompPullbackFunctor (bicatCounitIso b')).obj x).iso.hom ≫
                (t.app ⟨b'⟩).toFunctor.map
                  (Iso.refl ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u ⋙
                    precompPullbackFunctor (bicatCounitIso b')).obj x).snd).hom := by
            dsimp only [Functor.comp_obj, precompPullbackFunctor, fibreIsoApp, Iso.trans_hom,
              Functor.mapIso_hom, Iso.refl_hom]
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            rfl
          exact (s1.trans hmain).trans (s3.trans s4)
        · intro x y φ
          apply Limits.CategoricalPullback.hom_ext
          · exact (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).hom.naturality φ.fst
          · have hL : ((precompPullbackFunctor (bicatCounitIso b')).map
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).map φ)).snd =
                ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd := rfl
            have hR : ((precompPullbackFunctor (bicatCounitIso b) ⋙
                TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (e.hom.vcomp f) t u).map φ).snd =
                ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd := rfl
            simp only [Functor.comp_map, Limits.CategoricalPullback.comp_snd, hL]
            exact (Category.comp_id _).trans (hR.symm.trans (Category.id_comp _).symm)
      exact (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b) hnatIso ≪≫
        (Functor.associator _ _ _).symm
    · exact hP

end HodgeAtoms.Stack
