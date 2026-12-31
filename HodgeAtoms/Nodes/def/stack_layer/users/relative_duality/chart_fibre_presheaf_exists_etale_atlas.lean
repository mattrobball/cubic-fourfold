module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

/-! # The fibre product of two charts admits an étale atlas -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For charts `(V₁, v₁)`, `(V₂, v₂)` of a Deligne--Mumford stack `X`, the fibre product
presheaf `T ↦ {(x₁, x₂, e : v₁(x₁) ≅ v₂(x₂))}` admits an étale atlas. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_presheaf_exists_etale_atlas"]
theorem chartFibrePresheaf_exists_etaleAtlas (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ chartFibrePresheaf U₁ U₂), EtaleAtlas a := by
  obtain ⟨W, b, hb⟩ := U₂.V.property.exists_etaleAtlas
  let t : StackInGroupoids.Hom (schemeStack W) X :=
    HodgeAtoms.Stack.ofPresheafHom b ≫ U₂.v
  obtain ⟨R, hR⟩ := U₁.isEtale.2.2 W t
  obtain ⟨π, hπ⟩ := hR
  let qObj : ∀ T : Scheme.{u}ᵒᵖ,
      CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor →
        (chartFibrePresheaf U₁ U₂).obj T := fun T c =>
    ⟨c.fst.down, Discrete.mk (b.app T (pt (yoneda.obj W) c.snd)), c.iso⟩
  have pullback_eq_of_hom {T : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor}
      (k : c ⟶ d) : c = d := by
    obtain ⟨⟨⟨c₁⟩⟩, ⟨⟨c₂⟩⟩, e⟩ := c
    obtain ⟨⟨⟨d₁⟩⟩, ⟨⟨d₂⟩⟩, e'⟩ := d
    obtain ⟨k₁, k₂, w⟩ := k
    obtain rfl : c₁ = d₁ := Discrete.eq_of_hom (X := ⟨c₁⟩) (Y := ⟨d₁⟩) k₁
    obtain rfl : c₂ = d₂ := Discrete.eq_of_hom (X := ⟨c₂⟩) (Y := ⟨d₂⟩) k₂
    have e₁ : (U₁.v.app ⟨T⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₁)) ⟶ (ULift.up (Discrete.mk c₁)) from k₁) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have e₂ : (t.app ⟨T⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₂)) ⟶ (ULift.up (Discrete.mk c₂)) from k₂) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have w' : e.hom = e'.hom := by
      have h := w
      erw [e₁, e₂, Category.id_comp, Category.comp_id] at h
      exact h.symm
    congr 1
    exact Iso.ext w'
  have qObj_naturality {T T' : Scheme.{u}ᵒᵖ} (f : T ⟶ T')
      (c : CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor) :
      qObj T' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v t f).obj c) =
        ConcreteCategory.hom ((chartFibrePresheaf U₁ U₂).map f) (qObj T c) := by
    have hpt : pt (yoneda.obj W)
        (((schemeStack W).toSchPseudofunctor.map f.toLoc).toFunctor.obj c.snd) =
          f.unop ≫ pt (yoneda.obj W) c.snd :=
      pt_map (yoneda.obj W) f.unop c.snd
    have hval : (ConcreteCategory.hom (b.app T'))
          (pt (yoneda.obj W)
            (((schemeStack W).toSchPseudofunctor.map f.toLoc).toFunctor.obj c.snd)) =
        (ConcreteCategory.hom (U₂.V.obj.map f))
          ((ConcreteCategory.hom (b.app T)) (pt (yoneda.obj W) c.snd)) := calc
      _ = (ConcreteCategory.hom (b.app T')) (f.unop ≫ pt (yoneda.obj W) c.snd) :=
        congrArg (ConcreteCategory.hom (b.app T')) hpt
      _ = _ := NatTrans.naturality_apply b f (pt (yoneda.obj W) c.snd)
    apply categoricalPullback_small_eq_of_hom
    refine ⟨𝟙 _, eqToHom (congrArg Discrete.mk hval), ?_⟩
    let qT : CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (U₂.v.app ⟨T⟩).toFunctor :=
      ⟨ULift.up (qObj T c).fst, ULift.up (qObj T c).snd, (qObj T c).iso⟩
    change (ULift.upFunctor ⋙ (U₁.v.app ⟨T'⟩).toFunctor).map (𝟙 _) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v f).obj qT).iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v t f).obj c).iso.hom ≫
        (ULift.upFunctor ⋙ (U₂.v.app ⟨T'⟩).toFunctor).map
          (eqToHom (congrArg Discrete.mk hval))
    have ht : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v f).obj qT).iso.hom =
        (U₁.v.naturality f.toLoc).hom.toNatTrans.app qT.fst ≫
          ((X.toSchPseudofunctor.map f.toLoc).toFunctor.map qT.iso.hom) ≫
            (U₂.v.naturality f.toLoc).inv.toNatTrans.app qT.snd := by
      exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := U₁.v) (g := U₂.v) f qT
    have hs : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v t f).obj c).iso.hom =
        (U₁.v.naturality f.toLoc).hom.toNatTrans.app c.fst ≫
          ((X.toSchPseudofunctor.map f.toLoc).toFunctor.map c.iso.hom) ≫
            (t.naturality f.toLoc).inv.toNatTrans.app c.snd := by
      exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := U₁.v) (g := t) f c
    rw [ht, hs]
    have hBArrow : eqToHom (congrArg Discrete.mk hval) =
        (show Discrete.mk ((ConcreteCategory.hom (b.app T'))
              (pt (yoneda.obj W)
                (((schemeStack W).toSchPseudofunctor.map f.toLoc).toFunctor.obj c.snd))) ⟶
            Discrete.mk ((ConcreteCategory.hom (U₂.V.obj.map f))
              ((ConcreteCategory.hom (b.app T)) (pt (yoneda.obj W) c.snd))) from
          ⟨by rw [hpt]; exact NatTrans.naturality_apply b f (pt (yoneda.obj W) c.snd)⟩) := by
      apply Subsingleton.elim
    have hMapArrow := congrArg CategoryTheory.ULift.upFunctor.map hBArrow
    have hMapArrow' := congrArg ((U₂.v.app ⟨T'⟩).toFunctor.map) hMapArrow
    have hComp := mapNatTrans_comp_naturality_app
      (A := AlgSpace.ofScheme.obj W) (V := U₂.V) b U₂.v f
      (pt (yoneda.obj W) c.snd)
    have hNat :
        (t.naturality f.toLoc).hom.toNatTrans.app c.snd =
          (U₂.v.app ⟨T'⟩).toFunctor.map
              (ULift.upFunctor.map (eqToHom (congrArg Discrete.mk hval))) ≫
            (U₂.v.naturality f.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((ConcreteCategory.hom (b.app T))
                (pt (yoneda.obj W) c.snd)))) := by
      exact hComp.trans (congrArg (fun m => m ≫
        (U₂.v.naturality f.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((ConcreteCategory.hom (b.app T))
            (pt (yoneda.obj W) c.snd))))) hMapArrow'.symm)
    have hInv :
        (U₂.v.naturality f.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((ConcreteCategory.hom (b.app T))
              (pt (yoneda.obj W) c.snd)))) =
          (t.naturality f.toLoc).inv.toNatTrans.app c.snd ≫
            (U₂.v.app ⟨T'⟩).toFunctor.map
              (ULift.upFunctor.map (eqToHom (congrArg Discrete.mk hval))) := by
      let x := ULift.up (Discrete.mk ((ConcreteCategory.hom (b.app T))
        (pt (yoneda.obj W) c.snd)))
      let β := (U₂.v.app ⟨T'⟩).toFunctor.map
        (ULift.upFunctor.map (eqToHom (congrArg Discrete.mk hval)))
      let uHom := (U₂.v.naturality f.toLoc).hom.toNatTrans.app x
      let uInv := (U₂.v.naturality f.toLoc).inv.toNatTrans.app x
      let tHom := (t.naturality f.toLoc).hom.toNatTrans.app c.snd
      let tInv := (t.naturality f.toLoc).inv.toNatTrans.app c.snd
      have hNat' : tHom = β ≫ uHom := hNat
      change uInv = tInv ≫ β
      have hU : uHom ≫ uInv = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (U₂.v.naturality f.toLoc) x
      have hUβ : β ≫ (uHom ≫ uInv) = β :=
        (congrArg (fun k => β ≫ k) hU).trans (Category.comp_id β)
      have hLeft : tHom ≫ uInv = β := by
        rw [hNat']
        exact (Category.assoc β uHom uInv).trans hUβ
      have ht' : tHom ≫ tInv = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality f.toLoc) c.snd
      have htβ : (tHom ≫ tInv) ≫ β = β :=
        (congrArg (fun k => k ≫ β) ht').trans (Category.id_comp β)
      have hRight : tHom ≫ (tInv ≫ β) = β :=
        (Category.assoc tHom tInv β).symm.trans htβ
      exact (cancel_epi tHom).1 (hLeft.trans hRight.symm)
    rw [hInv]
    have hId (z : Discrete ((AlgSpace.toPresheaf.obj U₁.V).obj T')) :
        (ULift.upFunctor ⋙ (U₁.v.app ⟨T'⟩).toFunctor).map (𝟙 z) = 𝟙 _ := by
      exact CategoryTheory.Functor.map_id _ _
    let cSq := CategoricalPullback.toCatCommSqOver
      ((U₁.v.app ⟨T⟩).toFunctor) ((U₂.v.app ⟨T⟩).toFunctor)
      (CategoricalPullback ((U₁.v.app ⟨T⟩).toFunctor) ((U₂.v.app ⟨T⟩).toFunctor))
    have hIdAt := hId (Discrete.mk
      (ConcreteCategory.hom ((AlgSpace.toPresheaf.obj U₁.V).map f)
        ((cSq.obj (𝟭 (CategoricalPullback ((U₁.v.app ⟨T⟩).toFunctor)
          ((U₂.v.app ⟨T⟩).toFunctor)))).fst.obj qT).down.as))
    erw [hIdAt, Category.id_comp]
    simp only [qT, qObj]
    have hMap :
        (ULift.upFunctor ⋙ (U₂.v.app ⟨T'⟩).toFunctor).map
            (eqToHom (congrArg Discrete.mk hval)) =
          (U₂.v.app ⟨T'⟩).toFunctor.map
            (ULift.upFunctor.map (eqToHom (congrArg Discrete.mk hval))) := rfl
    erw [hMap]
    let α := (U₁.v.naturality f.toLoc).hom.toNatTrans.app c.fst
    let β := (X.toSchPseudofunctor.map f.toLoc).toFunctor.map c.iso.hom
    let γ := (t.naturality f.toLoc).inv.toNatTrans.app c.snd
    let δ := (U₂.v.app ⟨T'⟩).toFunctor.map
      (ULift.upFunctor.map (eqToHom (congrArg Discrete.mk hval)))
    change α ≫ β ≫ γ ≫ δ = (α ≫ β ≫ γ) ≫ δ
    calc
      α ≫ β ≫ γ ≫ δ = (α ≫ β) ≫ (γ ≫ δ) := (Category.assoc α β (γ ≫ δ)).symm
      _ = ((α ≫ β) ≫ γ) ≫ δ := (Category.assoc (α ≫ β) γ δ).symm
      _ = (α ≫ β ≫ γ) ≫ δ := congrArg (fun m => m ≫ δ) (Category.assoc α β γ)
  let q : R.space ⟶ chartFibrePresheaf U₁ U₂ := by
    refine { app := ?_, naturality := ?_ }
    · intro T
      exact TypeCat.ofHom fun x =>
        qObj T ((R.equiv T).obj (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨x⟩⟩))
    · intro T T' f
      ext x
      let x₀ : ULift.{u + 1} (Discrete (R.space.obj T)) := ⟨⟨x⟩⟩
      let x₁ := ConcreteCategory.hom (R.space.map f) x
      have hEq := pullback_eq_of_hom ((R.naturality f).hom.app x₀)
      change (R.equiv T').obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map f.toLoc).toFunctor.obj x₀) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v t f).obj ((R.equiv T).obj x₀) at hEq
      have hSource :
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map f.toLoc).toFunctor.obj x₀ =
            (show ULift.{u + 1} (Discrete (R.space.obj T')) from ⟨⟨x₁⟩⟩) := rfl
      rw [hSource] at hEq
      change qObj T' ((R.equiv T').obj
          (show ULift.{u + 1} (Discrete (R.space.obj T')) from ⟨⟨x₁⟩⟩)) =
        ConcreteCategory.hom ((chartFibrePresheaf U₁ U₂).map f)
          (qObj T ((R.equiv T).obj x₀))
      rw [hEq]
      exact qObj_naturality f ((R.equiv T).obj x₀)
  let a : yoneda.obj π.U ⟶ chartFibrePresheaf U₁ U₂ := π.a ≫ q
  have hpb : IsPullback R.toBase q b (chartFibreSnd U₁ U₂) := by
    refine IsPullback.of_forall_isPullback_app fun T => ?_
    have hEquiv := R.isEquivalence T
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      change b.app T
          (pt (yoneda.obj W) ((R.equiv T).obj
            (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨x⟩⟩)).snd) =
        (qObj T ((R.equiv T).obj
          (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨x⟩⟩))).snd.as
      rfl
    · rintro x y ⟨h₁, h₂⟩
      let x₀ : ULift.{u + 1} (Discrete (R.space.obj T)) := ⟨⟨x⟩⟩
      let y₀ : ULift.{u + 1} (Discrete (R.space.obj T)) := ⟨⟨y⟩⟩
      let c₁ := (R.equiv T).obj x₀
      let c₂ := (R.equiv T).obj y₀
      change qObj T c₁ = qObj T c₂ at h₂
      have hfst : c₁.fst = c₂.fst := by
        apply ULift.ext
        exact congrArg (fun z => z.fst) h₂
      have hsnd : c₁.snd = c₂.snd := by
        apply ULift.ext
        apply Discrete.ext
        change ((R.equiv T).obj x₀).snd.down.as =
          ((R.equiv T).obj y₀).snd.down.as at h₁
        exact h₁
      have hCompare : ∀ {c d : CategoricalPullback
          (U₁.v.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor},
          c.fst = d.fst → c.snd = d.snd → qObj T c = qObj T d → c = d := by
        intro c d hfst' hsnd' hq
        cases d with
        | mk d₁ d₂ d_iso =>
          cases hfst'
          cases hsnd'
          cases c
          cases hq
          rfl
      have hc : c₁ = c₂ := hCompare hfst hsnd h₂
      exact hom_eq R.space ((R.equiv T).preimage (eqToHom hc))
    · intro x y hxy
      cases y with
      | mk y₁ y₂ y_iso =>
        have hy₂ : y₂ = Discrete.mk (b.app T x) := by
          apply Discrete.ext
          exact hxy.symm
        subst y₂
        let c : CategoricalPullback
            (U₁.v.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor :=
          ⟨ULift.up y₁, ULift.up (Discrete.mk x), y_iso⟩
        let i := (R.equiv T).asEquivalence.counitIso.app c
        refine ⟨pt R.space (T := T.unop)
          ((R.equiv T).asEquivalence.inverse.obj c), ?_, ?_⟩
        · exact hom_eq (yoneda.obj W) i.hom.snd
        · change qObj T ((R.equiv T).obj
            (show ULift.{u + 1} (Discrete (R.space.obj T)) from
              ⟨⟨pt R.space (T := T.unop)
                ((R.equiv T).asEquivalence.inverse.obj c)⟩⟩)) =
              ⟨y₁, Discrete.mk (b.app T x), y_iso⟩
          have hc : (R.equiv T).obj
              (show ULift.{u + 1} (Discrete (R.space.obj T)) from
                ⟨⟨pt R.space (T := T.unop)
                  ((R.equiv T).asEquivalence.inverse.obj c)⟩⟩) = c :=
            pullback_eq_of_hom i.hom
          rw [hc]
          rfl
  have hEtale : (MorphismProperty.presheaf @Etale) (π.a ≫ q) := by
    letI : (MorphismProperty.presheaf @Etale).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale
    have hq : (MorphismProperty.presheaf @Etale) q :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hb.etale
    letI : MorphismProperty.IsStableUnderComposition @Etale :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    letI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) @Etale
    exact (MorphismProperty.presheaf @Etale).comp_mem π.a q π.isEtaleAtlas.etale hq
  have hSurjective : (MorphismProperty.presheaf @Surjective) (π.a ≫ q) := by
    letI : (MorphismProperty.presheaf @Surjective).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective
    have hq : (MorphismProperty.presheaf @Surjective) q :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hb.surjective
    letI : MorphismProperty.IsStableUnderComposition @Surjective :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    letI : (MorphismProperty.presheaf @Surjective).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) @Surjective
    exact (MorphismProperty.presheaf @Surjective).comp_mem π.a q π.isEtaleAtlas.surjective hq
  exact ⟨π.U, a, ⟨hEtale, hSurjective⟩⟩

end HodgeAtoms.Stack
