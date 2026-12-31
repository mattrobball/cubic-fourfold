module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Fibre-product comparison `(C ×_E G) ×_X V ≃ (C ×_X V) ×_{E ×_X V} (G ×_X V)`

Given morphisms of stacks in groupoids `i : C → E`, `q : G → E`, `π : E → X`, `ρ : G → X`,
`u : V → X` with an isomorphism `θ : q ≫ π ≅ ρ`, the canonical lift
`L : (C ×_E G) ×_X V → (C ×_X V) ×_{E ×_X V} (G ×_X V)` is a fiberwise equivalence compatible
with both projections.

We first establish the comparison on plain categories (`CategoricalPullback`), then transfer it
to each fibre of the 2-fibre products of stacks.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

section CategoricalPullbackComparison

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

/-- The functor `CategoricalPullback (i ⋙ π) u ⥤ CategoricalPullback π u` induced by
`i : C ⥤ E`. -/
def pullbackLeftMap
    {C : Type u₁} {E : Type u₂} {X : Type u₄} {V : Type u₅}
    [Category.{v₁} C] [Category.{v₂} E] [Category.{v₄} X] [Category.{v₅} V]
    (i : C ⥤ E) (π : E ⥤ X) (u : V ⥤ X) :
    CategoricalPullback (i ⋙ π) u ⥤ CategoricalPullback π u where
  obj x := ⟨i.obj x.fst, x.snd, x.iso⟩
  map f := ⟨i.map f.fst, f.snd, f.w⟩
  map_id x := CategoricalPullback.hom_ext (i.map_id x.fst) rfl
  map_comp f g := CategoricalPullback.hom_ext (i.map_comp f.fst g.fst) rfl

/-- The functor `CategoricalPullback ρ u ⥤ CategoricalPullback π u` induced by `q : G ⥤ E` and
`θ : q ⋙ π ≅ ρ`. -/
def pullbackRightMap
    {E : Type u₂} {G : Type u₃} {X : Type u₄} {V : Type u₅}
    [Category.{v₂} E] [Category.{v₃} G] [Category.{v₄} X] [Category.{v₅} V]
    (q : G ⥤ E) (π : E ⥤ X) (ρ : G ⥤ X) (θ : q ⋙ π ≅ ρ) (u : V ⥤ X) :
    CategoricalPullback ρ u ⥤ CategoricalPullback π u where
  obj y := ⟨q.obj y.fst, y.snd, θ.app y.fst ≪≫ y.iso⟩
  map {x y} f :=
    { fst := q.map f.fst
      snd := f.snd
      w := by
        change π.map (q.map f.fst) ≫ (θ.hom.app y.fst ≫ y.iso.hom) =
          (θ.hom.app x.fst ≫ x.iso.hom) ≫ u.map f.snd
        have hnat : π.map (q.map f.fst) ≫ θ.hom.app y.fst =
            θ.hom.app x.fst ≫ ρ.map f.fst := θ.hom.naturality f.fst
        rw [← Category.assoc, hnat, Category.assoc, f.w, Category.assoc] }
  map_id x := CategoricalPullback.hom_ext (q.map_id x.fst) rfl
  map_comp f g := CategoricalPullback.hom_ext (q.map_comp f.fst g.fst) rfl

/-- The canonical comparison functor
`(C ×_E G) ×_X V ⥤ (C ×_X V) ×_{E ×_X V} (G ×_X V)` on categorical pullbacks. -/
def pullbackComparisonFunctor
    {C : Type u₁} {E : Type u₂} {G : Type u₃} {X : Type u₄} {V : Type u₅}
    [Category.{v₁} C] [Category.{v₂} E] [Category.{v₃} G] [Category.{v₄} X] [Category.{v₅} V]
    (i : C ⥤ E) (q : G ⥤ E) (π : E ⥤ X) (ρ : G ⥤ X) (θ : q ⋙ π ≅ ρ) (u : V ⥤ X) :
    CategoricalPullback (CategoricalPullback.π₂ i q ⋙ ρ) u ⥤
      CategoricalPullback (pullbackLeftMap i π u) (pullbackRightMap q π ρ θ u) where
  obj x :=
    { fst := ⟨x.fst.fst, x.snd, π.mapIso x.fst.iso ≪≫ θ.app x.fst.snd ≪≫ x.iso⟩
      snd := ⟨x.fst.snd, x.snd, x.iso⟩
      iso := CategoricalPullback.mkIso x.fst.iso (Iso.refl x.snd) (by
        change π.map x.fst.iso.hom ≫ (θ.hom.app x.fst.snd ≫ x.iso.hom) =
          (π.map x.fst.iso.hom ≫ θ.hom.app x.fst.snd ≫ x.iso.hom) ≫ u.map (𝟙 x.snd)
        rw [u.map_id, Category.comp_id]) }
  map {x y} f :=
    { fst :=
        { fst := f.fst.fst
          snd := f.snd
          w := by
            change π.map (i.map f.fst.fst) ≫
                (π.map y.fst.iso.hom ≫ θ.hom.app y.fst.snd ≫ y.iso.hom) =
              (π.map x.fst.iso.hom ≫ θ.hom.app x.fst.snd ≫ x.iso.hom) ≫ u.map f.snd
            have h1 : π.map (i.map f.fst.fst) ≫ π.map y.fst.iso.hom =
                π.map x.fst.iso.hom ≫ π.map (q.map f.fst.snd) := by
              rw [← π.map_comp, f.fst.w, π.map_comp]
            have hnat : π.map (q.map f.fst.snd) ≫ θ.hom.app y.fst.snd =
                θ.hom.app x.fst.snd ≫ ρ.map f.fst.snd := θ.hom.naturality f.fst.snd
            have hfw : ρ.map f.fst.snd ≫ y.iso.hom = x.iso.hom ≫ u.map f.snd := f.w
            rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (π.map (q.map f.fst.snd)),
              hnat, Category.assoc, Category.assoc, hfw, Category.assoc] }
      snd := ⟨f.fst.snd, f.snd, f.w⟩
      w := by
        apply CategoricalPullback.hom_ext
        · exact f.fst.w
        · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id x := by
    apply CategoricalPullback.hom_ext
    · exact CategoricalPullback.hom_ext rfl rfl
    · exact CategoricalPullback.hom_ext rfl rfl
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · exact CategoricalPullback.hom_ext rfl rfl
    · exact CategoricalPullback.hom_ext rfl rfl

/-- The comparison functor `(C ×_E G) ×_X V ⥤ (C ×_X V) ×_{E ×_X V} (G ×_X V)` on categorical
pullbacks is an equivalence of categories. -/
theorem isEquivalence_pullbackComparisonFunctor
    {C : Type u₁} {E : Type u₂} {G : Type u₃} {X : Type u₄} {V : Type u₅}
    [Category.{v₁} C] [Category.{v₂} E] [Category.{v₃} G] [Category.{v₄} X] [Category.{v₅} V]
    (i : C ⥤ E) (q : G ⥤ E) (π : E ⥤ X) (ρ : G ⥤ X) (θ : q ⋙ π ≅ ρ) (u : V ⥤ X) :
    (pullbackComparisonFunctor i q π ρ θ u).IsEquivalence := by
  let F := pullbackComparisonFunctor i q π ρ θ u
  have hFaith : F.Faithful := ⟨fun {x y} f₁ f₂ h => by
    have h1 : f₁.fst.fst = f₂.fst.fst :=
      congrArg (fun m => m.fst.fst) h
    have h2 : f₁.fst.snd = f₂.fst.snd :=
      congrArg (fun m => m.snd.fst) h
    have h3 : f₁.snd = f₂.snd :=
      congrArg (fun m => m.snd.snd) h
    exact CategoricalPullback.hom_ext (CategoricalPullback.hom_ext h1 h2) h3⟩
  have hFull : F.Full := ⟨fun {x y} φ => by
    have hwfst : i.map φ.fst.fst ≫ y.fst.iso.hom = x.fst.iso.hom ≫ q.map φ.snd.fst :=
      congrArg CategoricalPullback.Hom.fst φ.w
    have hwsnd : φ.fst.snd ≫ 𝟙 y.snd = 𝟙 x.snd ≫ φ.snd.snd :=
      congrArg CategoricalPullback.Hom.snd φ.w
    have hn : φ.fst.snd = φ.snd.snd :=
      (Category.comp_id φ.fst.snd).symm.trans (hwsnd.trans (Category.id_comp φ.snd.snd))
    let kl : x.fst ⟶ y.fst := ⟨φ.fst.fst, φ.snd.fst, hwfst⟩
    let f : x ⟶ y := ⟨kl, φ.snd.snd, φ.snd.w⟩
    refine ⟨f, CategoricalPullback.hom_ext ?_ ?_⟩
    · exact CategoricalPullback.hom_ext rfl hn.symm
    · exact CategoricalPullback.hom_ext rfl rfl⟩
  have hEss : F.EssSurj := ⟨fun y => by
    let c₀ : C := y.fst.fst
    let v : V := y.fst.snd
    let s₁ : (i ⋙ π).obj c₀ ≅ u.obj v := y.fst.iso
    let g₀ : G := y.snd.fst
    let v' : V := y.snd.snd
    let s₂ : ρ.obj g₀ ≅ u.obj v' := y.snd.iso
    let m : i.obj c₀ ≅ q.obj g₀ := (CategoricalPullback.π₁ π u).mapIso y.iso
    let n : v ≅ v' := (CategoricalPullback.π₂ π u).mapIso y.iso
    let x : CategoricalPullback (CategoricalPullback.π₂ i q ⋙ ρ) u :=
      ⟨⟨c₀, g₀, m⟩, v', s₂⟩
    have hwL : (i ⋙ π).map (𝟙 c₀) ≫ s₁.hom =
        (π.map m.hom ≫ θ.hom.app g₀ ≫ s₂.hom) ≫ u.map n.inv := by
      have hyw : π.map m.hom ≫ (θ.hom.app g₀ ≫ s₂.hom) = s₁.hom ≫ u.map n.hom := y.iso.hom.w
      have hpost := congrArg (· ≫ u.map n.inv) hyw
      rw [Category.assoc s₁.hom (u.map n.hom) (u.map n.inv), ← u.map_comp,
        Iso.hom_inv_id, u.map_id, Category.comp_id] at hpost
      rw [(i ⋙ π).map_id, Category.id_comp]
      exact hpost.symm
    let eL : (F.obj x).fst ≅ y.fst := CategoricalPullback.mkIso (Iso.refl c₀) n.symm hwL
    refine ⟨x, ⟨CategoricalPullback.mkIso eL (Iso.refl y.snd) ?_⟩⟩
    apply CategoricalPullback.hom_ext
    · change i.map (𝟙 c₀) ≫ m.hom = m.hom ≫ q.map (𝟙 g₀)
      rw [i.map_id, q.map_id, Category.id_comp, Category.comp_id]
    · change n.inv ≫ n.hom = 𝟙 v' ≫ 𝟙 v'
      rw [Iso.inv_hom_id, Category.id_comp]⟩
  exact ⟨hFaith, hFull, hEss⟩

/-- Congruence functor on `CategoricalPullback` induced by natural isomorphisms of both legs. -/
def categoricalPullbackCongr
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    {F₁ F₂ : A ⥤ B} {G₁ G₂ : C ⥤ B} (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) :
    CategoricalPullback F₁ G₁ ⥤ CategoricalPullback F₂ G₂ where
  obj x := ⟨x.fst, x.snd, (eF.app x.fst).symm ≪≫ x.iso ≪≫ eG.app x.snd⟩
  map {x y} f :=
    { fst := f.fst
      snd := f.snd
      w := by
        change F₂.map f.fst ≫ (eF.inv.app y.fst ≫ y.iso.hom ≫ eG.hom.app y.snd) =
          (eF.inv.app x.fst ≫ x.iso.hom ≫ eG.hom.app x.snd) ≫ G₂.map f.snd
        have hF : F₂.map f.fst ≫ eF.inv.app y.fst = eF.inv.app x.fst ≫ F₁.map f.fst :=
          eF.inv.naturality f.fst
        have hG : eG.hom.app x.snd ≫ G₂.map f.snd = G₁.map f.snd ≫ eG.hom.app y.snd :=
          (eG.hom.naturality f.snd).symm
        rw [← Category.assoc, hF, Category.assoc, ← Category.assoc (F₁.map f.fst), f.w,
          Category.assoc, Category.assoc, Category.assoc, hG] }
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

/-- The congruence functor on `CategoricalPullback` induced by natural isomorphisms of both legs
is an equivalence of categories. -/
theorem isEquivalence_categoricalPullbackCongr
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    {F₁ F₂ : A ⥤ B} {G₁ G₂ : C ⥤ B} (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) :
    (categoricalPullbackCongr eF eG).IsEquivalence := by
  let Φ := categoricalPullbackCongr eF eG
  let Ψ := categoricalPullbackCongr eF.symm eG.symm
  have hunit : 𝟭 (CategoricalPullback F₁ G₁) ≅ Φ ⋙ Ψ :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
        change F₁.map (𝟙 x.fst) ≫ (eF.hom.app x.fst ≫
            (eF.inv.app x.fst ≫ x.iso.hom ≫ eG.hom.app x.snd) ≫ eG.inv.app x.snd) =
          x.iso.hom ≫ G₁.map (𝟙 x.snd)
        rw [F₁.map_id, G₁.map_id, Category.id_comp, Category.comp_id]
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
          Category.comp_id]))
      (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hcounit : Ψ ⋙ Φ ≅ 𝟭 (CategoricalPullback F₂ G₂) :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
        change F₂.map (𝟙 x.fst) ≫ x.iso.hom =
          (eF.inv.app x.fst ≫ (eF.hom.app x.fst ≫ x.iso.hom ≫ eG.inv.app x.snd) ≫
            eG.hom.app x.snd) ≫ G₂.map (𝟙 x.snd)
        rw [F₂.map_id, G₂.map_id, Category.id_comp, Category.comp_id]
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
          Category.comp_id]))
      (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact (CategoryTheory.Equivalence.mk Φ Ψ hunit hcounit).isEquivalence_functor

end CategoricalPullbackComparison

/-- The canonical comparison morphism `(C ×_E G) ×_X V ⟶ (C ×_X V) ×_{E ×_X V} (G ×_X V)` of
2-fibre products of stacks in groupoids is a fiberwise equivalence compatible with both
projections. -/
theorem exists_fiberwiseEquiv_pullback_comparison
    {C E G X V : StackInGroupoids.{0}}
    (i : C.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (q : G.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (π : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ρ : G.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (θ : q ≫ π ≅ ρ)
    (u : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    let toC : C.toSchPseudofunctor ⟶ X.toSchPseudofunctor := i.vcomp π
    let toCone : (twoFibreProductStack i q).toSchPseudofunctor ⟶ C.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} i q
    let toPres : (twoFibreProductStack i q).toSchPseudofunctor ⟶ G.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} i q
    let toG : (twoFibreProductStack i q).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      toPres.vcomp ρ
    let coneToG : toCone ≫ toC ≅ toG :=
      (α_ toCone i π).symm ≪≫
      whiskerRightIso (twoFibreProductComm i q) π ≪≫
      α_ toPres q π ≪≫
      whiskerLeftIso toPres θ
    let ηSubcone :
        (TauCeti.Stack.twoFiberProduct.fst toC u ≫ i) ≫ π ≅
          TauCeti.Stack.twoFiberProduct.snd toC u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst toC u) i π ≪≫
      twoFibreProductComm toC u
    let ηPres :
        (TauCeti.Stack.twoFiberProduct.fst ρ u ≫ q) ≫ π ≅
          TauCeti.Stack.twoFiberProduct.snd ρ u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst ρ u) q π ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst ρ u) θ ≪≫
      twoFibreProductComm ρ u
    let ηPullToSubcone :
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toCone) ≫ toC ≅
          TauCeti.Stack.twoFiberProduct.snd toG u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toCone toC ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toG u) coneToG ≪≫
      twoFibreProductComm toG u
    let ηPullToPres :
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toPres) ≫ ρ ≅
          TauCeti.Stack.twoFiberProduct.snd toG u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toPres ρ ≪≫
      twoFibreProductComm toG u
    let c : (twoFibreProductStack toC u).toSchPseudofunctor ⟶
        (twoFibreProductStack π u).toSchPseudofunctor :=
      twoFibreProductLift π u
        (TauCeti.Stack.twoFiberProduct.fst toC u ≫ i)
        (TauCeti.Stack.twoFiberProduct.snd toC u) ηSubcone
    let d : (twoFibreProductStack ρ u).toSchPseudofunctor ⟶
        (twoFibreProductStack π u).toSchPseudofunctor :=
      twoFibreProductLift π u
        (TauCeti.Stack.twoFiberProduct.fst ρ u ≫ q)
        (TauCeti.Stack.twoFiberProduct.snd ρ u) ηPres
    let a : (twoFibreProductStack toG u).toSchPseudofunctor ⟶
        (twoFibreProductStack toC u).toSchPseudofunctor :=
      twoFibreProductLift toC u
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toCone)
        (TauCeti.Stack.twoFiberProduct.snd toG u) ηPullToSubcone
    let b : (twoFibreProductStack toG u).toSchPseudofunctor ⟶
        (twoFibreProductStack ρ u).toSchPseudofunctor :=
      twoFibreProductLift ρ u
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toPres)
        (TauCeti.Stack.twoFiberProduct.snd toG u) ηPullToPres
    ∃ L : StackInGroupoids.Hom (twoFibreProductStack toG u) (twoFibreProductStack c d),
      L.IsFiberwiseEquiv ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} c d ≅ a) ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} c d ≅ b) := by
  intro toC toCone toPres toG coneToG ηSubcone ηPres ηPullToSubcone ηPullToPres c d a b
  have hcomp_as : ∀ {P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {α β γ : P ⟶ Q} (Γ : α ⟶ β) (Δ : β ⟶ γ),
      (Γ ≫ Δ).as.app S = Γ.as.app S ≫ Δ.as.app S := by
    intro P Q S α β γ Γ Δ
    exact Pseudofunctor.StrongTrans.homCategory_comp_as_app Γ Δ S
  have hid_as : ∀ {P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (S : LocallyDiscrete Scheme.{0}ᵒᵖ) {α : P ⟶ Q},
      (𝟙 α : α ⟶ α).as.app S = 𝟙 (α.app S) := by
    intro P Q S α
    exact Pseudofunctor.StrongTrans.homCategory_id_as_app α S
  have hcomm : ∀ {P Q R : StackInGroupoids.{0}}
      (f : P.toSchPseudofunctor ⟶ R.toSchPseudofunctor)
      (g : Q.toSchPseudofunctor ⟶ R.toSchPseudofunctor)
      (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct f g).obj S),
      ((twoFibreProductComm f g).hom.as.app S).toNatTrans.app k = k.iso.hom := fun f g S k =>
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app f g S k
  have hlift_fst_inv : ∀ {P Q R K : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (f : P ⟶ R) (g : Q ⟶ R) (A' : K ⟶ P) (B' : K ⟶ Q) (η : A' ≫ f ≅ B' ≫ g)
      (S : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj S),
      ((twoFibreProductLift_fstIso.{0, 1, 0, 1} f g A' B' η).inv.as.app S).toNatTrans.app k =
        𝟙 _ := by
    intro P Q R K f g A' B' η S k
    have h1 := congrArg
      (fun m : (twoFibreProductLift.{0, 1, 0, 1} f g A' B' η ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g) ⟶
          (twoFibreProductLift.{0, 1, 0, 1} f g A' B' η ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g) =>
        (m.as.app S).toNatTrans.app k)
      (twoFibreProductLift_fstIso.{0, 1, 0, 1} f g A' B' η).hom_inv_id
    simp only [hcomp_as S, hid_as S,
      Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id, NatTrans.comp_app, NatTrans.id_app,
      twoFibreProductLift_fstIso_hom_app, Category.id_comp] at h1
    exact h1
  have hlift_snd_inv : ∀ {P Q R K : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (f : P ⟶ R) (g : Q ⟶ R) (A' : K ⟶ P) (B' : K ⟶ Q) (η : A' ≫ f ≅ B' ≫ g)
      (S : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj S),
      ((twoFibreProductLift_sndIso.{0, 1, 0, 1} f g A' B' η).inv.as.app S).toNatTrans.app k =
        𝟙 _ := by
    intro P Q R K f g A' B' η S k
    have h1 := congrArg
      (fun m : (twoFibreProductLift.{0, 1, 0, 1} f g A' B' η ≫
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) ⟶
          (twoFibreProductLift.{0, 1, 0, 1} f g A' B' η ≫
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) =>
        (m.as.app S).toNatTrans.app k)
      (twoFibreProductLift_sndIso.{0, 1, 0, 1} f g A' B' η).hom_inv_id
    simp only [hcomp_as S, hid_as S,
      Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id, NatTrans.comp_app, NatTrans.id_app,
      twoFibreProductLift_sndIso_hom_app, Category.id_comp] at h1
    exact h1
  -- Construct `e₁ : (a ≫ c) ≫ fst π u ≅ (b ≫ d) ≫ fst π u`
  let e₁ : (a ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π u ≅
      (b ≫ d) ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π u :=
    α_ a c (TauCeti.Stack.twoFiberProduct.fst π u) ≪≫
    whiskerLeftIso a (twoFibreProductLift_fstIso π u _ _ ηSubcone) ≪≫
    (α_ a (TauCeti.Stack.twoFiberProduct.fst toC u) i).symm ≪≫
    whiskerRightIso (twoFibreProductLift_fstIso toC u _ _ ηPullToSubcone) i ≪≫
    α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toCone i ≪≫
    whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toG u) (twoFibreProductComm i q) ≪≫
    (α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toPres q).symm ≪≫
    whiskerRightIso (twoFibreProductLift_fstIso ρ u _ _ ηPullToPres).symm q ≪≫
    α_ b (TauCeti.Stack.twoFiberProduct.fst ρ u) q ≪≫
    whiskerLeftIso b (twoFibreProductLift_fstIso π u _ _ ηPres).symm ≪≫
    (α_ b d (TauCeti.Stack.twoFiberProduct.fst π u)).symm
  -- Construct `e₂ : (a ≫ c) ≫ snd π u ≅ (b ≫ d) ≫ snd π u`
  let e₂ : (a ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π u ≅
      (b ≫ d) ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π u :=
    α_ a c (TauCeti.Stack.twoFiberProduct.snd π u) ≪≫
    whiskerLeftIso a (twoFibreProductLift_sndIso π u _ _ ηSubcone) ≪≫
    twoFibreProductLift_sndIso toC u _ _ ηPullToSubcone ≪≫
    (twoFibreProductLift_sndIso ρ u _ _ ηPullToPres).symm ≪≫
    whiskerLeftIso b (twoFibreProductLift_sndIso π u _ _ ηPres).symm ≪≫
    (α_ b d (TauCeti.Stack.twoFiberProduct.snd π u)).symm
  have he₁_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct toG u).obj S),
      (e₁.hom.as.app S).toNatTrans.app k = k.fst.iso.hom := by
    intro S k
    simp only [e₁, Iso.trans_hom, Iso.symm_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      twoFibreProductLift_fstIso_hom_app, hlift_fst_inv,
      hcomm i q S, eqToHom_refl]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (i.app S).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ k.fst.iso.hom ≫
        𝟙 _ ≫ (q.app S).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = k.fst.iso.hom
    rw [(i.app S).toFunctor.map_id, (q.app S).toFunctor.map_id]
    simp only [Category.id_comp, Category.comp_id]
  have he₂_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct toG u).obj S),
      (e₂.hom.as.app S).toNatTrans.app k = 𝟙 k.snd := by
    intro S k
    simp only [e₂, Iso.trans_hom, Iso.symm_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Bicategory.whiskerLeftIso_hom,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      twoFibreProductLift_sndIso_hom_app, hlift_snd_inv, eqToHom_refl]
    change 𝟙 k.snd ≫ 𝟙 k.snd ≫ 𝟙 k.snd ≫ 𝟙 k.snd ≫ 𝟙 k.snd ≫ 𝟙 k.snd = 𝟙 k.snd
    simp only [Category.id_comp]
  -- Pointwise formulas for ηSubcone, ηPres, ηPullToSubcone, ηPullToPres
  have hηSubcone_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct toC u).obj S),
      (ηSubcone.hom.as.app S).toNatTrans.app k = k.iso.hom := by
    intro S k
    simp only [ηSubcone, Iso.trans_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.associator_hom_app, hcomm toC u S, eqToHom_refl]
    change 𝟙 _ ≫ k.iso.hom = k.iso.hom
    exact Category.id_comp _
  have hηPres_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct ρ u).obj S),
      (ηPres.hom.as.app S).toNatTrans.app k =
        (θ.hom.as.app S).toNatTrans.app k.fst ≫ k.iso.hom := by
    intro S k
    simp only [ηPres, Iso.trans_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Bicategory.whiskerLeftIso_hom,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_app, Cat.associator_hom_app,
      hcomm ρ u S, eqToHom_refl]
    change 𝟙 _ ≫ (θ.hom.as.app S).toNatTrans.app k.fst ≫ k.iso.hom =
      (θ.hom.as.app S).toNatTrans.app k.fst ≫ k.iso.hom
    exact Category.id_comp _
  have hηPullToSubcone_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct toG u).obj S),
      (ηPullToSubcone.hom.as.app S).toNatTrans.app k =
        (π.app S).toFunctor.map k.fst.iso.hom ≫
          (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom := by
    intro S k
    simp only [ηPullToSubcone, coneToG, toCone, toPres, Iso.trans_hom, Iso.symm_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      hcomm toG u S, hcomm i q S, eqToHom_refl]
    change 𝟙 _ ≫ (𝟙 _ ≫ (π.app S).toFunctor.map k.fst.iso.hom ≫ 𝟙 _ ≫
        (θ.hom.as.app S).toNatTrans.app k.fst.snd) ≫ k.iso.hom =
      (π.app S).toFunctor.map k.fst.iso.hom ≫ (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom
    simp only [Category.id_comp, Category.assoc]
  have hηPullToPres_app : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct toG u).obj S),
      (ηPullToPres.hom.as.app S).toNatTrans.app k = k.iso.hom := by
    intro S k
    simp only [ηPullToPres, Iso.trans_hom, hcomp_as S,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.associator_hom_app, hcomm toG u S, eqToHom_refl]
    change 𝟙 _ ≫ k.iso.hom = k.iso.hom
    exact Category.id_comp _
  -- Construct `cell : a ≫ c ≅ b ≫ d`
  have hcell_w :
      e₁.hom ▷ π ≫ (α_ (b ≫ d) (TauCeti.Stack.twoFiberProduct.fst π u) π).hom ≫
          (b ≫ d) ◁ (TauCeti.Stack.twoFiberProduct.iso π u).hom ≫
          (α_ (b ≫ d) (TauCeti.Stack.twoFiberProduct.snd π u) u).inv =
        (α_ (a ≫ c) (TauCeti.Stack.twoFiberProduct.fst π u) π).hom ≫
          (a ≫ c) ◁ (TauCeti.Stack.twoFiberProduct.iso π u).hom ≫
          (α_ (a ≫ c) (TauCeti.Stack.twoFiberProduct.snd π u) u).inv ≫
          e₂.hom ▷ u := by
    ext S k
    simp only [hcomp_as S,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      he₁_app S k, he₂_app S k,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      eqToHom_refl]
    have hbd_iso :
        (((b ≫ d).app S).toFunctor.obj k).iso.hom =
          (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom := by
      change (ηPres.hom.as.app S).toNatTrans.app ((b.app S).toFunctor.obj k) = _
      rw [hηPres_app S ((b.app S).toFunctor.obj k)]
      change (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫
          (ηPullToPres.hom.as.app S).toNatTrans.app k = _
      rw [hηPullToPres_app S k]
    have hac_iso :
        (((a ≫ c).app S).toFunctor.obj k).iso.hom =
          (π.app S).toFunctor.map k.fst.iso.hom ≫
            (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom := by
      change (ηSubcone.hom.as.app S).toNatTrans.app ((a.app S).toFunctor.obj k) = _
      rw [hηSubcone_app S ((a.app S).toFunctor.obj k)]
      change (ηPullToSubcone.hom.as.app S).toNatTrans.app k = _
      exact hηPullToSubcone_app S k
    rw [hbd_iso, hac_iso]
    change (π.app S).toFunctor.map k.fst.iso.hom ≫ 𝟙 _ ≫
        ((θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom) ≫ 𝟙 _ =
      𝟙 _ ≫ ((π.app S).toFunctor.map k.fst.iso.hom ≫
        (θ.hom.as.app S).toNatTrans.app k.fst.snd ≫ k.iso.hom) ≫
        𝟙 _ ≫ (u.app S).toFunctor.map (𝟙 k.snd)
    rw [(u.app S).toFunctor.map_id]
    simp only [Category.id_comp, Category.comp_id]
  let cell : a ≫ c ≅ b ≫ d := TauCeti.Stack.twoFiberProduct.isoMk π u e₁ e₂ hcell_w
  let L : StackInGroupoids.Hom (twoFibreProductStack toG u) (twoFibreProductStack c d) :=
    twoFibreProductLift c d a b cell
  refine ⟨L, ?_, ⟨twoFibreProductLift_fstIso c d a b cell⟩,
    ⟨twoFibreProductLift_sndIso c d a b cell⟩⟩
  -- Prove L.IsFiberwiseEquiv using the categorical pullback comparison on each fibre
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let S : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op T)
  let iS := (i.app S).toFunctor
  let qS := (q.app S).toFunctor
  let πS := (π.app S).toFunctor
  let ρS := (ρ.app S).toFunctor
  let uS := (u.app S).toFunctor
  let θS : qS ⋙ πS ≅ ρS :=
    { hom := (θ.hom.as.app S).toNatTrans
      inv := (θ.inv.as.app S).toNatTrans
      hom_inv_id := by
        have h := congrArg (fun m : (q ≫ π) ⟶ (q ≫ π) => (m.as.app S).toNatTrans) θ.hom_inv_id
        simp only [hcomp_as S, hid_as S,
          Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun m : ρ ⟶ ρ => (m.as.app S).toNatTrans) θ.inv_hom_id
        change (θ.inv.as.app S).toNatTrans ≫ (θ.hom.as.app S).toNatTrans = 𝟙 ρS
        simpa only [hcomp_as S, hid_as S,
          Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] using h }
  let cF := pullbackLeftMap iS πS uS
  let dF := pullbackRightMap qS πS ρS θS uS
  have hc_obj_iso : ∀ x : (TauCeti.Stack.twoFiberProduct toC u).obj S,
      ((c.app S).toFunctor.obj x).iso.hom = x.iso.hom := fun x =>
    hηSubcone_app S x
  have hd_obj_iso : ∀ y : (TauCeti.Stack.twoFiberProduct ρ u).obj S,
      ((d.app S).toFunctor.obj y).iso.hom = θS.hom.app y.fst ≫ y.iso.hom := fun y =>
    hηPres_app S y
  let ec : (c.app S).toFunctor ≅ cF :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change πS.map (𝟙 _) ≫ x.iso.hom = ((c.app S).toFunctor.obj x).iso.hom ≫ uS.map (𝟙 _)
        rw [πS.map_id, uS.map_id, Category.id_comp, Category.comp_id, hc_obj_iso x]))
      (fun f => by
        apply CategoricalPullback.hom_ext
        · change iS.map f.fst ≫ 𝟙 _ = 𝟙 _ ≫ iS.map f.fst
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let ed : (d.app S).toFunctor ≅ dF :=
    NatIso.ofComponents
      (fun y => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change πS.map (𝟙 _) ≫ (θS.hom.app y.fst ≫ y.iso.hom) =
          ((d.app S).toFunctor.obj y).iso.hom ≫ uS.map (𝟙 _)
        rw [πS.map_id, uS.map_id, Category.id_comp, Category.comp_id, hd_obj_iso y]))
      (fun f => by
        apply CategoricalPullback.hom_ext
        · change qS.map f.fst ≫ 𝟙 _ = 𝟙 _ ≫ qS.map f.fst
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let Φ := categoricalPullbackCongr ec ed
  have : Φ.IsEquivalence := isEquivalence_categoricalPullbackCongr ec ed
  let F := pullbackComparisonFunctor iS qS πS ρS θS uS
  have hF : F.IsEquivalence := isEquivalence_pullbackComparisonFunctor iS qS πS ρS θS uS
  have ha_iso : ∀ x : (TauCeti.Stack.twoFiberProduct toG u).obj S,
      ((a.app S).toFunctor.obj x).iso.hom =
        πS.map x.fst.iso.hom ≫ θS.hom.app x.fst.snd ≫ x.iso.hom := fun x =>
    hηPullToSubcone_app S x
  have hb_iso : ∀ x : (TauCeti.Stack.twoFiberProduct toG u).obj S,
      ((b.app S).toFunctor.obj x).iso.hom = x.iso.hom := fun x =>
    hηPullToPres_app S x
  let compIso : (L.app S).toFunctor ⋙ Φ ≅ F :=
    NatIso.ofComponents
      (fun x =>
        let eL : (((L.app S).toFunctor ⋙ Φ).obj x).fst ≅ (F.obj x).fst :=
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change (iS ⋙ πS).map (𝟙 _) ≫ (πS.map x.fst.iso.hom ≫ θS.hom.app x.fst.snd ≫ x.iso.hom) =
              ((a.app S).toFunctor.obj x).iso.hom ≫ uS.map (𝟙 _)
            rw [(iS ⋙ πS).map_id, uS.map_id, Category.id_comp, Category.comp_id, ha_iso x])
        let eR : (((L.app S).toFunctor ⋙ Φ).obj x).snd ≅ (F.obj x).snd :=
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change ρS.map (𝟙 _) ≫ x.iso.hom = ((b.app S).toFunctor.obj x).iso.hom ≫ uS.map (𝟙 _)
            rw [ρS.map_id, uS.map_id, Category.id_comp, Category.comp_id, hb_iso x])
        CategoricalPullback.mkIso eL eR (by
          apply CategoricalPullback.hom_ext
          · change iS.map (𝟙 _) ≫ x.fst.iso.hom =
              (𝟙 _ ≫ (e₁.hom.as.app S).toNatTrans.app x ≫ 𝟙 _) ≫ qS.map (𝟙 _)
            rw [iS.map_id, qS.map_id, he₁_app S x]
            simp only [Category.id_comp, Category.comp_id]
            exact (Category.comp_id _).symm
          · change 𝟙 x.snd ≫ 𝟙 x.snd =
              (𝟙 _ ≫ (e₂.hom.as.app S).toNatTrans.app x ≫ 𝟙 _) ≫ 𝟙 x.snd
            rw [he₂_app S x]
            simp only [Category.id_comp, Category.comp_id]
            exact (Category.comp_id _).symm))
      (fun f => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · change f.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.fst
            exact (Category.comp_id _).trans (Category.id_comp _).symm
          · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
            exact (Category.comp_id _).trans (Category.id_comp _).symm
        · apply CategoricalPullback.hom_ext
          · change f.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.snd
            exact (Category.comp_id _).trans (Category.id_comp _).symm
          · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : ((L.app S).toFunctor ⋙ Φ).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso compIso).mpr hF
  exact Functor.isEquivalence_of_comp_right (L.app S).toFunctor Φ

end HodgeAtoms.Stack
