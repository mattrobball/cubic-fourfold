module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

local notation "scalarAction(" q ", " p ", " γ ", " T ", " s ")" =>
  scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor

set_option hygiene false in
local notation "scalarActAt(" B ", " E ", " q ", " p ", " γ ", " T ", " s ")" =>
  scalarSectionOnTest (S := S) (X := B) (Z := E) q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor


/-- The associativity pentagon written through a name `m` for the scalar action is the
pentagon for the action written out, for any section and action maps. -/
private theorem pentagonBridge {F G : SchPseudofunctor.{u}} (γ : F ⟶ G)
    (sec : ∀ (T : Scheme.{u}) (_ : Γ(T, ⊤)), G.obj ⟨op T⟩ ⥤ F.obj ⟨op T⟩)
    (m : ∀ (T : Scheme.{u}) (_ : Γ(T, ⊤)), G.obj ⟨op T⟩ ⥤ G.obj ⟨op T⟩)
    (hm : m = fun T s => sec T s ⋙ atTest(γ, T))
    (assocIsoM : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), m T (s * t) ≅ m T t ⋙ m T s)
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
      sec T (s * t) ⋙ atTest(γ, T) ≅
        (sec T t ⋙ atTest(γ, T)) ⋙ (sec T s ⋙ atTest(γ, T)))
    (hA : HEq assocIsoM assocIso)
    (h : ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (assocIsoM T r (s * t)).hom.app z ≫ (m T r).map ((assocIsoM T s t).hom.app z) =
        eqToHom (congrArg (fun c => (m T c).obj z) (mul_assoc r s t).symm) ≫
          (assocIsoM T (r * s) t).hom.app z ≫ (assocIsoM T r s).hom.app ((m T t).obj z)) :
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (assocIso T r (s * t)).hom.app z ≫
        (sec T r ⋙ atTest(γ, T)).map ((assocIso T s t).hom.app z) =
      eqToHom (congrArg (fun c => (sec T c ⋙ atTest(γ, T)).obj z) (mul_assoc r s t).symm) ≫
        (assocIso T (r * s) t).hom.app z ≫
          (assocIso T r s).hom.app ((sec T t ⋙ atTest(γ, T)).obj z) := by
  subst hm
  cases eq_of_heq hA
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem scalarActionPullbackAt_snd_comp_over {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g)
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (restrictSection :
      restriction((twoFibreProductStack q g).toSchPseudofunctor, f) ⋙
        scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T' (f.appTop s) ≅
      scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙
        restriction(actionDomain Y (twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY, f))
    (z : fibre(twoFibreProductStack q g, T))
    (hSec : ((restrictSection.hom.app z).snd).snd = 𝟙 _) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let u := restriction(W.toSchPseudofunctor, f)
    let uY := restriction(Y.toSchPseudofunctor, f)
    (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s restrictSection z).snd ≫
      uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s z) =
    scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' (f.appTop s) (u.obj z) := by
  intro W qY u uY
  let x := (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).obj z
  have hNatComp : ∀ {K L M : SchPseudofunctor.{u}} (α : K ⟶ L) (β : L ⟶ M)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ : a ⟶ b) (y : K.obj a),
      ((α ≫ β).naturality φ).hom.toNatTrans.app y =
        (β.app b).toFunctor.map ((α.naturality φ).hom.toNatTrans.app y) ≫
          (β.naturality φ).hom.toNatTrans.app ((α.app a).toFunctor.obj y) := by
    intro K L M α β a b φ y
    simp
  have hSndNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : H ⟶ G)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ : a ⟶ b) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).naturality φ).hom.toNatTrans.app y = 𝟙 _ := by
    intro F G H α β a b φ y
    rfl
  have hMod := congrArg (fun t => t.toNatTrans.app x) (aYOver.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hMod
  rw [hNatComp, hNatComp, hSndNat, hSndNat, hSndNat] at hMod
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.comp_id] at hMod
  have hNat := (aYOver.hom.as.app ⟨op T'⟩).toNatTrans.naturality (restrictSection.hom.app z)
  have hSnd : (atTest(TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY) qY ≫ qY, T')).map
      (restrictSection.hom.app z) = 𝟙 _ := by
    change ((restrictSection.hom.app z).snd).snd = 𝟙 _
    rw [hSec]
  rw [hSnd, Category.comp_id] at hNat
  have hCompSnd : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).snd = α.snd ≫ β.snd := fun _ _ => rfl
  dsimp only [scalarActionPullbackAt, scalarOverAt]
  rw [hCompSnd, Category.assoc]
  have hMod' : ((aY.naturality f.op.toLoc).hom.toNatTrans.app x).snd ≫
        uY.map ((aYOver.hom.as.app ⟨op T⟩).toNatTrans.app x) =
      (aYOver.hom.as.app ⟨op T'⟩).toNatTrans.app
        (((actionDomain Y W qY pY).map f.op.toLoc).toFunctor.obj x) := hMod.symm
  rw [hMod']
  exact hNat

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_unit_restriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ scalarActAt(Y, W, qY, pY, aY, T, 1))
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) →
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (z : fibre(W, T)), (((restrictSection f s).hom.app z).snd).snd = 𝟙 _) →
      (∀ (T : Scheme.{u}) (z : fibre(W, T)),
        atTest(qY, T).map ((unitIso T).hom.app z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 1 z = 𝟙 _) →
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (z : fibre(W, T)),
        let u := restriction(W.toSchPseudofunctor, f)
        let pullAction := fun s : Γ(T, ⊤) =>
          scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s (restrictSection f s)
        (unitIso T').hom.app (u.obj z) ≫
          eqToHom (congrArg (fun c => scalarActAt(Y, W, qY, pY, aY, T', c).obj (u.obj z))
            (map_one f.appTop.hom).symm) ≫ pullAction 1 z = u.map ((unitIso T).hom.app z) := by
  intro W qY first unitIso restrictSection mProj hPullback hSection hUnitOver hUnitFst T T' f z
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) => scalarActAt(Y, W, qY, pY, aY, T, s)
  let u := restriction(W.toSchPseudofunctor, f)
  let uZ := restriction(Z.toSchPseudofunctor, f)
  let uY := restriction(Y.toSchPseudofunctor, f)
  have hFstComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).fst = α.fst ≫ β.fst := fun _ _ => rfl
  have hSndComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).snd = α.snd ≫ β.snd := fun _ _ => rfl
  have hEqMProj : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).fst ≫ (mProj T' c₂).hom.app w' =
        (mProj T' c₁).hom.app w' ≫ eqToHom (congrArg (fun c => (A.m T' c).obj w'.fst) h) := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.id_comp _
  have hEqOver : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).snd ≫
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₂ w' =
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₁ w' := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl]
    exact Category.id_comp _
  dsimp only
  apply CategoricalPullback.hom_ext
  · have : IsIso (uZ.map ((mProj T 1).hom.app z)) := CategoryTheory.Functor.map_isIso uZ _
    apply (cancel_mono (uZ.map ((mProj T 1).hom.app z))).mp
    have hRHS : (u.map ((unitIso T).hom.app z)).fst ≫ uZ.map ((mProj T 1).hom.app z) =
        uZ.map ((A.unitIso T).hom.app z.fst) := by
      change uZ.map (((unitIso T).hom.app z).fst) ≫ uZ.map ((mProj T 1).hom.app z) = _
      rw [← CategoryTheory.Functor.map_comp]
      exact congrArg uZ.map (hUnitFst T z)
    rw [hFstComp, hFstComp, hRHS, Category.assoc, Category.assoc, hPullback f 1 z]
    rw [reassoc_of% (hEqMProj (map_one f.appTop.hom).symm (u.obj z))]
    have hF' : ((unitIso T').hom.app (u.obj z)).fst ≫ (mProj T' 1).hom.app (u.obj z) =
        (A.unitIso T').hom.app (uZ.obj z.fst) := hUnitFst T' (u.obj z)
    rw [reassoc_of% hF']
    exact A.coherence.2.2.2.2.2.2.2.1 f z.fst
  · let x := (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 1).obj z
    have hIsoOver : IsIso (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 1 z) :=
      ⟨(aYOver.inv.as.app ⟨op T⟩).toNatTrans.app x,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x) aYOver.hom_inv_id,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x) aYOver.inv_hom_id⟩
    have : IsIso (uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 1 z)) :=
      CategoryTheory.Functor.map_isIso uY _
    apply (cancel_mono
      (uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 1 z))).mp
    have hRHS : (u.map ((unitIso T).hom.app z)).snd ≫
        uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 1 z) = 𝟙 _ := by
      change uY.map (((unitIso T).hom.app z).snd) ≫ _ = _
      rw [← CategoryTheory.Functor.map_comp]
      exact (congrArg uY.map (hUnitOver T z)).trans (CategoryTheory.Functor.map_id uY _)
    rw [hSndComp, hSndComp, hRHS, Category.assoc, Category.assoc,
      scalarActionPullbackAt_snd_comp_over g pY aY aYOver f 1 (restrictSection f 1) z
        (hSection f 1 z),
      hEqOver (map_one f.appTop.hom).symm (u.obj z)]
    exact hUnitOver T' (u.obj z)

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_zero_restriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (eY : Y.toSchPseudofunctor ⟶ (twoFibreProductStack q g).toSchPseudofunctor)
    (eYOver : eY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅ 𝟙 Y.toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (zeroIso : ∀ (T : Scheme.{u}), scalarActAt(Y, W, qY, pY, aY, T, 0) ≅ atTest(qY, T) ⋙ atTest(eY, T))
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (eProj : eY ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) →
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (z : fibre(W, T)), (((restrictSection f s).hom.app z).snd).snd = 𝟙 _) →
      (∀ (T : Scheme.{u}) (z : fibre(W, T)),
        atTest(qY, T).map ((zeroIso T).hom.app z) ≫
          (eYOver.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj z) =
            scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 0 z) →
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (z : fibre(W, T)),
        let u := restriction(W.toSchPseudofunctor, f)
        let pullAction := scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f 0
          (restrictSection f 0) z
        eqToHom (congrArg (fun c => scalarActAt(Y, W, qY, pY, aY, T', c).obj (u.obj z))
            (map_zero f.appTop.hom).symm) ≫ pullAction ≫ u.map ((zeroIso T).hom.app z) =
          (zeroIso T').hom.app (u.obj z) ≫
            ((qY ≫ eY).naturality f.op.toLoc).hom.toNatTrans.app z := by
  intro W qY first zeroIso restrictSection eProj mProj hPullback hSection hZeroOver hZeroFst T T' f z
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) => scalarActAt(Y, W, qY, pY, aY, T, s)
  let u := restriction(W.toSchPseudofunctor, f)
  let uZ := restriction(Z.toSchPseudofunctor, f)
  let uY := restriction(Y.toSchPseudofunctor, f)
  have hFstComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).fst = α.fst ≫ β.fst := fun _ _ => rfl
  have hSndComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).snd = α.snd ≫ β.snd := fun _ _ => rfl
  have hNatComp : ∀ {K L M : SchPseudofunctor.{u}} (α : K ⟶ L) (β : L ⟶ M)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ : a ⟶ b) (y : K.obj a),
      ((α ≫ β).naturality φ).hom.toNatTrans.app y =
        (β.app b).toFunctor.map ((α.naturality φ).hom.toNatTrans.app y) ≫
          (β.naturality φ).hom.toNatTrans.app ((α.app a).toFunctor.obj y) := by
    intro K L M α β a b φ y
    simp
  have hFstNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : H ⟶ G)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ : a ⟶ b) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).naturality φ).hom.toNatTrans.app y = 𝟙 _ := by
    intro F G H α β a b φ y
    rfl
  have hSndNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : H ⟶ G)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ : a ⟶ b) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).naturality φ).hom.toNatTrans.app y = 𝟙 _ := by
    intro F G H α β a b φ y
    rfl
  have hEqMProj : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).fst ≫ (mProj T' c₂).hom.app w' =
        (mProj T' c₁).hom.app w' ≫ eqToHom (congrArg (fun c => (A.m T' c).obj w'.fst) h) := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.id_comp _
  have hEqOver : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).snd ≫
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₂ w' =
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₁ w' := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl]
    exact Category.id_comp _
  have hQYE : ((qY ≫ eY).naturality f.op.toLoc).hom.toNatTrans.app z =
      (eY.naturality f.op.toLoc).hom.toNatTrans.app z.snd := by
    rw [hNatComp, hSndNat, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  dsimp only
  apply CategoricalPullback.hom_ext
  · have hIsoEProj : IsIso ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) :=
      ⟨(eProj.inv.as.app ⟨op T⟩).toNatTrans.app z.snd,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z.snd) eProj.hom_inv_id,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z.snd) eProj.inv_hom_id⟩
    have : IsIso (uZ.map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd)) :=
      CategoryTheory.Functor.map_isIso uZ _
    apply (cancel_mono (uZ.map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd))).mp
    have hEMod := congrArg (fun t => t.toNatTrans.app z.snd) (eProj.hom.as.naturality f.op.toLoc)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
      Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hEMod
    rw [hNatComp eY first, hFstNat] at hEMod
    erw [Category.comp_id] at hEMod
    have hEMod' : ((eY.naturality f.op.toLoc).hom.toNatTrans.app z.snd).fst ≫
          uZ.map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) =
        (eProj.hom.as.app ⟨op T'⟩).toNatTrans.app (uY.obj z.snd) ≫
          ((g ≫ A.zeroSection).naturality f.op.toLoc).hom.toNatTrans.app z.snd := hEMod.symm
    have hMid : ((q ≫ A.zeroSection).naturality f.op.toLoc).hom.toNatTrans.app z.fst ≫
          uZ.map (atTest(A.zeroSection, T).map z.iso.hom) =
        atTest(A.zeroSection, T').map (u.obj z).iso.hom ≫
          ((g ≫ A.zeroSection).naturality f.op.toLoc).hom.toNatTrans.app z.snd := by
      have hNatZ := (A.zeroSection.naturality f.op.toLoc).hom.toNatTrans.naturality z.iso.hom
      rw [hNatComp q A.zeroSection, hNatComp g A.zeroSection]
      have hIso : (u.obj z).iso.hom =
          (q.naturality f.op.toLoc).hom.toNatTrans.app z.fst ≫
            restriction(X.toSchPseudofunctor, f).map z.iso.hom ≫
            (g.naturality f.op.toLoc).inv.toNatTrans.app z.snd := by
        change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q g f.op).obj z).iso.hom = _
        rfl
      rw [hIso, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc]
      have hCancel :
          atTest(A.zeroSection, T').map ((g.naturality f.op.toLoc).inv.toNatTrans.app z.snd) ≫
            atTest(A.zeroSection, T').map ((g.naturality f.op.toLoc).hom.toNatTrans.app z.snd) =
          𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp]
        have hg : (g.naturality f.op.toLoc).inv.toNatTrans.app z.snd ≫
            (g.naturality f.op.toLoc).hom.toNatTrans.app z.snd = 𝟙 _ :=
          congrArg (fun t => t.toNatTrans.app z.snd) (g.naturality f.op.toLoc).inv_hom_id
        rw [hg, CategoryTheory.Functor.map_id]
      rw [Category.assoc, reassoc_of% hCancel]
      have hNatZ' : atTest(A.zeroSection, T').map
            (restriction(X.toSchPseudofunctor, f).map z.iso.hom) ≫
            (A.zeroSection.naturality f.op.toLoc).hom.toNatTrans.app (atTest(g, T).obj z.snd) =
          (A.zeroSection.naturality f.op.toLoc).hom.toNatTrans.app (atTest(q, T).obj z.fst) ≫
            uZ.map (atTest(A.zeroSection, T).map z.iso.hom) := hNatZ
      rw [hNatZ']
    rw [hFstComp, hFstComp, hFstComp, hQYE, Category.assoc, Category.assoc]
    have hL1 : (u.map ((zeroIso T).hom.app z)).fst ≫
          uZ.map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) =
        uZ.map ((mProj T 0).hom.app z) ≫ uZ.map ((A.zeroIso T).hom.app z.fst) ≫
          uZ.map (atTest(A.zeroSection, T).map z.iso.hom) := by
      change uZ.map (((zeroIso T).hom.app z).fst) ≫ _ = _
      rw [← CategoryTheory.Functor.map_comp]
      have hZ0 : ((zeroIso T).hom.app z).fst ≫ (eProj.hom.as.app ⟨op T⟩).toNatTrans.app z.snd =
          (mProj T 0).hom.app z ≫ (A.zeroIso T).hom.app z.fst ≫
            atTest(A.zeroSection, T).map z.iso.hom := hZeroFst T z
      rw [hZ0, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rw [hL1, reassoc_of% (hPullback f 0 z),
      reassoc_of% (hEqMProj (map_zero f.appTop.hom).symm (u.obj z))]
    have hAZ := A.coherence.2.2.2.2.2.2.2.2.1 f z.fst
    rw [Category.assoc, reassoc_of% hAZ, hMid, hEMod']
    have hF' : ((zeroIso T').hom.app (u.obj z)).fst ≫
          (eProj.hom.as.app ⟨op T'⟩).toNatTrans.app (uY.obj z.snd) =
        (mProj T' 0).hom.app (u.obj z) ≫ (A.zeroIso T').hom.app (uZ.obj z.fst) ≫
          atTest(A.zeroSection, T').map (u.obj z).iso.hom := hZeroFst T' (u.obj z)
    rw [reassoc_of% hF']
  · have hIsoEYOver : IsIso ((eYOver.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) :=
      ⟨(eYOver.inv.as.app ⟨op T⟩).toNatTrans.app z.snd,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z.snd) eYOver.hom_inv_id,
        congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z.snd) eYOver.inv_hom_id⟩
    have : IsIso (uY.map ((eYOver.hom.as.app ⟨op T⟩).toNatTrans.app z.snd)) :=
      CategoryTheory.Functor.map_isIso uY _
    apply (cancel_mono (uY.map ((eYOver.hom.as.app ⟨op T⟩).toNatTrans.app z.snd))).mp
    have hEYMod := congrArg (fun t => t.toNatTrans.app z.snd) (eYOver.hom.as.naturality f.op.toLoc)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
      Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hEYMod
    rw [hNatComp eY qY, hSndNat] at hEYMod
    have hIdNat : ((𝟙 Y.toSchPseudofunctor :
        Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor).naturality f.op.toLoc).hom.toNatTrans.app z.snd =
        𝟙 _ := by
      simp
      rfl
    rw [hIdNat] at hEYMod
    erw [Category.comp_id, Category.comp_id] at hEYMod
    have hEYMod' : ((eY.naturality f.op.toLoc).hom.toNatTrans.app z.snd).snd ≫
          uY.map ((eYOver.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) =
        (eYOver.hom.as.app ⟨op T'⟩).toNatTrans.app (uY.obj z.snd) := hEYMod.symm
    rw [hSndComp, hSndComp, hSndComp, hQYE, Category.assoc, Category.assoc]
    have hL1 : (u.map ((zeroIso T).hom.app z)).snd ≫
          uY.map ((eYOver.hom.as.app ⟨op T⟩).toNatTrans.app z.snd) =
        uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T 0 z) := by
      change uY.map (((zeroIso T).hom.app z).snd) ≫ _ = _
      rw [← CategoryTheory.Functor.map_comp]
      exact congrArg uY.map (hZeroOver T z)
    rw [hL1,
      scalarActionPullbackAt_snd_comp_over g pY aY aYOver f 0 (restrictSection f 0) z
        (hSection f 0 z),
      hEqOver (map_zero f.appTop.hom).symm (u.obj z),
      Category.assoc, hEYMod']
    exact (hZeroOver T' (u.obj z)).symm

/-- Pasting a natural comparison of sections with a natural comparison of actions gives a
natural map, for arbitrary functors. -/
private theorem pullbackNatGen {Zc Dc Zc' Dc' : Type*} [Category Zc] [Category Dc] [Category Zc']
    [Category Dc'] (sec : Zc ⥤ Dc) (sec' : Zc' ⥤ Dc') (act : Dc ⥤ Zc) (act' : Dc' ⥤ Zc')
    (uZ : Zc ⥤ Zc') (uD : Dc ⥤ Dc') (c : uZ ⋙ sec' ⟶ sec ⋙ uD) (n : uD ⋙ act' ⟶ act ⋙ uZ)
    {z₁ z₂ : Zc} (φ : z₁ ⟶ z₂) :
    (act'.map (c.app z₁) ≫ n.app (sec.obj z₁)) ≫ uZ.map (act.map (sec.map φ)) =
      act'.map (sec'.map (uZ.map φ)) ≫ (act'.map (c.app z₂) ≫ n.app (sec.obj z₂)) := by
  have h1 := c.naturality φ
  have h2 := n.naturality (sec.map φ)
  simp only [Functor.comp_map] at h1 h2
  rw [Category.assoc, ← h2, ← Category.assoc, ← act'.map_comp, ← h1, act'.map_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the restriction comparison of the action in the object. -/
theorem scalarActionPullbackAt_naturality {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p) {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    {z₁ z₂ : fibre(Z, T)} (φ : z₁ ⟶ z₂) :
    scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
        (A.restrictSection f s) z₁ ≫
      restriction(Z.toSchPseudofunctor, f).map ((A.m T s).map φ) =
    (A.m T' (f.appTop s)).map (restriction(Z.toSchPseudofunctor, f).map φ) ≫
      scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
        (A.restrictSection f s) z₂ :=
  pullbackNatGen (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s)
    (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T' (f.appTop s))
    atTest(A.action, T) atTest(A.action, T') restriction(Z.toSchPseudofunctor, f)
    restriction(actionDomain X Z q p, f) (A.restrictSection f s).hom
    (A.action.naturality f.op.toLoc).hom.toNatTrans φ

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the restriction comparison of an action in the object, for any action and any
restriction comparison of scalar sections. -/
theorem scalarActionPullbackAt_naturality_gen {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (action : actionDomain X Z q p ⟶ Z.toSchPseudofunctor) {T T' : Scheme.{u}} (f : T' ⟶ T)
    (s : Γ(T, ⊤))
    (comparison : restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest q p T' (f.appTop s) ≅
      scalarSectionOnTest q p T s ⋙ restriction(actionDomain X Z q p, f))
    {z₁ z₂ : fibre(Z, T)} (φ : z₁ ⟶ z₂) :
    scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p action f s comparison z₁ ≫
      restriction(Z.toSchPseudofunctor, f).map
        ((scalarSectionOnTest q p T s ⋙ atTest(action, T)).map φ) =
    (scalarSectionOnTest q p T' (f.appTop s) ⋙ atTest(action, T')).map
        (restriction(Z.toSchPseudofunctor, f).map φ) ≫
      scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p action f s comparison z₂ :=
  pullbackNatGen (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s)
    (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T' (f.appTop s))
    atTest(action, T) atTest(action, T') restriction(Z.toSchPseudofunctor, f)
    restriction(actionDomain X Z q p, f) comparison.hom
    (action.naturality f.op.toLoc).hom.toNatTrans φ

set_option backward.isDefEq.respectTransparency false in
/-- First component of the multiplication restriction law. -/
private theorem pullback_assoc_restriction_fst {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s * t) ≅
          scalarActAt(Y, W, qY, pY, aY, T, t) ⋙ scalarActAt(Y, W, qY, pY, aY, T, s))
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) →
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (z : fibre(W, T)), (((restrictSection f s).hom.app z).snd).snd = 𝟙 _) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((assocIso T s t).hom.app z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s
            (scalarActAt(Y, W, qY, pY, aY, T, t).obj z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z =
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T (s * t) z) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app (scalarActAt(Y, W, qY, pY, aY, T, t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w)) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        let u := restriction(W.toSchPseudofunctor, f)
        let pullAction := fun s : Γ(T, ⊤) =>
          scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s (restrictSection f s)
        ((assocIso T' (f.appTop s) (f.appTop t)).hom.app (u.obj z) ≫
          scalarActAt(Y, W, qY, pY, aY, T', f.appTop s).map (pullAction t z) ≫
          pullAction s (scalarActAt(Y, W, qY, pY, aY, T, t).obj z)).fst =
        (eqToHom (congrArg (fun c => scalarActAt(Y, W, qY, pY, aY, T', c).obj (u.obj z))
          (map_mul f.appTop.hom s t).symm) ≫ pullAction (s * t) z ≫
            u.map ((assocIso T s t).hom.app z)).fst := by
  intro W qY first assocIso restrictSection mProj hPullback hSection hAssocOver hAssocFst T T' f s t z
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) => scalarActAt(Y, W, qY, pY, aY, T, s)
  let u := restriction(W.toSchPseudofunctor, f)
  let uZ := restriction(Z.toSchPseudofunctor, f)
  let uY := restriction(Y.toSchPseudofunctor, f)
  have hFstComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).fst = α.fst ≫ β.fst := fun _ _ => rfl
  have hSndComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).snd = α.snd ≫ β.snd := fun _ _ => rfl
  have hEqMProj : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).fst ≫ (mProj T' c₂).hom.app w' =
        (mProj T' c₁).hom.app w' ≫ eqToHom (congrArg (fun c => (A.m T' c).obj w'.fst) h) := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.id_comp _
  have hEqOver : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).snd ≫
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₂ w' =
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₁ w' := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl]
    exact Category.id_comp _
  dsimp only
  have : IsIso (uZ.map ((mProj T s).hom.app ((m T t).obj z) ≫
      (A.m T s).map ((mProj T t).hom.app z))) := CategoryTheory.Functor.map_isIso uZ _
  apply (cancel_mono (uZ.map ((mProj T s).hom.app ((m T t).obj z) ≫
    (A.m T s).map ((mProj T t).hom.app z)))).mp
  have hNatPullZ := fun {z₁ z₂ : fibre(Z, T)} (φ : z₁ ⟶ z₂) =>
    scalarActionPullbackAt_naturality A f s φ
  have hNatMProj : ((m T' (f.appTop s)).map
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f t
          (restrictSection f t) z)).fst ≫
        (mProj T' (f.appTop s)).hom.app (u.obj ((m T t).obj z)) =
      (mProj T' (f.appTop s)).hom.app ((m T' (f.appTop t)).obj (u.obj z)) ≫
        (A.m T' (f.appTop s)).map
          (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f t
            (restrictSection f t) z).fst :=
    (mProj T' (f.appTop s)).hom.naturality
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f t (restrictSection f t) z)
  -- The pasting argument, in an arbitrary category: no unfolding of fibres is needed.
  have hPaste : ∀ {D : Type (u + 1)} [Category.{u} D]
      {O₀ O₀' O₁ O₂ O₃ O₄ P₁ P₂ P₃ P₄ Q Q₂ Q₃ R₁ R₂ : D}
      {a : O₀ ⟶ O₁} {b : O₁ ⟶ O₂} {c : O₂ ⟶ O₃} {d : O₃ ⟶ O₄} {e : O₀ ⟶ P₁} {p : P₁ ⟶ P₂}
      {w : P₂ ⟶ O₃} {d₁ : O₃ ⟶ Q} {d₂ : Q ⟶ O₄} {c' : O₂ ⟶ Q₂} {k : Q₂ ⟶ Q} {n : Q₂ ⟶ Q₃}
      {k₂ : Q₃ ⟶ O₄} {c'' : O₁ ⟶ R₁} {b' : R₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {b₂ : R₂ ⟶ Q₃}
      {v : O₀ ⟶ P₄} {y : P₄ ⟶ R₂} {w₁ : P₂ ⟶ P₃} {w₂ : P₃ ⟶ O₄} {p₁ : P₁ ⟶ O₀'}
      {e₂ : P₄ ⟶ O₀'} {p₂ : O₀' ⟶ P₃},
      d = d₁ ≫ d₂ → c ≫ d₁ = c' ≫ k → k ≫ d₂ = n ≫ k₂ → b ≫ c' = c'' ≫ b' →
      b' ≫ n = r ≫ b₂ → a ≫ c'' ≫ r = v ≫ y → w ≫ d = w₁ ≫ w₂ → p ≫ w₁ = p₁ ≫ p₂ →
      e ≫ p₁ = v ≫ e₂ → y ≫ b₂ ≫ k₂ = e₂ ≫ p₂ ≫ w₂ →
      (a ≫ b ≫ c) ≫ d = (e ≫ p ≫ w) ≫ d := by
    intro D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e p w d₁ d₂ c' k n k₂ c'' b' r b₂ v y w₁ w₂ p₁ e₂ p₂
      hd h1 h2 h3 h4 h5 h6 h7 h8 h9
    calc (a ≫ b ≫ c) ≫ d = a ≫ b ≫ (c ≫ d₁) ≫ d₂ := by simp only [hd, Category.assoc]
      _ = a ≫ (b ≫ c') ≫ (k ≫ d₂) := by rw [h1]; simp only [Category.assoc]
      _ = a ≫ c'' ≫ (b' ≫ n) ≫ k₂ := by rw [h2, h3]; simp only [Category.assoc]
      _ = (a ≫ c'' ≫ r) ≫ b₂ ≫ k₂ := by rw [h4]; simp only [Category.assoc]
      _ = v ≫ (e₂ ≫ p₂ ≫ w₂) := by rw [h5, ← h9]; simp only [Category.assoc]
      _ = (e ≫ p₁) ≫ p₂ ≫ w₂ := by rw [h8]; simp only [Category.assoc]
      _ = e ≫ (p ≫ w₁) ≫ w₂ := by rw [h7]; simp only [Category.assoc]
      _ = (e ≫ p ≫ w) ≫ d := by rw [Category.assoc, Category.assoc, Category.assoc, h6]
  rw [hFstComp, hFstComp, hFstComp, hFstComp]
  -- Simplify RHS
  have hRHS1 : (u.map ((assocIso T s t).hom.app z)).fst ≫
        uZ.map ((mProj T s).hom.app ((m T t).obj z) ≫ (A.m T s).map ((mProj T t).hom.app z)) =
      uZ.map ((mProj T (s * t)).hom.app z) ≫ uZ.map ((A.assocIso T s t).hom.app z.fst) := by
    change uZ.map (((assocIso T s t).hom.app z).fst) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp]
    have hAF : ((assocIso T s t).hom.app z).fst ≫
          (mProj T s).hom.app ((m T t).obj z) ≫ (A.m T s).map ((mProj T t).hom.app z) =
        (mProj T (s * t)).hom.app z ≫ (A.assocIso T s t).hom.app z.fst :=
      (hAssocFst T s t z).symm
    rw [hAF, CategoryTheory.Functor.map_comp]
  have hAA := A.coherence.2.2.2.2.2.2.2.2.2 f s t z.fst
  have hNPZ : scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
        (A.restrictSection f s) ((m T t).obj z).fst ≫
      uZ.map ((A.m T s).map ((mProj T t).hom.app z)) =
    (A.m T' (f.appTop s)).map (uZ.map ((mProj T t).hom.app z)) ≫
      scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
        (A.restrictSection f s) ((A.m T t).obj z.fst) :=
    hNatPullZ ((mProj T t).hom.app z)
  have hStep : (A.m T' (f.appTop s)).map
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f t
          (restrictSection f t) z).fst ≫
      (A.m T' (f.appTop s)).map (uZ.map ((mProj T t).hom.app z)) =
      (A.m T' (f.appTop s)).map ((mProj T' (f.appTop t)).hom.app (u.obj z)) ≫
        (A.m T' (f.appTop s)).map
          (scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f t
            (A.restrictSection f t) z.fst) := by
    rw [← CategoryTheory.Functor.map_comp, hPullback f t z, CategoryTheory.Functor.map_comp]
  have hAF' : ((assocIso T' (f.appTop s) (f.appTop t)).hom.app (u.obj z)).fst ≫
        (mProj T' (f.appTop s)).hom.app ((m T' (f.appTop t)).obj (u.obj z)) ≫
        (A.m T' (f.appTop s)).map ((mProj T' (f.appTop t)).hom.app (u.obj z)) =
      (mProj T' (f.appTop s * f.appTop t)).hom.app (u.obj z) ≫
        (A.assocIso T' (f.appTop s) (f.appTop t)).hom.app (uZ.obj z.fst) :=
    (hAssocFst T' (f.appTop s) (f.appTop t) (u.obj z)).symm
  exact hPaste (CategoryTheory.Functor.map_comp uZ _ _) (hPullback f s ((m T t).obj z)) hNPZ
    hNatMProj hStep hAF' hRHS1 (hPullback f (s * t) z)
    (hEqMProj (map_mul f.appTop.hom s t).symm (u.obj z)) hAA

set_option backward.isDefEq.respectTransparency false in
/-- Second component of the multiplication restriction law. -/
private theorem pullback_assoc_restriction_snd {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s * t) ≅
          scalarActAt(Y, W, qY, pY, aY, T, t) ⋙ scalarActAt(Y, W, qY, pY, aY, T, s))
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) →
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (z : fibre(W, T)), (((restrictSection f s).hom.app z).snd).snd = 𝟙 _) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((assocIso T s t).hom.app z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s
            (scalarActAt(Y, W, qY, pY, aY, T, t).obj z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z =
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T (s * t) z) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app (scalarActAt(Y, W, qY, pY, aY, T, t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w)) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        let u := restriction(W.toSchPseudofunctor, f)
        let pullAction := fun s : Γ(T, ⊤) =>
          scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s (restrictSection f s)
        ((assocIso T' (f.appTop s) (f.appTop t)).hom.app (u.obj z) ≫
          scalarActAt(Y, W, qY, pY, aY, T', f.appTop s).map (pullAction t z) ≫
          pullAction s (scalarActAt(Y, W, qY, pY, aY, T, t).obj z)).snd =
        (eqToHom (congrArg (fun c => scalarActAt(Y, W, qY, pY, aY, T', c).obj (u.obj z))
          (map_mul f.appTop.hom s t).symm) ≫ pullAction (s * t) z ≫
            u.map ((assocIso T s t).hom.app z)).snd := by
  intro W qY first assocIso restrictSection mProj hPullback hSection hAssocOver hAssocFst T T' f s t z
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) => scalarActAt(Y, W, qY, pY, aY, T, s)
  let u := restriction(W.toSchPseudofunctor, f)
  let uZ := restriction(Z.toSchPseudofunctor, f)
  let uY := restriction(Y.toSchPseudofunctor, f)
  have hFstComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).fst = α.fst ≫ β.fst := fun _ _ => rfl
  have hSndComp : ∀ {a b c : fibre(W, T')} (α : a ⟶ b) (β : b ⟶ c),
      (α ≫ β).snd = α.snd ≫ β.snd := fun _ _ => rfl
  have hEqMProj : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).fst ≫ (mProj T' c₂).hom.app w' =
        (mProj T' c₁).hom.app w' ≫ eqToHom (congrArg (fun c => (A.m T' c).obj w'.fst) h) := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.id_comp _
  have hEqOver : ∀ {c₁ c₂ : Γ(T', ⊤)} (h : c₁ = c₂) (w' : fibre(W, T')),
      (eqToHom (congrArg (fun c => (m T' c).obj w') h)).snd ≫
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₂ w' =
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' c₁ w' := by
    intro c₁ c₂ h w'
    subst h
    simp only [eqToHom_refl]
    exact Category.id_comp _
  dsimp only
  let x1 := (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).obj ((m T t).obj z)
  let x2 := (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t).obj z
  have hIso1 : IsIso (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s ((m T t).obj z)) :=
    ⟨(aYOver.inv.as.app ⟨op T⟩).toNatTrans.app x1,
      congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x1) aYOver.hom_inv_id,
      congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x1) aYOver.inv_hom_id⟩
  have hIso2 : IsIso (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z) :=
    ⟨(aYOver.inv.as.app ⟨op T⟩).toNatTrans.app x2,
      congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x2) aYOver.hom_inv_id,
      congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x2) aYOver.inv_hom_id⟩
  have : IsIso (uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s ((m T t).obj z) ≫
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z)) :=
    CategoryTheory.Functor.map_isIso uY _
  apply (cancel_mono (uY.map
    (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s ((m T t).obj z) ≫
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z))).mp
  have hNatOver : ∀ {w₁ w₂ : fibre(W, T')} (φ : w₁ ⟶ w₂),
      ((m T' (f.appTop s)).map φ).snd ≫
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' (f.appTop s) w₂ =
      scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T' (f.appTop s) w₁ ≫ φ.snd := by
    intro w₁ w₂ φ
    exact (aYOver.hom.as.app ⟨op T'⟩).toNatTrans.naturality
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s)).map φ)
  rw [hSndComp, hSndComp, hSndComp, hSndComp]
  -- Simplify RHS
  have hRHS1 : (u.map ((assocIso T s t).hom.app z)).snd ≫
        uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s ((m T t).obj z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z) =
      uY.map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T (s * t) z) := by
    change uY.map (((assocIso T s t).hom.app z).snd) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg uY.map (hAssocOver T s t z)
  simp only [Category.assoc]
  rw [hRHS1,
    scalarActionPullbackAt_snd_comp_over g pY aY aYOver f (s * t) (restrictSection f (s * t)) z
      (hSection f (s * t) z),
    hEqOver (map_mul f.appTop.hom s t).symm (u.obj z)]
  -- Simplify LHS
  rw [CategoryTheory.Functor.map_comp]
  rw [reassoc_of% (scalarActionPullbackAt_snd_comp_over g pY aY aYOver f s
      (restrictSection f s) ((m T t).obj z)
      (hSection f s ((m T t).obj z))),
    ]
  erw [reassoc_of% (hNatOver (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f t
      (restrictSection f t) z))]
  rw [scalarActionPullbackAt_snd_comp_over g pY aY aYOver f t (restrictSection f t) z
      (hSection f t z)]
  exact hAssocOver T' (f.appTop s) (f.appTop t) (u.obj z)



set_option backward.isDefEq.respectTransparency false in
private theorem pullback_assoc_restriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s * t) ≅
          scalarActAt(Y, W, qY, pY, aY, T, t) ⋙ scalarActAt(Y, W, qY, pY, aY, T, s))
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        scalarActAt(Y, W, qY, pY, aY, T, s) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) →
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (z : fibre(W, T)), (((restrictSection f s).hom.app z).snd).snd = 𝟙 _) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((assocIso T s t).hom.app z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T s
            (scalarActAt(Y, W, qY, pY, aY, T, t).obj z) ≫
          scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T t z =
        scalarOverAt (S := S) (X := Y) (Z := W) qY pY aY aYOver T (s * t) z) →
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app (scalarActAt(Y, W, qY, pY, aY, T, t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w)) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        let u := restriction(W.toSchPseudofunctor, f)
        let pullAction := fun s : Γ(T, ⊤) =>
          scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY aY f s (restrictSection f s)
        (assocIso T' (f.appTop s) (f.appTop t)).hom.app (u.obj z) ≫
          scalarActAt(Y, W, qY, pY, aY, T', f.appTop s).map (pullAction t z) ≫
          pullAction s (scalarActAt(Y, W, qY, pY, aY, T, t).obj z) =
        eqToHom (congrArg (fun c => scalarActAt(Y, W, qY, pY, aY, T', c).obj (u.obj z))
          (map_mul f.appTop.hom s t).symm) ≫ pullAction (s * t) z ≫
            u.map ((assocIso T s t).hom.app z) := by
  intro W qY first assocIso restrictSection mProj hPullback hSection hAssocOver hAssocFst T T' f s t z
  dsimp only
  apply CategoricalPullback.hom_ext
  · exact pullback_assoc_restriction_fst A g pY aY aYOver assocIso restrictSection mProj hPullback hSection hAssocOver hAssocFst f s t z
  · exact pullback_assoc_restriction_snd A g pY aY aYOver assocIso restrictSection mProj hPullback hSection hAssocOver hAssocFst f s t z

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison of the pullback action respects restriction. -/
private theorem PointedContractingA1Action.pullbackUnitRestriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s)
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ((coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
      (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
      (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
      (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w))) →
    (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s (restrictSection f s) w).fst ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app w' ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst) →
    coherentRestrictSectionIdentity Y W qY pY restrictSection →
    coherentUnitRestrict Y W qY pY maps.2.1 unitIso restrictSection := by
  exact fun unitIso _zeroIso _assocIso restrictSection _eProj mProj hBase hPullback hSection =>
    @pullback_unit_restriction S X Y Z q p A g pY (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
      unitIso restrictSection mProj hPullback (fun f s z => congrArg (fun x => x.snd) (hSection f s z)) hBase.1 hBase.2.2.2.2.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison of the pullback action respects restriction. -/
private theorem PointedContractingA1Action.pullbackZeroRestriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s)
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ((coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
      (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
      (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
      (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w))) →
    (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s (restrictSection f s) w).fst ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app w' ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst) →
    coherentRestrictSectionIdentity Y W qY pY restrictSection →
    coherentZeroRestrict Y W qY pY maps.1.1 maps.2.1 zeroIso restrictSection := by
  exact fun _unitIso zeroIso _assocIso restrictSection eProj mProj hBase hPullback hSection =>
    @pullback_zero_restriction S X Y Z q p A g pY (A.pullbackMaps g pY gOver).1.1 (A.pullbackMaps g pY gOver).1.2 (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
      zeroIso restrictSection eProj mProj hPullback (fun f s z => congrArg (fun x => x.snd) (hSection f s z)) hBase.2.1 hBase.2.2.2.2.2.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication comparison of the pullback action respects restriction. -/
private theorem PointedContractingA1Action.pullbackAssocRestriction {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s)
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ((coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
      (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
      (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
      (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w))) →
    (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s (restrictSection f s) w).fst ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app w' ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst) →
    coherentRestrictSectionIdentity Y W qY pY restrictSection →
    coherentMulRestrict Y W qY pY maps.2.1 assocIso restrictSection := by
  exact fun _unitIso _zeroIso assocIso restrictSection _eProj mProj hBase hPullback hSection =>
    @pullback_assoc_restriction S X Y Z q p A g pY (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
      assocIso restrictSection mProj hPullback (fun f s z => congrArg (fun x => x.snd) (hSection f s z)) hBase.2.2.1 hBase.2.2.2.2.2.2.2.2

private theorem replaceCoherenceTail {P₁ P₂ P₃ P₄ P₅ P₆ Q₁ Q₂ Q₃ R₁ R₂ R₃ R₄ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ Q₁ ∧ Q₂ ∧ Q₃)
    (h₁ : R₁) (h₂ : R₂) (h₃ : R₃) (h₄ : R₄) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ R₁ ∧ R₂ ∧ R₃ ∧ R₄ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h₁, h₂, h₃, h₄⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise coherence and projection identities reduce the missing laws to restriction. -/
@[blueprint "pointed_contracting_a1_action_pullback_restriction_coherence"]
theorem PointedContractingA1Action.pullbackRestrictionCoherence {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s)
      (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f))
      (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ((coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
      (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
      (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
      (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
      (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
      (∀ T : Scheme.{u}, actionFunctorPentagon
        (fun s => scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          atTest(maps.2.1, T)) (assocIso T)) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
        atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫ (A.m T s).map ((mProj T t).hom.app w))) →
    (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s (restrictSection f s) w).fst ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app w' ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s (A.restrictSection f s) w.fst) →
    coherentRestrictSectionIdentity Y W qY pY restrictSection →
    coherentComparisons Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2
      unitIso zeroIso assocIso restrictSection := by
  -- Introduce the hypotheses with the `let`s substituted (no `intro` of the lets): the kernel then
  -- sees every hypothesis in the same spelling as the target, and the conversions stay cheap.
  refine fun unitIso zeroIso assocIso restrictSection eProj mProj hBase hPullback hSection => ?_
  refine replaceCoherenceTail hBase hSection ?_ ?_ ?_
  · as_aux_lemma =>
      exact @pullback_unit_restriction S X Y Z q p A g pY
        (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
        unitIso restrictSection mProj hPullback
        (fun f s z => congrArg (fun x => x.snd) (hSection f s z))
        hBase.1 hBase.2.2.2.2.2.2.1
  · as_aux_lemma =>
      exact @pullback_zero_restriction S X Y Z q p A g pY
        (A.pullbackMaps g pY gOver).1.1 (A.pullbackMaps g pY gOver).1.2
        (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
        zeroIso restrictSection eProj mProj hPullback
        (fun f s z => congrArg (fun x => x.snd) (hSection f s z))
        hBase.2.1 hBase.2.2.2.2.2.2.2.1
  · as_aux_lemma =>
      exact @pullback_assoc_restriction S X Y Z q p A g pY
        (A.pullbackMaps g pY gOver).2.1 (A.pullbackMaps g pY gOver).2.2
        assocIso restrictSection mProj hPullback
        (fun f s z => congrArg (fun x => x.snd) (hSection f s z))
        hBase.2.2.1 hBase.2.2.2.2.2.2.2.2

end HodgeAtoms.Cones
