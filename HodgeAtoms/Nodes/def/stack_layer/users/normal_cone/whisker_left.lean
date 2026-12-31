module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# Left whiskering of a homotopy isomorphism through the canonical compositor

For a family `c` of natural isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the formula of the
canonical compositor, a chain map `φ` from `d` to `d'` and a homotopy `k` from `ψ` to `ψ'` (chain
maps from `d'` to `d''`): `θ_{φ₁ ≫ k}` followed by `c_{φ,ψ'}` is `c_{φ,ψ}` followed by `θ_k`
whiskered on the left by `h(φ)`.

This restates, on TauCeti's torsors, the project's old `coherence.whisker_left` (there the push-forwards
were presheaves of anti-equivariant maps `P → A'`, and the compositor formula read
`(c⁻¹ t)(p) = ψ₀(s(p)) + t(s)`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- For a family `c` with the formula of the canonical compositor, a chain map `φ` and a homotopy
`k` from `ψ` to `ψ'`: `θ_{φ₁ ≫ k} ≪≫ c_{φ,ψ'} = c_{φ,ψ} ≪≫ h(φ) ◁ θ_k`. -/
@[blueprint "def.stack_layer.users.normal_cone.whisker_left"]
theorem QuotientObject.canonical_pushforward_whisker_left
    (c : ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
        QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) ≅
          QuotientObject.pushforward φ₀ φ₁ comm ⋙ QuotientObject.pushforward ψ₀ ψ₁ comm')
    (hc : ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X))
        (ν' : A'.obj.obj (op X)) (ν'' : A''.obj.obj (op X)),
        ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom.hom.app (op X)
            (abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') •
              ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
                (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν') •
                  (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)) =
          abelianSheafToGrpSheafObjEquiv A'' (op X)
              (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν'')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app (op X) p) :
    ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (ψ₀ ψ'₀ : A' ⟶ A'') (ψ₁ ψ'₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
      (comm₂ : d' ≫ ψ'₁ = ψ'₀ ≫ d'') (k : B' ⟶ A'') (hk₀ : d' ≫ k = ψ'₀ - ψ₀)
      (hk₁ : k ≫ d'' = ψ'₁ - ψ₁),
      QuotientObject.homotopyIso _ _ (φ₁ ≫ k)
          (by rw [← Category.assoc, comm, Category.assoc, hk₀, Preadditive.comp_sub])
          (by rw [Category.assoc, hk₁, Preadditive.comp_sub]) ≪≫
          c φ₀ φ₁ comm ψ'₀ ψ'₁ comm₂ =
        c φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
          Functor.isoWhiskerLeft _ (QuotientObject.homotopyIso comm' comm₂ k hk₀ hk₁) := by
  intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ'₀ ψ₁ ψ'₁ comm' comm₂ k hk₀ hk₁
  -- `φ₁ ≫ k` is a homotopy from `ψ ∘ φ` to `ψ' ∘ φ`
  have hφk : d ≫ (φ₁ ≫ k) = (φ₀ ≫ ψ'₀) - (φ₀ ≫ ψ₀) := by
    rw [← Category.assoc, comm, Category.assoc, hk₀, Preadditive.comp_sub]
  -- the homotopy map sends the generator `[p, 0]` to `(-l(f p)) • [p, 0]`
  have keyH {A₀ B₀ A₁ : Sheaf J AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀} {α₀ β₀ : A₀ ⟶ A₁}
      (l : B₀ ⟶ A₁) (hl : d₀ ≫ l = β₀ - α₀) (a : QuotientObject J A₀ B₀ d₀) (Y : Cᵒᵖ)
      (q : a.torsor.sheaf.obj.obj Y) :
      (a.homotopyCarrierMap l hl).hom.hom.app Y
          ((a.torsor.toMap ((abelianSheafToGrpSheaf J).map α₀)).hom.app Y q) =
        abelianSheafToGrpSheafObjEquiv A₁ Y
            (Multiplicative.ofAdd (-l.hom.app Y (a.toB Y.unop q))) •
          (a.torsor.toMap ((abelianSheafToGrpSheaf J).map β₀)).hom.app Y q := by
    exact congrArg (fun g => g.hom.app Y q)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        a.torsor.toMap ((abelianSheafToGrpSheaf J).map α₀) ≫
          (a.homotopyCarrierMap l hl).hom = _)
  -- compare the two natural isos on objects, on torsors, and on generators `[p, 0]`
  apply Iso.ext
  apply NatTrans.ext
  funext x
  -- `c.hom` sends `(μ) • [p, 0]` in `P ×^{ψ ∘ φ} A''` to `(μ) • [[p, 0], 0]`
  have cHomOnSmul {ψa : A' ⟶ A''} {ψb : B' ⟶ B''} (commψ : d' ≫ ψb = ψa ≫ d'') (Y : Cᵒᵖ)
      (q : x.torsor.sheaf.obj.obj Y) (μ : A''.obj.obj Y) :
      ((c φ₀ φ₁ comm ψa ψb commψ).hom.app x).toIso.hom.hom.hom.app Y
          (abelianSheafToGrpSheafObjEquiv A'' Y (Multiplicative.ofAdd μ) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψa))).hom.app Y q) =
        abelianSheafToGrpSheafObjEquiv A'' Y (Multiplicative.ofAdd μ) •
          ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψa)).hom.app Y
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app Y q) := by
    let eA' := abelianSheafToGrpSheafObjEquiv A' Y
    let e := abelianSheafToGrpSheafObjEquiv A'' Y
    let tφ := (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom
    let tcomp := (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψa))).hom
    let outer := ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
        ((abelianSheafToGrpSheaf J).map ψa)).hom
    let chom := ((c φ₀ φ₁ comm ψa ψb commψ).hom.app x).toIso.hom
    let cinv := ((c φ₀ φ₁ comm ψa ψb commψ).inv.app x).toIso.hom
    have hinner : eA' (Multiplicative.ofAdd 0) • tφ.app Y q = tφ.app Y q := by
      rw [ofAdd_zero, map_one, one_smul]
    have hinv0 := hc φ₀ φ₁ comm ψa ψb commψ x Y.unop q 0 μ
    rw [hinner, map_zero, zero_add] at hinv0
    let s := e (Multiplicative.ofAdd μ) • tcomp.app Y q
    let t := e (Multiplicative.ofAdd μ) • outer.app Y (tφ.app Y q)
    have hback : chom.hom.hom.app Y (cinv.hom.hom.app Y t) = t :=
      congrArg (fun mor => mor.toIso.hom.hom.hom.app Y t)
        ((c φ₀ φ₁ comm ψa ψb commψ).inv_hom_id_app x)
    have hinvt : cinv.hom.hom.app Y t = s := hinv0
    change chom.hom.hom.app Y s = t
    rw [← hinvt]
    exact hback
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext X p
  -- on the generator `[p, 0]`, the push-forward's map to `B'` is `φ₁(f p)`
  have toB_gen (q : x.torsor.sheaf.obj.obj X) :
      ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).toB X.unop
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X q) =
        φ₁.hom.app X (x.toB X.unop q) := by
    let φG := (abelianSheafToGrpSheaf J).map φ₀
    let tφ := x.torsor.toMap φG
    let M := x.torsor.map φG
    have hb := (Classical.choose_spec
        (x.exists_unique_pushforward_toB φ₀ φ₁ comm X.unop (tφ.hom.app X q))).1
    have hq : M.sheaf.obj.map (𝟙 X.unop).op (tφ.hom.app X q) =
        abelianSheafToGrpSheafObjEquiv A' (op X.unop) (Multiplicative.ofAdd 0) •
          tφ.hom.app (op X.unop) q := by
      rw [ofAdd_zero, map_one, one_smul, op_id, M.sheaf.obj.map_id]
      rfl
    have hb' := hb (𝟙 X.unop) q 0 hq
    rw [map_zero, add_zero] at hb'
    change B'.obj.map (𝟙 _).op _ = _ at hb'
    rw [op_id, B'.obj.map_id] at hb'
    change x.pushforwardToB φ₀ φ₁ comm X.unop (tφ.hom.app X q) = _
    rw [QuotientObject.pushforwardToB_def]
    exact hb'
  have compElem (z : B.obj.obj X) :
      (φ₁ ≫ k).hom.app X z = k.hom.app X (φ₁.hom.app X z) := by
    rw [show (φ₁ ≫ k).hom.app X = φ₁.hom.app X ≫ k.hom.app X from rfl]
    rw [ConcreteCategory.comp_apply]
  change
    ((c φ₀ φ₁ comm ψ'₀ ψ'₁ comm₂).hom.app x).toIso.hom.hom.hom.app X
        ((x.homotopyCarrierMap (φ₁ ≫ k) hφk).hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p)) =
      (((QuotientObject.pushforward φ₀ φ₁ comm).obj x).homotopyCarrierMap k hk₀).hom.hom.app X
        (((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p))
  rw [keyH (φ₁ ≫ k) hφk, cHomOnSmul comm₂]
  have hgen0 :
      (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p =
        abelianSheafToGrpSheafObjEquiv A'' X (Multiplicative.ofAdd 0) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p := by
    rw [ofAdd_zero, map_one, one_smul]
  rw [hgen0, cHomOnSmul comm', ofAdd_zero, map_one, one_smul]
  let y := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
  change
    abelianSheafToGrpSheafObjEquiv A'' X
        (Multiplicative.ofAdd (-(φ₁ ≫ k).hom.app X (x.toB X.unop p))) •
      ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ'₀)).hom.app X
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p) =
      (y.homotopyCarrierMap k hk₀).hom.hom.app X
        ((y.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p))
  have hkey := keyH k hk₀ y X
    ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p)
  rw [hkey, toB_gen, compElem]
  rfl

end HodgeAtoms.Stack
