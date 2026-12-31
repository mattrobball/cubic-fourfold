module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism

/-!
# Right whiskering of a homotopy isomorphism through the canonical compositor

For a family `c` of natural isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the formula of the
canonical compositor, a homotopy `k` from `φ` to `φ'` (chain maps from `d` to `d'`) and a chain map
`ψ` from `d'` to `d''`: `θ_{k ≫ ψ₀}` followed by `c_{φ',ψ}` is `c_{φ,ψ}` followed by `θ_k`
whiskered on the right by `h(ψ)`.

This restates, on TauCeti's torsors, the project's old `coherence.whisker_right` (there the push-forwards
were presheaves of anti-equivariant maps `P → A'`, and the compositor formula read
`(c⁻¹ t)(p) = ψ₀(s(p)) + t(s)`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- For a family `c` with the formula of the canonical compositor, a homotopy `k` from `φ` to `φ'`
and a chain map `ψ`: `θ_{k ≫ ψ₀} ≪≫ c_{φ',ψ} = c_{φ,ψ} ≪≫ θ_k ▷ h(ψ)`. -/
@[blueprint "def.stack_layer.users.normal_cone.whisker_right"]
theorem QuotientObject.canonical_pushforward_whisker_right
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
      (φ₀ φ'₀ : A ⟶ A') (φ₁ φ'₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm₂ : d ≫ φ'₁ = φ'₀ ≫ d') (k : B ⟶ A') (hk₀ : d ≫ k = φ'₀ - φ₀)
      (hk₁ : k ≫ d' = φ'₁ - φ₁) (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      QuotientObject.homotopyIso _ _ (k ≫ ψ₀)
          (by rw [← Category.assoc, hk₀, Preadditive.sub_comp])
          (by rw [Category.assoc, ← comm', ← Category.assoc, hk₁, Preadditive.sub_comp]) ≪≫
          c φ'₀ φ'₁ comm₂ ψ₀ ψ₁ comm' =
        c φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
          Functor.isoWhiskerRight (QuotientObject.homotopyIso comm comm₂ k hk₀ hk₁) _ := by
  intro A B A' B' A'' B'' d d' d'' φ₀ φ'₀ φ₁ φ'₁ comm comm₂ k hk₀ hk₁ ψ₀ ψ₁ comm'
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext X p
  change
    ((c φ'₀ φ'₁ comm₂ ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom.hom.app X
        ((x.homotopyCarrierMap (k ≫ ψ₀)
            (by rw [← Category.assoc, hk₀, Preadditive.sub_comp])).hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p)) =
      (((QuotientObject.homotopyIso comm comm₂ k hk₀ hk₁).hom.app x).pushforwardCarrierMap
          ψ₀).hom.hom.app X
        (((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app X p))
  -- `[p, ν] ↦ [p, ν - l(f p)]` on the pure section `[p, 0]`.
  have keyθ : ∀ {A2 : Sheaf J AddCommGrpCat.{w}} {α₀ β₀ : A ⟶ A2} (l : B ⟶ A2)
      (hl : d ≫ l = β₀ - α₀) (Y : Cᵒᵖ) (q : x.torsor.sheaf.obj.obj Y),
      (x.homotopyCarrierMap l hl).hom.hom.app Y
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map α₀)).hom.app Y q) =
        abelianSheafToGrpSheafObjEquiv A2 Y
            (Multiplicative.ofAdd (-l.hom.app Y (x.toB Y.unop q))) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map β₀)).hom.app Y q :=
    fun {A2 α₀ β₀} l hl Y q => congrArg (fun g => g.hom.app Y q)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map α₀) ≫
          (x.homotopyCarrierMap l hl).hom = _)
  -- `[q, 0] ↦ [u q, 0]` for the push-forward of a quotient isomorphism.
  have keyP : ∀ {a b : QuotientObject J A' B' d'} (u : a ⟶ b) (χ₀ : A' ⟶ A'')
      (Y : Cᵒᵖ) (q : a.torsor.sheaf.obj.obj Y),
      (u.pushforwardCarrierMap χ₀).hom.hom.app Y
          ((a.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app Y q) =
        (b.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app Y
          (u.toIso.hom.hom.hom.app Y q) :=
    fun {a b} u χ₀ Y q => congrArg (fun g => g.hom.app Y q)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        a.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
          (u.pushforwardCarrierMap χ₀).hom = _)
  -- From the inverse formula, `c.hom` sends `ν • [p, 0]` to `ν • [[p, 0], 0]`.
  have c_hom_gen {A0 B0 A1 B1 A2 B2 : Sheaf J AddCommGrpCat.{w}}
      {d0 : A0 ⟶ B0} {d1 : A1 ⟶ B1} {d2 : A2 ⟶ B2}
      (a0 : A0 ⟶ A1) (a1 : B0 ⟶ B1) (cm : d0 ≫ a1 = a0 ≫ d1)
      (b0 : A1 ⟶ A2) (b1 : B1 ⟶ B2) (cm' : d1 ≫ b1 = b0 ≫ d2)
      (z : QuotientObject J A0 B0 d0) (Y : Cᵒᵖ) (q : z.torsor.sheaf.obj.obj Y)
      (ν : A2.obj.obj Y) :
      ((c a0 a1 cm b0 b1 cm').hom.app z).toIso.hom.hom.hom.app Y
          (abelianSheafToGrpSheafObjEquiv A2 Y (Multiplicative.ofAdd ν) •
            (z.torsor.toMap ((abelianSheafToGrpSheaf J).map (a0 ≫ b0))).hom.app Y q) =
        abelianSheafToGrpSheafObjEquiv A2 Y (Multiplicative.ofAdd ν) •
          ((z.torsor.map ((abelianSheafToGrpSheaf J).map a0)).toMap
              ((abelianSheafToGrpSheaf J).map b0)).hom.app Y
            ((z.torsor.toMap ((abelianSheafToGrpSheaf J).map a0)).hom.app Y q) := by
    let γ := c a0 a1 cm b0 b1 cm'
    let sec :=
      abelianSheafToGrpSheafObjEquiv A2 Y (Multiplicative.ofAdd ν) •
        ((z.torsor.map ((abelianSheafToGrpSheaf J).map a0)).toMap
            ((abelianSheafToGrpSheaf J).map b0)).hom.app Y
          ((z.torsor.toMap ((abelianSheafToGrpSheaf J).map a0)).hom.app Y q)
    have hinv := hc a0 a1 cm b0 b1 cm' z Y.unop q 0 ν
    simp only [(b0.hom.app (op Y.unop)).hom.map_zero, zero_add, ofAdd_zero, map_one,
      one_smul, op_unop] at hinv
    have hid := γ.inv_hom_id_app z
    have happ := congrArg (fun f => f.toIso.hom.hom.hom.app Y sec) hid
    have hcomp_app : ((γ.inv.app z) ≫ (γ.hom.app z)).toIso.hom.hom.hom.app Y sec =
        (γ.hom.app z).toIso.hom.hom.hom.app Y
          ((γ.inv.app z).toIso.hom.hom.hom.app Y sec) := rfl
    rw [hcomp_app] at happ
    rw [hinv] at happ
    exact happ
  rw [keyθ (k ≫ ψ₀) (by rw [← Category.assoc, hk₀, Preadditive.sub_comp])]
  rw [c_hom_gen φ'₀ φ'₁ comm₂ ψ₀ ψ₁ comm' x X p
      (-(k ≫ ψ₀).hom.app X (x.toB X.unop p))]
  have hc0 := c_hom_gen φ₀ φ₁ comm ψ₀ ψ₁ comm' x X p 0
  simp only [ofAdd_zero, map_one, one_smul] at hc0
  rw [hc0]
  change
    abelianSheafToGrpSheafObjEquiv A'' X
        (Multiplicative.ofAdd (-(k ≫ ψ₀).hom.app X (x.toB X.unop p))) •
      ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ'₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ'₀)).hom.app X p) =
      (((QuotientObject.homotopyIso comm comm₂ k hk₀ hk₁).hom.app x).pushforwardCarrierMap
          ψ₀).hom.hom.app X
        ((((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p))
  rw [keyP ((QuotientObject.homotopyIso comm comm₂ k hk₀ hk₁).hom.app x) ψ₀ X
      ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p)]
  change
    abelianSheafToGrpSheafObjEquiv A'' X
        (Multiplicative.ofAdd (-(k ≫ ψ₀).hom.app X (x.toB X.unop p))) •
      ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ'₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ'₀)).hom.app X p) =
      ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ'₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X
        ((x.homotopyCarrierMap k hk₀).hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app X p))
  rw [keyθ k hk₀]
  rw [Sheaf.Torsor.toMap_smul]
  simp only [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, toAdd_ofAdd]
  congr 1
  apply congrArg (abelianSheafToGrpSheafObjEquiv A'' X)
  apply congrArg Multiplicative.ofAdd
  have hcomp : ((k ≫ ψ₀).hom.app X) (x.toB X.unop p) =
      ψ₀.hom.app X (k.hom.app X (x.toB X.unop p)) := by
    rfl
  rw [hcomp, ← (ψ₀.hom.app X).hom.map_neg]

end HodgeAtoms.Stack
