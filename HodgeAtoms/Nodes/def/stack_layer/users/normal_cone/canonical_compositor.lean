module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The canonical compositor `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)`

There is a family of natural isomorphisms `c_{φ,ψ} : h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)`, one for each pair of
composable chain maps of two-term complexes of sheaves of abelian groups, whose inverse sends
`[[p, ν'], ν'']` (in `(P ×^{φ₀} A') ×^{ψ₀} A''`) to `[p, ψ₀ ν' + ν'']` (in `P ×^{φ₀ ≫ ψ₀} A''`).

This restates, on TauCeti's torsors, the project's old `canonical_compositor` (there the
push-forwards were presheaves of anti-equivariant maps, and the formula read
`(c⁻¹ t)(p) = ψ₀(s(p)) + t(s)`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- There is a family of natural isomorphisms `c_{φ,ψ} : h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` whose inverse
sends `ν'' • [ν' • [p, 0], 0]` to `(ψ₀ ν' + ν'') • [p, 0]`. -/
@[blueprint "def.stack_layer.users.normal_cone.canonical_compositor"]
theorem QuotientObject.exists_canonical_pushforward_compositor :
    ∃ (c : ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
        QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) ≅
          QuotientObject.pushforward φ₀ φ₁ comm ⋙ QuotientObject.pushforward ψ₀ ψ₁ comm'),
      (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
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
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app (op X) p) := by
  classical
  let component :
      ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (x : QuotientObject J A B d),
        QuotientIso
          ((QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).obj x)
          ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
            QuotientObject.pushforward ψ₀ ψ₁ comm').obj x) := by
    intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm' x
    let φ := (abelianSheafToGrpSheaf J).map φ₀
    let ψ := (abelianSheafToGrpSheaf J).map ψ₀
    let comp := (abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)
    let first := QuotientObject.pushforwardObj φ₀ φ₁ comm x
    let u := x.torsor.toMap φ ≫ (x.torsor.map φ).toMap ψ
    have hu : ∀ (U : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj U)
        (p : x.torsor.sheaf.obj.obj U),
        u.hom.app U (g • p) = comp.hom.app U g • u.hom.app U p := by
      intro U g p
      change ((x.torsor.map φ).toMap ψ).hom.app U
          ((x.torsor.toMap φ).hom.app U (g • p)) =
        comp.hom.app U g •
          ((x.torsor.map φ).toMap ψ).hom.app U ((x.torsor.toMap φ).hom.app U p)
      have hin := Sheaf.Torsor.toMap_smul φ x.torsor g p
      have hout := Sheaf.Torsor.toMap_smul ψ (x.torsor.map φ)
        (φ.hom.app U g) ((x.torsor.toMap φ).hom.app U p)
      rw [hin, hout]
      congr 1
    let e : x.torsor.map comp ⟶ (x.torsor.map φ).map ψ :=
      Sheaf.Torsor.mapLift u hu
    letI : IsIso e := IsGroupoid.all_isIso e
    let eIso : x.torsor.map comp ≅ (x.torsor.map φ).map ψ :=
      asIso e
    refine { toIso := eIso, compatible := ?_ }
    intro X p
    let seq := QuotientObject.pushforwardObj ψ₀ ψ₁ comm' first
    let compComm : d ≫ (φ₁ ≫ ψ₁) = (φ₀ ≫ ψ₀) ≫ d'' := by
      rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]
    let direct := QuotientObject.pushforwardObj (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) compComm x
    change seq.toB X (e.hom.hom.app (op X) p) = direct.toB X p
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) compComm x X p).symm
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB
      (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) compComm X p)).2
    intro Y g p₀ η hp
    let s := (x.torsor.toMap φ).hom.app (op Y) p₀
    have hegen : x.torsor.toMap comp ≫ e.hom = u :=
      Sheaf.Torsor.toMap_mapLift u hu
    have heapp := congrArg (fun k => k.hom.app (op Y) p₀) hegen
    change e.hom.hom.app (op Y) ((x.torsor.toMap comp).hom.app (op Y) p₀) =
      ((x.torsor.map φ).toMap ψ).hom.app (op Y) s at heapp
    have hfirst := (Classical.choose_spec
      (x.exists_unique_pushforward_toB φ₀ φ₁ comm Y s)).1
    have hfirst0 : first.toB Y s = φ₁.hom.app (op Y) (x.toB Y p₀) := by
      have hs : (x.torsor.map φ).sheaf.obj.map (𝟙 Y).op s =
          abelianSheafToGrpSheafObjEquiv A' (op Y) (Multiplicative.ofAdd 0) •
            (x.torsor.toMap φ).hom.app (op Y) p₀ := by
        simp [s]
      change x.pushforwardToB φ₀ φ₁ comm Y s = _
      rw [QuotientObject.pushforwardToB_def]
      simpa using hfirst (𝟙 Y) p₀ 0 hs
    have hseq := (Classical.choose_spec
      (first.exists_unique_pushforward_toB ψ₀ ψ₁ comm' X (e.hom.hom.app (op X) p))).1
    have hqseq : seq.torsor.sheaf.obj.map g.op (e.hom.hom.app (op X) p) =
        abelianSheafToGrpSheafObjEquiv A'' (op Y) (Multiplicative.ofAdd η) •
          (first.torsor.toMap ψ).hom.app (op Y) s := by
      change ((x.torsor.map φ).map ψ).sheaf.obj.map g.op (e.hom.hom.app (op X) p) =
        abelianSheafToGrpSheafObjEquiv A'' (op Y) (Multiplicative.ofAdd η) •
          ((x.torsor.map φ).toMap ψ).hom.app (op Y) s
      rw [(NatTrans.naturality_apply e.hom.hom g.op p).symm]
      rw [hp]
      rw [e.map_smul]
      rw [heapp]
    have hseqVal : B''.obj.map g.op (seq.toB X (e.hom.hom.app (op X) p)) =
        ψ₁.hom.app (op Y) (first.toB Y s) + d''.hom.app (op Y) η := by
      exact (congrArg (B''.obj.map g.op)
        (QuotientObject.pushforwardToB_def ψ₀ ψ₁ comm' first X (e.hom.hom.app (op X) p))).trans
        (hseq g s η hqseq)
    rw [hseqVal, hfirst0]
    rfl
  have keyComponent :
      ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (z : QuotientObject J A B d),
        z.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
            (component φ₀ φ₁ comm ψ₀ ψ₁ comm' z).toIso.hom.hom =
          z.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            (z.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) := by
    intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm' z
    dsimp [component]
    exact Sheaf.Torsor.toMap_mapLift _ _
  have keyPush :
      ∀ {A B A' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
        {x y : QuotientObject J A B d} (χ₀ : A ⟶ A') (f : x ⟶ y)
        (X : Cᵒᵖ) (p : x.torsor.sheaf.obj.obj X),
        (f.pushforwardCarrierMap χ₀).hom.hom.app X
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app X p) =
          (y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app X
            (f.toIso.hom.hom.hom.app X p) := by
    intro A B A' d x y χ₀ f X p
    exact congrArg (fun k => k.hom.app X p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
          (f.pushforwardCarrierMap χ₀).hom = _)
  refine ⟨?_, ?_⟩
  · intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm'
    refine NatIso.ofComponents (fun x => ?_) ?_
    · let z := (QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).obj x
      let z' := (QuotientObject.pushforward φ₀ φ₁ comm ⋙
          QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
      let f : QuotientIso z z' := component φ₀ φ₁ comm ψ₀ ψ₁ comm' x
      exact
        { hom := f
          inv :=
            { toIso := f.toIso.symm
              compatible := fun X q => by
                change z.toB X (f.toIso.inv.hom.hom.app (op X) q) = z'.toB X q
                have hi : f.toIso.hom.hom.hom.app (op X)
                    (f.toIso.inv.hom.hom.app (op X) q) = q :=
                  congrArg (fun k : z'.torsor ⟶ z'.torsor => k.hom.hom.app (op X) q)
                    f.toIso.inv_hom_id
                calc
                  z.toB X (f.toIso.inv.hom.hom.app (op X) q) =
                      z'.toB X (f.toIso.hom.hom.hom.app (op X)
                        (f.toIso.inv.hom.hom.app (op X) q)) :=
                    (f.compatible X (f.toIso.inv.hom.hom.app (op X) q)).symm
                  _ = z'.toB X q := congrArg (z'.toB X) hi }
          hom_inv_id := QuotientIso.ext f.toIso.self_symm_id
          inv_hom_id := QuotientIso.ext f.toIso.symm_self_id }
    · intro x y f
      apply QuotientIso.ext
      apply Iso.ext
      apply Sheaf.Torsor.map_hom_ext
      ext X p
      let φ := (abelianSheafToGrpSheaf J).map φ₀
      let ψ := (abelianSheafToGrpSheaf J).map ψ₀
      let comp := (abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)
      let fφ := (QuotientObject.pushforward φ₀ φ₁ comm).map f
      have hcx := congrArg (fun k => k.hom.app X p) (keyComponent
        φ₀ φ₁ comm ψ₀ ψ₁ comm' x)
      have hcy := congrArg (fun k => k.hom.app X (f.toIso.hom.hom.hom.app X p))
        (keyComponent φ₀ φ₁ comm ψ₀ ψ₁ comm' y)
      have hcx' : (component φ₀ φ₁ comm ψ₀ ψ₁ comm' x).toIso.hom.hom.hom.app X
          ((x.torsor.toMap comp).hom.app X p) =
        (((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.toMap ψ).hom.app X
          ((x.torsor.toMap φ).hom.app X p) := by
        change (component φ₀ φ₁ comm ψ₀ ψ₁ comm' x).toIso.hom.hom.hom.app X
            ((x.torsor.toMap comp).hom.app X p) =
          ((x.torsor.map φ).toMap ψ).hom.app X ((x.torsor.toMap φ).hom.app X p)
        exact hcx
      have hcy' : (component φ₀ φ₁ comm ψ₀ ψ₁ comm' y).toIso.hom.hom.hom.app X
          ((y.torsor.toMap comp).hom.app X (f.toIso.hom.hom.hom.app X p)) =
        (((QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.toMap ψ).hom.app X
          ((y.torsor.toMap φ).hom.app X (f.toIso.hom.hom.hom.app X p)) := by
        change (component φ₀ φ₁ comm ψ₀ ψ₁ comm' y).toIso.hom.hom.hom.app X
            ((y.torsor.toMap comp).hom.app X (f.toIso.hom.hom.hom.app X p)) =
          ((y.torsor.map φ).toMap ψ).hom.app X
            ((y.torsor.toMap φ).hom.app X (f.toIso.hom.hom.hom.app X p))
        exact hcy
      have hpushφ : fφ.toIso.hom.hom.hom.app X
          ((x.torsor.toMap φ).hom.app X p) =
        (y.torsor.toMap φ).hom.app X (f.toIso.hom.hom.hom.app X p) := by
        change (f.pushforwardCarrierMap φ₀).hom.hom.app X
            ((x.torsor.toMap φ).hom.app X p) = _
        exact keyPush φ₀ f X p
      change (component φ₀ φ₁ comm ψ₀ ψ₁ comm' y).toIso.hom.hom.hom.app X
          ((f.pushforwardCarrierMap (φ₀ ≫ ψ₀)).hom.hom.app X
            ((x.torsor.toMap comp).hom.app X p)) =
        (fφ.pushforwardCarrierMap ψ₀).hom.hom.app X
          ((component φ₀ φ₁ comm ψ₀ ψ₁ comm' x).toIso.hom.hom.hom.app X
            ((x.torsor.toMap comp).hom.app X p))
      rw [keyPush (φ₀ ≫ ψ₀) f X p, hcy', hcx',
        keyPush ψ₀ fφ X ((x.torsor.toMap φ).hom.app X p), hpushφ]
  · intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm' x X p ν' ν''
    let φ := (abelianSheafToGrpSheaf J).map φ₀
    let ψ := (abelianSheafToGrpSheaf J).map ψ₀
    let comp := (abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)
    let f := component φ₀ φ₁ comm ψ₀ ψ₁ comm' x
    change f.toIso.inv.hom.hom.app (op X)
        (abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') •
          ((x.torsor.map φ).toMap ψ).hom.app (op X)
            (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν') •
              (x.torsor.toMap φ).hom.app (op X) p)) =
      abelianSheafToGrpSheafObjEquiv A'' (op X)
          (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν'')) •
        (x.torsor.toMap comp).hom.app (op X) p
    let q := (x.torsor.map φ).toMap ψ
    let a := (x.torsor.toMap φ).hom.app (op X) p
    let r := (x.torsor.toMap comp).hom.app (op X) p
    let θ := abelianSheafToGrpSheafObjEquiv A'' (op X)
      (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν''))
    have hcoeff :
        abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') *
          abelianSheafToGrpSheafObjEquiv A'' (op X)
            (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν')) =
          abelianSheafToGrpSheafObjEquiv A'' (op X)
            (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν'')) := by
      rw [← map_mul]
      apply congrArg (abelianSheafToGrpSheafObjEquiv A'' (op X))
      rw [ofAdd_add]
      exact mul_comm _ _
    have hinput :
        abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') •
          q.hom.app (op X)
            (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν') • a) =
          θ • q.hom.app (op X) a := by
      rw [Sheaf.Torsor.toMap_smul ψ (x.torsor.map φ)
        (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν')) a]
      dsimp [ψ]
      rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      simp only [toAdd_ofAdd]
      rw [smul_smul, hcoeff]
    have hgen : f.toIso.hom.hom.hom.app (op X) r = q.hom.app (op X) a := by
      have h := congrArg (fun k => k.hom.app (op X) p)
        (keyComponent φ₀ φ₁ comm ψ₀ ψ₁ comm' x)
      change f.toIso.hom.hom.hom.app (op X) r = q.hom.app (op X) a at h
      exact h
    have hcancel : f.toIso.inv.hom.hom.app (op X)
        (f.toIso.hom.hom.hom.app (op X) r) = r :=
      congrArg (fun k => k.hom.hom.app (op X) r) f.toIso.hom_inv_id
    have hinvsmul := f.toIso.inv.map_smul (op X) θ (f.toIso.hom.hom.hom.app (op X) r)
    rw [hinput, ← hgen]
    exact hinvsmul.trans (congrArg (fun z => θ • z) hcancel)

end HodgeAtoms.Stack
