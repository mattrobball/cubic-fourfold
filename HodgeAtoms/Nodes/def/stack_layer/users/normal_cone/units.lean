module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

/-!
# Unit laws of the canonical unit and compositor

For families `ι` of natural isomorphisms `h(id) ≅ Id` and `c` of natural isomorphisms
`h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the formulas of the canonical unit and compositor, the left and
right unit laws hold.

This restates, on TauCeti's torsors, the project's old `coherence.units`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- For families `ι` and `c` with the formulas of the canonical unit and compositor, `c_{id,φ}`
followed by `ι` and the left unitor, and `c_{φ,id}` followed by `ι` and the right unitor, are the
identity-composition equalities. -/
@[blueprint "def.stack_layer.users.normal_cone.units"]
theorem QuotientObject.canonical_pushforward_units
    (ι : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
        QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B) (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d) ≅
          𝟭 (QuotientObject J A B d))
    (c : ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
        QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) ≅
          QuotientObject.pushforward φ₀ φ₁ comm ⋙ QuotientObject.pushforward ψ₀ ψ₁ comm')
    (hι : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (x : QuotientObject J A B d) (X : C)
        (p : x.torsor.sheaf.obj.obj (op X)),
        ((ι d).inv.app x).toIso.hom.hom.hom.app (op X) p =
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app (op X) p)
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
    ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d'),
      c (𝟙 A) (𝟙 B) (by simp) φ₀ φ₁ comm ≪≫ Functor.isoWhiskerRight (ι d) _ ≪≫
          Functor.leftUnitor _ = eqToIso (by simp only [Category.id_comp]) ∧
        c φ₀ φ₁ comm (𝟙 A') (𝟙 B') (by simp) ≪≫ Functor.isoWhiskerLeft _ (ι d') ≪≫
          Functor.rightUnitor _ = eqToIso (by simp only [Category.comp_id]) := by
  intro A B A' B' d d' φ₀ φ₁ comm
  -- equality of torsor sheaves induced by an equality of quotient objects
  have eqToHom_torsor {A₀ B₀ : Sheaf J AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
      {y z : QuotientObject J A₀ B₀ d₀} (h : y = z) :
      (eqToHom h).toIso.hom.hom =
        eqToHom (congrArg (fun o : QuotientObject J A₀ B₀ d₀ => o.torsor.sheaf) h) := by
    cases h
    rfl
  -- from `hc`: the `hom` component of `c` sends `p ↦ ` to the composite of the two `toMap`s
  have hom_toMap :
      ∀ {A₀ B₀ A₀' B₀' A₀'' B₀'' : Sheaf J AddCommGrpCat.{w}}
        {d₀ : A₀ ⟶ B₀} {d₀' : A₀' ⟶ B₀'} {d₀'' : A₀'' ⟶ B₀''}
        (χ₀ : A₀ ⟶ A₀') (χ₁ : B₀ ⟶ B₀') (comm₀ : d₀ ≫ χ₁ = χ₀ ≫ d₀')
        (ψ₀ : A₀' ⟶ A₀'') (ψ₁ : B₀' ⟶ B₀'') (comm₀' : d₀' ≫ ψ₁ = ψ₀ ≫ d₀'')
        (y : QuotientObject J A₀ B₀ d₀),
        y.torsor.toMap ((abelianSheafToGrpSheaf J).map (χ₀ ≫ ψ₀)) ≫
            ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').hom.app y).toIso.hom.hom =
          y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            (y.torsor.map ((abelianSheafToGrpSheaf J).map χ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) := by
    intro A₀ B₀ A₀' B₀' A₀'' B₀'' d₀ d₀' d₀'' χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀' y
    have inv_toMap :
        y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            (y.torsor.map ((abelianSheafToGrpSheaf J).map χ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) ≫
            ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv.app y).toIso.hom.hom =
          y.torsor.toMap ((abelianSheafToGrpSheaf J).map (χ₀ ≫ ψ₀)) := by
      ext U p
      have hsec := hc χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀' y U.unop p 0 0
      have hA' : abelianSheafToGrpSheafObjEquiv A₀' U (Multiplicative.ofAdd 0) = 1 :=
        map_one (abelianSheafToGrpSheafObjEquiv A₀' U)
      have hA'' : abelianSheafToGrpSheafObjEquiv A₀'' U (Multiplicative.ofAdd 0) = 1 :=
        map_one (abelianSheafToGrpSheafObjEquiv A₀'' U)
      rw [hA', hA'', one_smul, one_smul, map_zero, add_zero, hA'', one_smul] at hsec
      change
        (ConcreteCategory.hom (((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv.app y).toIso.hom.hom.hom.app U))
          ((ConcreteCategory.hom
            ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)
                (Sheaf.Torsor.map ((abelianSheafToGrpSheaf J).map χ₀) y.torsor)).hom.app U))
            ((ConcreteCategory.hom
              ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) y.torsor).hom.app U)) p)) =
        (ConcreteCategory.hom
          ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map (χ₀ ≫ ψ₀)) y.torsor).hom.app U)) p
      exact hsec
    have hId :
        ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv.app y).toIso.hom.hom ≫
            ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').hom.app y).toIso.hom.hom = 𝟙 _ :=
      congrArg (fun f : _ ⟶ _ => (QuotientIso.toIso f).hom.hom)
        ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv_hom_id_app y)
    have hassoc :
        (y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            ((y.torsor.map ((abelianSheafToGrpSheaf J).map χ₀)).toMap
                ((abelianSheafToGrpSheaf J).map ψ₀) ≫
              ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv.app y).toIso.hom.hom)) ≫
            ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').hom.app y).toIso.hom.hom =
          y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            ((y.torsor.map ((abelianSheafToGrpSheaf J).map χ₀)).toMap
                ((abelianSheafToGrpSheaf J).map ψ₀) ≫
              (((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').inv.app y).toIso.hom.hom ≫
                ((c χ₀ χ₁ comm₀ ψ₀ ψ₁ comm₀').hom.app y).toIso.hom.hom)) :=
      Category.assoc _ _ _
    rw [← inv_toMap]
    refine hassoc.trans ((congrArg (fun t =>
      y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
        ((y.torsor.map ((abelianSheafToGrpSheaf J).map χ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) ≫ t)) hId).trans ?_)
    exact congrArg
      (y.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫ ·)
      (Category.comp_id _)
  -- from `hι`: `toMap (𝟙)` followed by the `hom` component of `ι` is the identity
  have hom_toMap_unit :
      ∀ {A₀ B₀ : Sheaf J AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
        (y : QuotientObject J A₀ B₀ d₀),
        y.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A₀)) ≫
            ((ι d₀).hom.app y).toIso.hom.hom = 𝟙 _ := by
    intro A₀ B₀ d₀ y
    have inv_eq : ((ι d₀).inv.app y).toIso.hom.hom =
        y.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A₀)) := by
      ext U p
      exact hι d₀ y U.unop p
    have hId :
        ((ι d₀).inv.app y).toIso.hom.hom ≫ ((ι d₀).hom.app y).toIso.hom.hom = 𝟙 _ :=
      congrArg (fun f : _ ⟶ _ => (QuotientIso.toIso f).hom.hom)
        ((ι d₀).inv_hom_id_app y)
    rw [← inv_eq]
    exact hId
  -- the whiskered `ι` acts as `ι` on the first push-forward component
  have whisker_toMap :
      ∀ {A₀ B₀ A₀' B₀' : Sheaf J AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀} {d₀' : A₀' ⟶ B₀'}
        (χ₀ : A₀ ⟶ A₀') (χ₁ : B₀ ⟶ B₀') (commχ : d₀ ≫ χ₁ = χ₀ ≫ d₀')
        {z w : QuotientObject J A₀ B₀ d₀} (f : z ⟶ w),
        z.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            (((QuotientObject.pushforward χ₀ χ₁ commχ).map f).toIso.hom.hom) =
          f.toIso.hom.hom ≫ w.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) := by
    intro A₀ B₀ A₀' B₀' d₀ d₀' χ₀ χ₁ commχ z w f
    simp only [QuotientObject.pushforward, QuotientIso.pushforwardCarrierMap]
    exact Sheaf.Torsor.toMap_mapLift _ _
  constructor
  · apply Iso.ext
    apply NatTrans.ext
    funext x
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    have hM : (abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀) = (abelianSheafToGrpSheaf J).map φ₀ :=
      congrArg ((abelianSheafToGrpSheaf J).map) (Category.id_comp φ₀)
    have qcomp : ∀ {u v w : QuotientObject J A' B' d'} (f : u ⟶ v) (g : v ⟶ w),
        (f ≫ g).toIso.hom.hom = f.toIso.hom.hom ≫ g.toIso.hom.hom := fun f g => rfl
    have qid : ∀ {u : QuotientObject J A' B' d'},
        ((𝟙 u : u ⟶ u)).toIso.hom.hom = (𝟙 u.torsor.sheaf : u.torsor.sheaf ⟶ u.torsor.sheaf) :=
      fun {u} => rfl
    have key : (x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))).toMap
          ((abelianSheafToGrpSheaf J).map φ₀) ≫
          ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom =
        ((ι d).hom.app x).toIso.hom.hom ≫ x.torsor.toMap
          ((abelianSheafToGrpSheaf J).map φ₀) := by
      dsimp only [QuotientObject.pushforward, QuotientIso.pushforwardCarrierMap]
      exact Sheaf.Torsor.toMap_mapLift _ _
    have hLHS :
        ∀ (hcomm : d ≫ 𝟙 B = 𝟙 A ≫ d),
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
            ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom ≫
            ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom ≫
              (𝟙 (((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.sheaf) :
                ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.sheaf ⟶
                  ((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.sheaf) =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) := by
      intro hcomm
      have hL2 := hom_toMap (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm x
      have s1 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
              ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom ≫
                𝟙 _ =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
                ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom) ≫
              (((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom ≫
                𝟙 _) :=
        (Category.assoc _ _ _).symm
      have s2 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
                ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom) ≫
              (((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom ≫
                𝟙 _) =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
                ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom) ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom :=
        congrArg _ (Category.comp_id _)
      have s3 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
                ((c (𝟙 A) (𝟙 B) hcomm φ₀ φ₁ comm).hom.app x).toIso.hom.hom) ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
                (x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))).toMap
                  ((abelianSheafToGrpSheaf J).map φ₀)) ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom :=
        congrArg (· ≫ _) hL2
      have s4 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
                (x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))).toMap
                  ((abelianSheafToGrpSheaf J).map φ₀)) ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom =
            x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
              (((x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))).toMap
                  ((abelianSheafToGrpSheaf J).map φ₀)) ≫
                ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom) :=
        Category.assoc _ _ _
      have s5 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
              (((x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))).toMap
                  ((abelianSheafToGrpSheaf J).map φ₀)) ≫
                ((QuotientObject.pushforward φ₀ φ₁ comm).map ((ι d).hom.app x)).toIso.hom.hom) =
            x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
              (((ι d).hom.app x).toIso.hom.hom ≫
                x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)) :=
        congrArg (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫ ·) key
      have s6 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
              (((ι d).hom.app x).toIso.hom.hom ≫
                x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)) =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
                ((ι d).hom.app x).toIso.hom.hom) ≫
              x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) :=
        (Category.assoc _ _ _).symm
      have s7 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
                ((ι d).hom.app x).toIso.hom.hom) ≫
              x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) =
            𝟙 _ ≫ x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) :=
        congrArg (· ≫ x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀))
          (hom_toMap_unit x)
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
        (Category.id_comp _)))))))
    simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    generalize_proofs h1 h2 hq
    rw [qcomp, qcomp, qid]
    have core :
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A ≫ φ₀)) ≫
            eqToHom (congrArg (fun o : QuotientObject J A' B' d' => o.torsor.sheaf) hq) =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) := by
      cases hq
      cases hM
      exact Category.comp_id _
    exact congrArg (fun k => (ConcreteCategory.hom (k.hom.app X)).toFun p)
      ((hLHS h2).trans (core.symm.trans (congrArg _ (eqToHom_torsor hq))))
  · apply Iso.ext
    apply NatTrans.ext
    funext x
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    have hM : (abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A') = (abelianSheafToGrpSheaf J).map φ₀ :=
      congrArg ((abelianSheafToGrpSheaf J).map) (Category.comp_id φ₀)
    have qcomp : ∀ {u v w : QuotientObject J A' B' d'} (f : u ⟶ v) (g : v ⟶ w),
        (f ≫ g).toIso.hom.hom = f.toIso.hom.hom ≫ g.toIso.hom.hom := fun f g => rfl
    have qid : ∀ {u : QuotientObject J A' B' d'},
        ((𝟙 u : u ⟶ u)).toIso.hom.hom = (𝟙 u.torsor.sheaf : u.torsor.sheaf ⟶ u.torsor.sheaf) :=
      fun {u} => rfl
    have hLHS :
        ∀ (hcomm : d' ≫ 𝟙 B' = 𝟙 A' ≫ d'),
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
            ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom ≫
            ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom ≫
              (𝟙 (((pushforward φ₀ φ₁ comm).obj x).torsor.sheaf) :
                ((pushforward φ₀ φ₁ comm).obj x).torsor.sheaf ⟶
                  ((pushforward φ₀ φ₁ comm).obj x).torsor.sheaf) =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) := by
      intro hcomm
      have hR2 := hom_toMap φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm x
      have s1 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
              ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom ≫
              ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom ≫
                𝟙 _ =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
                ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom) ≫
              (((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom ≫
                𝟙 _) :=
        (Category.assoc _ _ _).symm
      have s2 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
                ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom) ≫
              (((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom ≫
                𝟙 _) =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
                ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom) ≫
              ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom :=
        congrArg _ (Category.comp_id _)
      have s3 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
                ((c φ₀ φ₁ comm (𝟙 A') (𝟙 B') hcomm).hom.app x).toIso.hom.hom) ≫
              ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom =
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
                (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map (𝟙 A'))) ≫
              ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom :=
        congrArg (· ≫ _) hR2
      have s4 :
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
                (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map (𝟙 A'))) ≫
              ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom =
            x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
              (((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map (𝟙 A'))) ≫
                ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom) :=
        Category.assoc _ _ _
      have s5 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
              (((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map (𝟙 A'))) ≫
                ((ι d').hom.app ((pushforward φ₀ φ₁ comm).obj x)).toIso.hom.hom) =
            x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
              𝟙 _ :=
        congrArg (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫ ·) (hom_toMap_unit
          ((pushforward φ₀ φ₁ comm).obj x))
      have s6 :
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫ 𝟙 _ =
            x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) :=
        Category.comp_id _
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    generalize_proofs h1 h2 hq
    rw [qcomp, qcomp, qid]
    have core :
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ 𝟙 A')) ≫
            eqToHom (congrArg (fun o : QuotientObject J A' B' d' => o.torsor.sheaf) hq) =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) := by
      cases hq
      cases hM
      exact Category.comp_id _
    exact congrArg (fun k => (ConcreteCategory.hom (k.hom.app X)).toFun p)
      ((hLHS h2).trans (core.symm.trans (congrArg _ (eqToHom_torsor hq))))

end HodgeAtoms.Stack
