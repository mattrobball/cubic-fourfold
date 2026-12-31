module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- The selected compositor unfolds to the choice made by the quotient-stack pushforward
coherence theorem. -/
@[blueprint "HodgeAtoms.Stack.QuotientObject.canonicalPushforwardCompositor_eq_choice"]
theorem QuotientObject.canonicalPushforwardCompositor_eq_choice
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'') :
    QuotientObject.canonicalPushforwardCompositor (J := J) φ₀ φ₁ comm ψ₀ ψ₁ comm' =
      Classical.choose (Classical.choose_spec
        (QuotientObject.pushforward_coherence (J := J))) φ₀ φ₁ comm ψ₀ ψ₁ comm' := by
  rfl

/-- The canonical compositor satisfies the inverse formula of the coherence theorem:
its inverse sends `ν'' • [ν' • [p, 0], 0]` to `(ψ₀ ν' + ν'') • [p, 0]`. -/
@[blueprint "HodgeAtoms.Stack.QuotientObject.canonicalPushforwardCompositor_formula"]
theorem QuotientObject.canonicalPushforwardCompositor_formula
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
      (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X))
      (ν' : A'.obj.obj (op X)) (ν'' : A''.obj.obj (op X)),
      ((QuotientObject.canonicalPushforwardCompositor (J := J)
        φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom.hom.app (op X)
          (abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') •
            ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
              (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)) =
        abelianSheafToGrpSheafObjEquiv A'' (op X)
            (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν'')) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app (op X) p := by
  intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm' x X p ν' ν''
  exact (Classical.choose_spec (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J)))).2.2.2.2.2
      φ₀ φ₁ comm ψ₀ ψ₁ comm' x X p ν' ν''

/-- On a torsor generator the canonical comparison for a composite gives the
successive generators of the two contracted products. -/
@[blueprint "HodgeAtoms.Stack.QuotientObject.canonicalPushforwardCompositor_toMap"]
theorem QuotientObject.canonicalPushforwardCompositor_toMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (x : QuotientObject J A B d) :
    x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
        ((QuotientObject.canonicalPushforwardCompositor (J := J)
          φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
        (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ₀) := by
  have hId2 : ((QuotientObject.canonicalPushforwardCompositor (J := J)
      φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom ≫
      ((QuotientObject.canonicalPushforwardCompositor (J := J)
      φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom = 𝟙 _ :=
    congrArg (fun f : _ ⟶ _ => (QuotientIso.toIso f).hom.hom)
      ((QuotientObject.canonicalPushforwardCompositor (J := J)
      φ₀ φ₁ comm ψ₀ ψ₁ comm').inv_hom_id_app x)
  have inv_toMap2 :
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
          (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) ≫
          ((QuotientObject.canonicalPushforwardCompositor (J := J)
            φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom =
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) := by
    ext U p
    have hsec := QuotientObject.canonicalPushforwardCompositor_formula φ₀ φ₁ comm ψ₀ ψ₁ comm'
      x U.unop p 0 0
    have hA' : abelianSheafToGrpSheafObjEquiv A' U (Multiplicative.ofAdd 0) = 1 :=
      map_one (abelianSheafToGrpSheafObjEquiv A' U)
    have hA'' : abelianSheafToGrpSheafObjEquiv A'' U (Multiplicative.ofAdd 0) = 1 :=
      map_one (abelianSheafToGrpSheafObjEquiv A'' U)
    rw [hA', hA'', one_smul, one_smul, map_zero, add_zero, hA'', one_smul] at hsec
    change
      (ConcreteCategory.hom (((QuotientObject.canonicalPushforwardCompositor (J := J)
        φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom.hom.app U))
        ((ConcreteCategory.hom
          ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)
              (Sheaf.Torsor.map ((abelianSheafToGrpSheaf J).map φ₀) x.torsor)).hom.app U))
          ((ConcreteCategory.hom
            ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) x.torsor).hom.app U)) p)) =
      (ConcreteCategory.hom
        ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) x.torsor).hom.app U)) p
    exact hsec
  have hassoc :
      (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
          ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) ≫
            ((QuotientObject.canonicalPushforwardCompositor (J := J)
              φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom)) ≫
          ((QuotientObject.canonicalPushforwardCompositor (J := J)
            φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
          ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) ≫
            (((QuotientObject.canonicalPushforwardCompositor (J := J)
              φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom ≫
              ((QuotientObject.canonicalPushforwardCompositor (J := J)
              φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom)) :=
    Category.assoc _ _ _
  rw [← inv_toMap2]
  refine hassoc.trans ((congrArg (fun t =>
    x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
      ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
          ((abelianSheafToGrpSheaf J).map ψ₀) ≫ t)) hId2).trans ?_)
  exact congrArg
    (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫ ·)
    (Category.comp_id _)

/-- Uniqueness: any family of natural isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` that satisfies the
coherence inverse formula agrees with the canonical one on every component. Together with the
formula above this shows the canonical compositor is the unique family satisfying the formula, so
the choice in its definition cannot affect users. -/
@[blueprint "HodgeAtoms.Stack.QuotientObject.canonicalPushforwardCompositor_unique"]
theorem QuotientObject.canonicalPushforwardCompositor_unique
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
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
      (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      c φ₀ φ₁ comm ψ₀ ψ₁ comm' =
        QuotientObject.canonicalPushforwardCompositor (J := J) φ₀ φ₁ comm ψ₀ ψ₁ comm' := by
  intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm'
  apply Iso.ext
  apply NatTrans.ext
  funext x
  have hId1 : ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom ≫
      ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom = 𝟙 _ :=
    congrArg (fun f : _ ⟶ _ => (QuotientIso.toIso f).hom.hom)
      ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv_hom_id_app x)
  have inv_toMap1 :
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
          (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) ≫
          ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom =
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) := by
    ext U p
    have hsec := hc φ₀ φ₁ comm ψ₀ ψ₁ comm' x U.unop p 0 0
    have hA' : abelianSheafToGrpSheafObjEquiv A' U (Multiplicative.ofAdd 0) = 1 :=
      map_one (abelianSheafToGrpSheafObjEquiv A' U)
    have hA'' : abelianSheafToGrpSheafObjEquiv A'' U (Multiplicative.ofAdd 0) = 1 :=
      map_one (abelianSheafToGrpSheafObjEquiv A'' U)
    rw [hA', hA'', one_smul, one_smul, map_zero, add_zero, hA'', one_smul] at hsec
    change
      (ConcreteCategory.hom (((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom.hom.app U))
        ((ConcreteCategory.hom
          ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)
              (Sheaf.Torsor.map ((abelianSheafToGrpSheaf J).map φ₀) x.torsor)).hom.app U))
          ((ConcreteCategory.hom
            ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) x.torsor).hom.app U)) p)) =
      (ConcreteCategory.hom
        ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) x.torsor).hom.app U)) p
    exact hsec
  have hom_toMap1 :
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
          ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
          (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) := by
    have hassoc :
        (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                ((abelianSheafToGrpSheaf J).map ψ₀) ≫
              ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom)) ≫
            ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                ((abelianSheafToGrpSheaf J).map ψ₀) ≫
              (((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom ≫
                ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom)) :=
      Category.assoc _ _ _
    rw [← inv_toMap1]
    refine hassoc.trans ((congrArg (fun t =>
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
        ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) ≫ t)) hId1).trans ?_)
    exact congrArg
      (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫ ·)
      (Category.comp_id _)
  have hom_toMap2 := QuotientObject.canonicalPushforwardCompositor_toMap
    φ₀ φ₁ comm ψ₀ ψ₁ comm' x
  have hhom : x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
      ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
    x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
      ((QuotientObject.canonicalPushforwardCompositor (J := J)
        φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom :=
    hom_toMap1.trans hom_toMap2.symm
  apply QuotientIso.ext
  apply Iso.ext
  exact Sheaf.Torsor.map_hom_ext hhom

end HodgeAtoms.Stack

end
