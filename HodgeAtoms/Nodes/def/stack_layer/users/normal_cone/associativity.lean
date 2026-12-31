module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

/-!
# Associativity of the canonical compositor

For any family `c` of natural isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the formula of the
canonical compositor, the two ways of comparing `h(χ ∘ ψ ∘ φ)` with `h(φ) ⋙ h(ψ) ⋙ h(χ)` agree.

This restates, on TauCeti's torsors, the project's old `coherence.associativity`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- For a family `c` of comparison isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` with the formula of the
canonical compositor, `c` is associative. -/
@[blueprint "def.stack_layer.users.normal_cone.associativity"]
theorem QuotientObject.canonical_pushforward_associativity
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
    ∀ {A B A' B' A'' B'' A''' B''' : Sheaf J AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} {d''' : A''' ⟶ B'''}
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
      (χ₀ : A'' ⟶ A''') (χ₁ : B'' ⟶ B''') (comm'' : d'' ≫ χ₁ = χ₀ ≫ d'''),
      c (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])
          χ₀ χ₁ comm'' ≪≫ Functor.isoWhiskerRight (c φ₀ φ₁ comm ψ₀ ψ₁ comm') _ ≪≫
          Functor.associator _ _ _ =
        eqToIso (by simp only [Category.assoc]) ≪≫
          c φ₀ φ₁ comm (ψ₀ ≫ χ₀) (ψ₁ ≫ χ₁)
            (by rw [← Category.assoc, comm', Category.assoc, comm'', Category.assoc]) ≪≫
          Functor.isoWhiskerLeft _ (c ψ₀ ψ₁ comm' χ₀ χ₁ comm'') := by
  intro A B A' B' A'' B'' A''' B''' d d' d'' d''' φ₀ φ₁ comm ψ₀ ψ₁ comm' χ₀ χ₁ comm''
  -- `c.hom` is the unique torsor map sending `[p, 1]` to `[[p, 1], 1]`.
  have hom_toMap :
      ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (x : QuotientObject J A B d),
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀)) ≫
            ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom =
          x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
              ((abelianSheafToGrpSheaf J).map ψ₀) := by
    intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm' x
    have inv_toMap :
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
    have hId :
        ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom ≫
            ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x).toIso.hom.hom = 𝟙 _ :=
      congrArg (fun f : _ ⟶ _ => (QuotientIso.toIso f).hom.hom)
        ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv_hom_id_app x)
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
    rw [← inv_toMap]
    refine hassoc.trans ((congrArg (fun t =>
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
        ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
            ((abelianSheafToGrpSheaf J).map ψ₀) ≫ t)) hId).trans ?_)
    exact congrArg
      (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫ ·)
      (Category.comp_id _)
  have whisker_toMap {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (χ₀ : A ⟶ A') (χ₁ : B ⟶ B') (commχ : d ≫ χ₁ = χ₀ ≫ d')
      {z w : QuotientObject J A B d} (f : z ⟶ w) :
      z.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
          (((QuotientObject.pushforward χ₀ χ₁ commχ).map f).toIso.hom.hom) =
        f.toIso.hom.hom ≫ w.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) := by
    simp only [QuotientObject.pushforward, QuotientIso.pushforwardCarrierMap]
    exact Sheaf.Torsor.toMap_mapLift _ _
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  simp only [Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Category.comp_id]
  -- Quotient composition is torsor composition, and that is sheaf composition.
  have qcomp {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
      {x y z : QuotientObject J A B d} (f : x ⟶ y) (g : y ⟶ z) :
      (f ≫ g).toIso.hom.hom = f.toIso.hom.hom ≫ g.toIso.hom.hom := rfl
  -- `eqToHom` of quotient objects is the identity on the underlying sheaf of torsors.
  have eqToHom_sheaf {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
      {y z : QuotientObject J A B d} (h : y = z) :
      (eqToHom h).toIso.hom.hom =
        eqToHom (congrArg (fun o : QuotientObject J A B d => o.torsor.sheaf) h) := by
    cases h
    rfl
  let G := abelianSheafToGrpSheaf J
  let t3 := x.torsor.toMap (G.map ((φ₀ ≫ ψ₀) ≫ χ₀))
  let cLq := (c (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
      (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) χ₀ χ₁ comm'').hom.app x
  let mLq := (QuotientObject.pushforward χ₀ χ₁ comm'').map
      ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x)
  let cLsh := cLq.toIso.hom.hom
  let mLsh := mLq.toIso.hom.hom
  let fφψ := (c φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.app x
  let cRq := (c φ₀ φ₁ comm (ψ₀ ≫ χ₀) (ψ₁ ≫ χ₁)
      (by rw [← Category.assoc, comm', Category.assoc, comm'', Category.assoc])).hom.app x
  let c3q := (c ψ₀ ψ₁ comm' χ₀ χ₁ comm'').hom.app
      ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
  have commψφ : d ≫ φ₁ ≫ ψ₁ = (φ₀ ≫ ψ₀) ≫ d'' := by
    rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]
  have commψχ : d' ≫ ψ₁ ≫ χ₁ = (ψ₀ ≫ χ₀) ≫ d''' := by
    rw [← Category.assoc, comm', Category.assoc, comm'', Category.assoc]
  have commL : d ≫ (φ₁ ≫ ψ₁) ≫ χ₁ = ((φ₀ ≫ ψ₀) ≫ χ₀) ≫ d''' := by
    rw [← Category.assoc, commψφ, Category.assoc, comm'', ← Category.assoc]
  have commR : d ≫ φ₁ ≫ ψ₁ ≫ χ₁ = (φ₀ ≫ ψ₀ ≫ χ₀) ≫ d''' := by
    rw [← Category.assoc, comm, Category.assoc, commψχ, ← Category.assoc]
  have hF :
      QuotientObject.pushforward ((φ₀ ≫ ψ₀) ≫ χ₀) ((φ₁ ≫ ψ₁) ≫ χ₁) commL =
        QuotientObject.pushforward (φ₀ ≫ ψ₀ ≫ χ₀) (φ₁ ≫ ψ₁ ≫ χ₁) commR := by
    simp only [Category.assoc]
  have hobj :
      (QuotientObject.pushforward ((φ₀ ≫ ψ₀) ≫ χ₀) ((φ₁ ≫ ψ₁) ≫ χ₁) commL).obj x =
        (QuotientObject.pushforward (φ₀ ≫ ψ₀ ≫ χ₀) (φ₁ ≫ ψ₁ ≫ χ₁) commR).obj x :=
    congrArg (fun F => F.obj x) hF
  let eQ := eqToHom hobj
  let eSh := eQ.toIso.hom.hom
  let cRsh := cRq.toIso.hom.hom
  let c3sh := c3q.toIso.hom.hom
  have hφ : G.map ((φ₀ ≫ ψ₀) ≫ χ₀) = G.map (φ₀ ≫ ψ₀ ≫ χ₀) :=
    congrArg G.map (Category.assoc φ₀ ψ₀ χ₀)
  have eSheaf :
      eSh = eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ) :=
    (eqToHom_sheaf hobj).trans (congrArg eqToHom (proof_irrel
      (congrArg (fun o : QuotientObject J A''' B''' d''' => o.torsor.sheaf) hobj)
      (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ)))
  let normal :=
    x.torsor.toMap (G.map φ₀) ≫
      ((x.torsor.map (G.map φ₀)).toMap (G.map ψ₀) ≫
        (((x.torsor.map (G.map φ₀)).map (G.map ψ₀)).toMap (G.map χ₀)))
  have left_eq : t3 ≫ (cLq ≫ mLq).toIso.hom.hom = normal := by
    have s1 : t3 ≫ (cLq ≫ mLq).toIso.hom.hom = t3 ≫ cLsh ≫ mLsh :=
      congrArg (t3 ≫ ·) (qcomp cLq mLq)
    have s2 : t3 ≫ cLsh ≫ mLsh = (t3 ≫ cLsh) ≫ mLsh :=
      (Category.assoc t3 cLsh mLsh).symm
    have hL1 := hom_toMap (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
      (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) χ₀ χ₁ comm'' x
    have s3 : (t3 ≫ cLsh) ≫ mLsh =
        (x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
          (x.torsor.map (G.map (φ₀ ≫ ψ₀))).toMap (G.map χ₀)) ≫ mLsh :=
      congrArg (· ≫ mLsh) hL1
    have s4 :
        (x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
          (x.torsor.map (G.map (φ₀ ≫ ψ₀))).toMap (G.map χ₀)) ≫ mLsh =
        x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
          ((x.torsor.map (G.map (φ₀ ≫ ψ₀))).toMap (G.map χ₀) ≫ mLsh) :=
      Category.assoc _ _ _
    have hW := whisker_toMap χ₀ χ₁ comm'' fφψ
    have s5 :
        x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
            ((x.torsor.map (G.map (φ₀ ≫ ψ₀))).toMap (G.map χ₀) ≫ mLsh) =
          x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
            (fφψ.toIso.hom.hom ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                  QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀)) :=
      congrArg (x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫ ·) hW
    have s6 :
        x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫
            (fφψ.toIso.hom.hom ≫
              ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                  QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀)) =
          (x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫ fφψ.toIso.hom.hom) ≫
            ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀) :=
      (Category.assoc _ _ _).symm
    have hL2 := hom_toMap φ₀ φ₁ comm ψ₀ ψ₁ comm' x
    have s7 :
        (x.torsor.toMap (G.map (φ₀ ≫ ψ₀)) ≫ fφψ.toIso.hom.hom) ≫
            ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀) =
          (x.torsor.toMap (G.map φ₀) ≫ (x.torsor.map (G.map φ₀)).toMap (G.map ψ₀)) ≫
            ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀) :=
      congrArg (· ≫ ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
        QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀)) hL2
    have s8 :
        (x.torsor.toMap (G.map φ₀) ≫ (x.torsor.map (G.map φ₀)).toMap (G.map ψ₀)) ≫
            ((QuotientObject.pushforward φ₀ φ₁ comm ⋙
                QuotientObject.pushforward ψ₀ ψ₁ comm').obj x).torsor.toMap (G.map χ₀) =
          normal :=
      Category.assoc _ _ _
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  have right_eq : t3 ≫ (eQ ≫ cRq ≫ c3q).toIso.hom.hom = normal := by
    have splitR : (eQ ≫ cRq ≫ c3q).toIso.hom.hom = eSh ≫ cRsh ≫ c3sh :=
      (qcomp eQ (cRq ≫ c3q)).trans (congrArg (eSh ≫ ·) (qcomp cRq c3q))
    have s1 : t3 ≫ (eQ ≫ cRq ≫ c3q).toIso.hom.hom = t3 ≫ eSh ≫ cRsh ≫ c3sh :=
      congrArg (t3 ≫ ·) splitR
    have s2 : t3 ≫ eSh ≫ cRsh ≫ c3sh =
        t3 ≫ eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ) ≫ cRsh ≫ c3sh :=
      congrArg (fun e => t3 ≫ e ≫ cRsh ≫ c3sh) eSheaf
    have s3 :
        t3 ≫ eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ) ≫ cRsh ≫ c3sh =
          (t3 ≫ eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ)) ≫ (cRsh ≫ c3sh) :=
      (Category.assoc _ _ _).symm
    have core :
        x.torsor.toMap (G.map ((φ₀ ≫ ψ₀) ≫ χ₀)) ≫
            eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ) =
          x.torsor.toMap (G.map (φ₀ ≫ ψ₀ ≫ χ₀)) := by
      cases hφ
      exact Category.comp_id _
    have s4 :
        (t3 ≫ eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ)) ≫ (cRsh ≫ c3sh) =
          x.torsor.toMap (G.map (φ₀ ≫ ψ₀ ≫ χ₀)) ≫ (cRsh ≫ c3sh) :=
      congrArg (· ≫ (cRsh ≫ c3sh)) core
    have s5 : x.torsor.toMap (G.map (φ₀ ≫ ψ₀ ≫ χ₀)) ≫ (cRsh ≫ c3sh) =
        (x.torsor.toMap (G.map (φ₀ ≫ ψ₀ ≫ χ₀)) ≫ cRsh) ≫ c3sh :=
      (Category.assoc _ _ _).symm
    have hR1 := hom_toMap φ₀ φ₁ comm (ψ₀ ≫ χ₀) (ψ₁ ≫ χ₁)
      (by rw [← Category.assoc, comm', Category.assoc, comm'', Category.assoc]) x
    have s6 : (x.torsor.toMap (G.map (φ₀ ≫ ψ₀ ≫ χ₀)) ≫ cRsh) ≫ c3sh =
        (x.torsor.toMap (G.map φ₀) ≫
          (x.torsor.map (G.map φ₀)).toMap (G.map (ψ₀ ≫ χ₀))) ≫ c3sh :=
      congrArg (· ≫ c3sh) hR1
    have s7 :
        (x.torsor.toMap (G.map φ₀) ≫ (x.torsor.map (G.map φ₀)).toMap (G.map (ψ₀ ≫ χ₀))) ≫ c3sh =
          x.torsor.toMap (G.map φ₀) ≫
            ((x.torsor.map (G.map φ₀)).toMap (G.map (ψ₀ ≫ χ₀)) ≫ c3sh) :=
      Category.assoc _ _ _
    have hR2 := hom_toMap ψ₀ ψ₁ comm' χ₀ χ₁ comm''
      ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
    have s8 :
        x.torsor.toMap (G.map φ₀) ≫
            ((x.torsor.map (G.map φ₀)).toMap (G.map (ψ₀ ≫ χ₀)) ≫ c3sh) =
          normal :=
      congrArg (x.torsor.toMap (G.map φ₀) ≫ ·) hR2
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  exact left_eq.trans right_eq.symm

end HodgeAtoms.Stack
