module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.Sheafification

public section

open CategoryTheory
open Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- If sheafification of presheaves of sets exists and inverts exactly the locally bijective maps,
then so does sheafification of presheaves of abelian groups. -/
@[blueprint "abelian_sheafification_of_type_sheafification"]
theorem abelianSheafification_of_typeSheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    HasWeakSheafify J AddCommGrpCat.{w} ∧ J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  -- First: every presheaf of abelian groups receives a universal map into a sheaf of
  -- abelian groups whose underlying set sheaf is the set sheafification.
  have key : ∀ (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}),
      ∃ (S : Sheaf J AddCommGrpCat.{w}) (u : P ⟶ (sheafToPresheaf J AddCommGrpCat.{w}).obj S),
        (∀ (Q : Sheaf J AddCommGrpCat.{w})
          (g : P ⟶ (sheafToPresheaf J AddCommGrpCat.{w}).obj Q),
          ∃! (h : S ⟶ Q),
            u ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map h = g)
          ∧ J.W (Functor.whiskerRight u (forget AddCommGrpCat.{w})) := by
    intro P
    set T := sheafify J (P ⋙ forget (AddCommGrpCat.{w})) with hTdef
    set η := toSheafify J (P ⋙ forget (AddCommGrpCat.{w})) with hηdef
    have hTsep : Presheaf.IsSeparated J T := ((presheafToSheaf J (Type w)).obj
      (P ⋙ forget (AddCommGrpCat.{w}))).property.isSeparated
    -- the forget-functor map is the P-map as a function.
    have hforgetP : ∀ {Y X : C} (f : Y ⟶ X) (x : ToType (P.obj (op X))),
        (P ⋙ forget (AddCommGrpCat.{w})).map f.op x = P.map f.op x := by
      intro Y X f x; rfl
    have hforgetQ : ∀ {Y X : C} (f : Y ⟶ X) (x y : ToType (P.obj (op X))),
        P.map f.op x = P.map f.op y → P.map f.op (-x) = P.map f.op (-y) := by
      intro Y X f x y h
      rw [AddMonoidHom.map_neg, AddMonoidHom.map_neg, h]
    have hforgetA : ∀ {Y X : C} (f : Y ⟶ X) (x y z w : ToType (P.obj (op X))),
        P.map f.op x = P.map f.op z → P.map f.op y = P.map f.op w
        → P.map f.op (x + y) = P.map f.op (z + w) := by
      intro Y X f x y z w h1 h2
      rw [AddMonoidHom.map_add, AddMonoidHom.map_add, congrArg₂ (· + ·) h1 h2]
    -- the equalizer sieve of two η-equal sections is covering, so η respects `-`.
    have app_eq_neg : ∀ {X : C} {a a' : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op X))},
        η.app (op X) a = η.app (op X) a' → η.app (op X) (-(a : ToType (P.obj (op X))))
          = η.app (op X) (-(a' : ToType (P.obj (op X)))) := by
      intro X a a' h
      refine hTsep X (Presheaf.equalizerSieve (F := P ⋙ forget (AddCommGrpCat.{w})) a a')
        (Presheaf.equalizerSieve_mem J η a a' h) _ _ ?_
      intro Z g hg
      have hg' : P.map g.op a = P.map g.op a' := hg
      show T.map g.op (η.app (op X) (-a)) = T.map g.op (η.app (op X) (-a'))
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
        hforgetP, hforgetP]
      exact congrArg _ (hforgetQ g a a' hg')
    -- and likewise for `+`.
    have app_eq_add : ∀ {X : C} {a a' b b' : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op X))},
        η.app (op X) a = η.app (op X) a' → η.app (op X) b = η.app (op X) b'
        → η.app (op X) ((a : ToType (P.obj (op X))) + (b : ToType (P.obj (op X))))
          = η.app (op X) ((a' : ToType (P.obj (op X))) + (b' : ToType (P.obj (op X)))) := by
      intro X a a' b b' ha hb
      refine hTsep X (Presheaf.equalizerSieve (F := P ⋙ forget (AddCommGrpCat.{w})) a a'
        ⊓ Presheaf.equalizerSieve (F := P ⋙ forget (AddCommGrpCat.{w})) b b')
        (J.intersection_covering
          (Presheaf.equalizerSieve_mem J η a a' ha)
          (Presheaf.equalizerSieve_mem J η b b' hb)) _ _ ?_
      intro Z g hg
      have hga : P.map g.op a = P.map g.op a' := hg.1
      have hgb : P.map g.op b = P.map g.op b' := hg.2
      show T.map g.op (η.app (op X) ((a : ToType (P.obj (op X))) + (b : ToType (P.obj (op X)))))
        = T.map g.op (η.app (op X) ((a' : ToType (P.obj (op X))) + (b' : ToType (P.obj (op X)))))
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
        hforgetP, hforgetP]
      exact congrArg _ (hforgetA g a b a' b' hga hgb)
    -- the candidate for negation: unique element of T.obj (op X) restricting to `η`-negatives.
    have hNeg : ∀ (X : C) (s : ToType (T.obj (op X))),
        ∃! (x : ToType (T.obj (op X))),
          ∀ ⦃Y : C⦄ (f : Y ⟶ X) (a : ToType (P.obj (op Y)))
            (ha : η.app (op Y) a = T.map f.op s),
            T.map f.op x = η.app (op Y) (-a) := by
      intro X s
      set S := Presheaf.imageSieve η s with hSdef
      have hS : S ∈ J X := Presheaf.imageSieve_mem J η s
      set r₀ := Presieve.FamilyOfElements.localPreimage η s with hr₀def
      have hr₀isAm : r₀.map η |>.IsAmalgamation s :=
        Presieve.FamilyOfElements.isAmalgamation_map_localPreimage η s
      set rN : Presieve.FamilyOfElements (P ⋙ forget (AddCommGrpCat.{w})) S.arrows :=
        fun Y f hf => -(r₀ f hf) with hrNdef
      have hCompat : (rN.map η).Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ fac
        set a₁ := r₀ f₁ h₁ with ha₁def
        set a₂ := r₀ f₂ h₂ with ha₂def
        have ha₁ : η.app (op Y₁) a₁ = T.map f₁.op s :=
          Presheaf.app_localPreimage η s f₁ h₁
        have ha₂ : η.app (op Y₂) a₂ = T.map f₂.op s :=
          Presheaf.app_localPreimage η s f₂ h₂
        have ha₀ : η.app (op Z) (P.map g₁.op a₁) = T.map (f₁.op ≫ g₁.op) s := by
          rw [← hforgetP, NatTrans.naturality_apply, ha₁,
            CategoryTheory.Functor.map_comp]
          rfl
        have hb₀ : η.app (op Z) (P.map g₂.op a₂) = T.map (f₂.op ≫ g₂.op) s := by
          rw [← hforgetP, NatTrans.naturality_apply, ha₂,
            CategoryTheory.Functor.map_comp]
          rfl
        have hcomp : T.map (f₁.op ≫ g₁.op) s = T.map (f₂.op ≫ g₂.op) s := by
          rw [← op_comp, fac, op_comp]
        show T.map g₁.op (η.app (op Y₁) (-(r₀ f₁ h₁))) = T.map g₂.op (η.app (op Y₂) (-(r₀ f₂ h₂)))
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hforgetP, hforgetP]
        have negleft : η.app (op Z) (P.map g₁.op (-(r₀ f₁ h₁)))
            = η.app (op Z) (-(P.map g₁.op (r₀ f₁ h₁))) :=
          congrArg _ (AddMonoidHom.map_neg (P.map g₁.op).hom' (r₀ f₁ h₁))
        have negright : η.app (op Z) (P.map g₂.op (-(r₀ f₂ h₂)))
            = η.app (op Z) (-(P.map g₂.op (r₀ f₂ h₂))) :=
          congrArg _ (AddMonoidHom.map_neg (P.map g₂.op).hom' (r₀ f₂ h₂))
        rw [negleft, negright]
        exact app_eq_neg (ha₀.trans (hcomp.trans hb₀.symm))
      set glued := (((presheafToSheaf J (Type w)).obj (P ⋙ forget (AddCommGrpCat.{w}))).property.isSheafFor
        S hS).amalgamate (rN.map η) hCompat with hglueddef
      have hAmalg := (((presheafToSheaf J (Type w)).obj (P ⋙ forget (AddCommGrpCat.{w}))).property.isSheafFor
        S hS).isAmalgamation hCompat
      refine ⟨glued, ?_, ?_⟩
      · -- the candidate property: glued restricts to `η`-negatives of preimages.
        intro Y f a ha
        apply hTsep Y (S.pullback f) (J.pullback_stable f hS)
        intro Z g hg
        have hgf : S (g ≫ f) := hg
        have hpfun : η.app (op Z) (r₀ (g ≫ f) hgf) = T.map (g ≫ f).op s :=
          Presheaf.app_localPreimage η s (g ≫ f) hgf
        have hpfun2 : η.app (op Z) (P.map g.op a) = T.map (g ≫ f).op s := by
          rw [← hforgetP, NatTrans.naturality_apply, ha, op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have hq1 : T.map g.op (T.map f.op glued) = T.map (g ≫ f).op glued := by
          rw [op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have hAm1 : T.map (g ≫ f).op glued = η.app (op Z) (-(r₀ (g ≫ f) hgf)) :=
          hAmalg (g ≫ f) hgf
        have hEta2 : T.map g.op (η.app (op Y) (-a)) = η.app (op Z) (-(P.map g.op a)) := by
          rw [← NatTrans.naturality_apply, hforgetP]
          exact congrArg _ (AddMonoidHom.map_neg (P.map g.op).hom' a)
        exact hq1.trans (hAm1.trans ((app_eq_neg (hpfun.trans hpfun2.symm)).trans hEta2.symm))
      · -- uniqueness: two candidates agree on the cover.
        intro y hy
        refine (hTsep X S hS glued y ?_).symm
        intro Z g hg
        have hg' := hg
        obtain ⟨a₀, hS₀⟩ := hg'
        have hpre : η.app (op Z) (r₀ g hg) = η.app (op Z) a₀ :=
          (Presheaf.app_localPreimage η s g hg).trans hS₀.symm
        exact (hAmalg g hg).trans ((app_eq_neg hpre).trans (hy g a₀ hS₀).symm)
    -- the candidate for addition: unique element of T.obj (op X) restricting to `η`-sums.
    have hAdd : ∀ (X : C) (s t : ToType (T.obj (op X))),
        ∃! (x : ToType (T.obj (op X))),
          ∀ ⦃Y : C⦄ (f : Y ⟶ X) (a : ToType (P.obj (op Y)))
            (ha : η.app (op Y) a = T.map f.op s)
            (b : ToType (P.obj (op Y))) (hb : η.app (op Y) b = T.map f.op t),
            T.map f.op x = η.app (op Y) (a + b) := by
      intro X s t
      set S := Presheaf.imageSieve η s ⊓ Presheaf.imageSieve η t with hSdef
      have hS : S ∈ J X := J.intersection_covering (Presheaf.imageSieve_mem J η s)
        (Presheaf.imageSieve_mem J η t)
      have hS1 : S ≤ Presheaf.imageSieve η s := fun _ _ hf => hf.1
      have hS2 : S ≤ Presheaf.imageSieve η t := fun _ _ hf => hf.2
      set r₀s := (Presieve.FamilyOfElements.localPreimage η s).restrict hS1 with hr₀sdef
      set r₀t := (Presieve.FamilyOfElements.localPreimage η t).restrict hS2 with hr₀tdef
      have hr₀sAm : (r₀s.map η).IsAmalgamation s := by
        rw [Presieve.FamilyOfElements.restrict_map]
        apply Presieve.isAmalgamation_restrict
        apply Presieve.FamilyOfElements.isAmalgamation_map_localPreimage
      have hr₀tAm : (r₀t.map η).IsAmalgamation t := by
        rw [Presieve.FamilyOfElements.restrict_map]
        apply Presieve.isAmalgamation_restrict
        apply Presieve.FamilyOfElements.isAmalgamation_map_localPreimage
      set famPlus : Presieve.FamilyOfElements (P ⋙ forget (AddCommGrpCat.{w})) S.arrows :=
        fun Y f hf => (r₀s f hf) + (r₀t f hf) with hfPdef
      have hCompat : (famPlus.map η).Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ fac
        set a₁ := r₀s f₁ h₁ with ha₁def
        set b₁ := r₀t f₁ h₁ with hb₁def
        set a₂ := r₀s f₂ h₂ with ha₂def
        set b₂ := r₀t f₂ h₂ with hb₂def
        have h₁s : η.app (op Y₁) a₁ = T.map f₁.op s := (hr₀sAm f₁ h₁).symm
        have h₂s : η.app (op Y₂) a₂ = T.map f₂.op s := (hr₀sAm f₂ h₂).symm
        have h₁t : η.app (op Y₁) b₁ = T.map f₁.op t := (hr₀tAm f₁ h₁).symm
        have h₂t : η.app (op Y₂) b₂ = T.map f₂.op t := (hr₀tAm f₂ h₂).symm
        have ha₀ : η.app (op Z) (P.map g₁.op a₁) = T.map (f₁.op ≫ g₁.op) s := by
          rw [← hforgetP, NatTrans.naturality_apply, h₁s, CategoryTheory.Functor.map_comp]
          rfl
        have ha₂₀ : η.app (op Z) (P.map g₂.op a₂) = T.map (f₂.op ≫ g₂.op) s := by
          rw [← hforgetP, NatTrans.naturality_apply, h₂s, CategoryTheory.Functor.map_comp]
          rfl
        have hb₀' : η.app (op Z) (P.map g₁.op b₁) = T.map (f₁.op ≫ g₁.op) t := by
          rw [← hforgetP, NatTrans.naturality_apply, h₁t, CategoryTheory.Functor.map_comp]
          rfl
        have hb₂₀ : η.app (op Z) (P.map g₂.op b₂) = T.map (f₂.op ≫ g₂.op) t := by
          rw [← hforgetP, NatTrans.naturality_apply, h₂t, CategoryTheory.Functor.map_comp]
          rfl
        have hcompS : T.map (f₁.op ≫ g₁.op) s = T.map (f₂.op ≫ g₂.op) s := by
          rw [← op_comp, fac, op_comp]
        have hcompT : T.map (f₁.op ≫ g₁.op) t = T.map (f₂.op ≫ g₂.op) t := by
          rw [← op_comp, fac, op_comp]
        have e₁ : η.app (op Z) (P.map g₁.op a₁) = η.app (op Z) (P.map g₂.op a₂) :=
          ha₀.trans (hcompS.trans ha₂₀.symm)
        have e₂ : η.app (op Z) (P.map g₁.op b₁) = η.app (op Z) (P.map g₂.op b₂) :=
          hb₀'.trans (hcompT.trans hb₂₀.symm)
        show T.map g₁.op (η.app (op Y₁) (a₁ + b₁)) = T.map g₂.op (η.app (op Y₂) (a₂ + b₂))
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hforgetP, hforgetP]
        have hsum1 : P.map g₁.op (a₁ + b₁) = P.map g₁.op a₁ + P.map g₁.op b₁ :=
          AddMonoidHom.map_add (P.map g₁.op).hom' a₁ b₁
        have hsum2 : P.map g₂.op (a₂ + b₂) = P.map g₂.op a₂ + P.map g₂.op b₂ :=
          AddMonoidHom.map_add (P.map g₂.op).hom' a₂ b₂
        rw [hsum1, hsum2]
        exact app_eq_add e₁ e₂
      set glued := (((presheafToSheaf J (Type w)).obj (P ⋙ forget (AddCommGrpCat.{w}))).property.isSheafFor
        S hS).amalgamate (famPlus.map η) hCompat with hglueddef
      have hAmalg := (((presheafToSheaf J (Type w)).obj (P ⋙ forget (AddCommGrpCat.{w}))).property.isSheafFor
        S hS).isAmalgamation hCompat
      refine ⟨glued, ?_, ?_⟩
      · -- the candidate property: glued restricts to `η`-sums of preimages.
        intro Y f a ha b hb
        apply hTsep Y (S.pullback f) (J.pullback_stable f hS)
        intro Z g hg
        have hgf : S (g ≫ f) := hg
        have hpfunS := (hr₀sAm (g ≫ f) hgf).symm
        have hpfunT := (hr₀tAm (g ≫ f) hgf).symm
        have hpfun2a : η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op a) = T.map (g ≫ f).op s := by
          rw [NatTrans.naturality_apply, ha, op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have hpfun2b : η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op b) = T.map (g ≫ f).op t := by
          rw [NatTrans.naturality_apply, hb, op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have hsEq : η.app (op Z) (r₀s (g ≫ f) hgf)
            = η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op a) :=
          hpfunS.trans hpfun2a.symm
        have htEq : η.app (op Z) (r₀t (g ≫ f) hgf)
            = η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op b) :=
          hpfunT.trans hpfun2b.symm
        have hsum : η.app (op Z) (r₀s (g ≫ f) hgf + r₀t (g ≫ f) hgf)
            = η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op a
              + (P ⋙ forget (AddCommGrpCat.{w})).map g.op b) :=
          app_eq_add hsEq htEq
        have hma : ((P ⋙ forget (AddCommGrpCat.{w})).map g.op a)
            + ((P ⋙ forget (AddCommGrpCat.{w})).map g.op b)
            = ((P ⋙ forget (AddCommGrpCat.{w})).map g.op (a + b)) :=
          (AddMonoidHom.map_add (P.map g.op).hom' a b).symm
        have hnat : η.app (op Z) ((P ⋙ forget (AddCommGrpCat.{w})).map g.op (a + b))
            = T.map g.op (η.app (op Y) (a + b)) := by
          rw [NatTrans.naturality_apply]
        have hc : T.map (g ≫ f).op glued = T.map g.op (T.map f.op glued) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have hAm1 : T.map (g ≫ f).op glued
            = η.app (op Z) (r₀s (g ≫ f) hgf + r₀t (g ≫ f) hgf) :=
          hAmalg (g ≫ f) hgf
        rw [show T.map g.op (T.map f.op glued) = T.map (g ≫ f).op glued from hc.symm,
          hAm1, hsum, hma, hnat]
      · -- uniqueness: two candidates agree on the cover.
        intro y hy
        refine (hTsep X S hS glued y ?_).symm
        intro Z g hg
        have hg' := hg
        obtain ⟨⟨a₀, hS₀⟩, ⟨b₀, hT₀⟩⟩ := hg'
        show T.map g.op glued = T.map g.op y
        rw [hAmalg g hg, hy g a₀ hS₀ b₀ hT₀]
        exact app_eq_add ((hr₀sAm g hg).symm.trans hS₀.symm) ((hr₀tAm g hg).symm.trans hT₀.symm)
    -- choose the candidate values as functions
    choose negVal hnegS huniqueNeg using fun X s => hNeg X s
    choose addVal haddS huniqueAdd using fun X s t => hAdd X s t
    have negSpec : ∀ (X : C) (s : ToType (T.obj (op X))) ⦃Y : C⦄ (f : Y ⟶ X)
        (a : ToType (P.obj (op Y))) (ha : η.app (op Y) a = T.map f.op s),
        T.map f.op (negVal X s) = η.app (op Y) (-a) :=
      fun X s => (hnegS X s)
    have addSpec : ∀ (X : C) (s t : ToType (T.obj (op X))) ⦃Y : C⦄ (f : Y ⟶ X)
        (a : ToType (P.obj (op Y))) (ha : η.app (op Y) a = T.map f.op s)
        (b : ToType (P.obj (op Y))) (hb : η.app (op Y) b = T.map f.op t),
        T.map f.op (addVal X s t) = η.app (op Y) (a + b) :=
      fun X s t => (haddS X s t)
    -- `η` is a group homomorphism at each fiber.
    have ηadd : ∀ (X : C) (x y : ToType (P.obj (op X))),
        η.app (op X) (x + y) = addVal X (η.app (op X) x) (η.app (op X) y) := by
      intro X x y
      have h := addSpec X (η.app (op X) x) (η.app (op X) y) (f := 𝟙 X) x (by
        simp) y (by simp)
      simpa using h.symm
    have ηneg : ∀ (X : C) (x : ToType (P.obj (op X))),
        η.app (op X) (-x) = negVal X (η.app (op X) x) := by
      intro X x
      have h := negSpec X (η.app (op X) x) (f := 𝟙 X) x (by simp)
      simpa using h.symm
    -- the abelian group structure on the fibers of the set sheafification
    let : ∀ X : C, Zero (T.obj (op X)) := fun X => ⟨η.app (op X) 0⟩
    let : ∀ X : C, Add (T.obj (op X)) := fun X => ⟨addVal X⟩
    let : ∀ X : C, Neg (T.obj (op X)) := fun X => ⟨negVal X⟩
    let hInst : ∀ X : C, AddCommGroup (T.obj (op X)) := fun X => {
      add := addVal X,
      add_assoc := by
        intro a b c
        apply hTsep X (Presheaf.imageSieve η a ⊓ Presheaf.imageSieve η b ⊓ Presheaf.imageSieve η c)
        · exact J.intersection_covering (J.intersection_covering
            (Presheaf.imageSieve_mem J η a) (Presheaf.imageSieve_mem J η b))
            (Presheaf.imageSieve_mem J η c)
        · intro Y f hf
          obtain ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩, c₀, hc₀⟩ := hf
          have e1 : T.map f.op (addVal X a b) = η.app (op Y) (a₀ + b₀) :=
            addSpec X a b f a₀ ha₀ b₀ hb₀
          have e2 : T.map f.op (addVal X b c) = η.app (op Y) (b₀ + c₀) :=
            addSpec X b c f b₀ hb₀ c₀ hc₀
          have hT1 : η.app (op Y) ((a₀ + b₀) + c₀) = η.app (op Y) (a₀ + (b₀ + c₀)) := by
            rw [add_assoc]
          exact ((addSpec X (addVal X a b) c f (a₀ + b₀) e1.symm c₀ hc₀).trans
            (hT1.trans
              (addSpec X a (addVal X b c) f a₀ ha₀ (b₀ + c₀) e2.symm).symm))
      zero := η.app (op X) 0,
      zero_add := by
        intro b
        apply hTsep X (Presheaf.imageSieve η b)
        · exact Presheaf.imageSieve_mem J η b
        · intro Y f hf
          obtain ⟨b₀, hb₀⟩ := hf
          have ez : η.app (op Y) (0 : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op Y)))
              = T.map f.op (η.app (op X) 0) := by
            rw [← NatTrans.naturality_apply]
            rw [hforgetP]
            exact congrArg (fun x => η.app (op Y) x) ((AddMonoidHom.map_zero (P.map f.op).hom').symm)
          have hT2 : η.app (op Y) ((0 : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op Y))) + b₀)
              = η.app (op Y) b₀ := by
            rw [zero_add]
          have eZ : T.map f.op (addVal X (η.app (op X) 0) b)
              = η.app (op Y) (0 + b₀) :=
            addSpec X (η.app (op X) 0) b f 0 ez b₀ hb₀
          exact eZ.trans (hT2.trans hb₀)
      neg := negVal X,
      neg_add_cancel := by
        intro a
        apply hTsep X (Presheaf.imageSieve η a)
        · exact Presheaf.imageSieve_mem J η a
        · intro Y f hf
          obtain ⟨a₀, ha₀⟩ := hf
          have e1 : T.map f.op (negVal X a) = η.app (op Y) (-a₀) :=
            negSpec X a f a₀ ha₀
          have ez : η.app (op Y) (0 : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op Y)))
              = T.map f.op (η.app (op X) 0) := by
            rw [← NatTrans.naturality_apply]
            rw [hforgetP]
            exact congrArg (fun x => η.app (op Y) x) ((AddMonoidHom.map_zero (P.map f.op).hom').symm)
          have hT3 : η.app (op Y) ((-a₀) + a₀) = η.app (op Y) 0 := by
            rw [neg_add_cancel]
          have eN : T.map f.op (addVal X (negVal X a) a)
              = η.app (op Y) ((-a₀) + a₀) :=
            addSpec X (negVal X a) a f (-a₀) e1.symm a₀ ha₀
          exact eN.trans (hT3.trans ez)
      add_comm := by
        intro a b
        apply hTsep X (Presheaf.imageSieve η a ⊓ Presheaf.imageSieve η b)
        · exact J.intersection_covering (Presheaf.imageSieve_mem J η a)
            (Presheaf.imageSieve_mem J η b)
        · intro Y f hf
          obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hf
          have h1 := addSpec X a b f a₀ ha₀ b₀ hb₀
          have h2 := addSpec X b a f b₀ hb₀ a₀ ha₀
          have hT5 : η.app (op Y) (a₀ + b₀) = η.app (op Y) (b₀ + a₀) := by
            rw [add_comm]
          exact (h1.trans ((hT5).trans h2.symm))
      add_zero := by
        intro a
        apply hTsep X (Presheaf.imageSieve η a)
        · exact Presheaf.imageSieve_mem J η a
        · intro Y f hf
          obtain ⟨a₀, ha₀⟩ := hf
          have ez : η.app (op Y) (0 : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op Y)))
              = T.map f.op (η.app (op X) 0) := by
            rw [← NatTrans.naturality_apply]
            rw [hforgetP]
            exact congrArg (fun x => η.app (op Y) x) ((AddMonoidHom.map_zero (P.map f.op).hom').symm)
          have hT4 : η.app (op Y) (a₀ + 0) = η.app (op Y) a₀ := by
            rw [add_zero]
          have eZ : T.map f.op (addVal X a (η.app (op X) 0))
              = η.app (op Y) (a₀ + 0) :=
            addSpec X a (η.app (op X) 0) f a₀ ha₀ 0 ez
          exact eZ.trans (hT4.trans ha₀)
      nsmul := nsmulRec,
      nsmul_zero := fun _ => rfl,
      nsmul_succ := fun _ _ => rfl,
      zsmul := zsmulRec,
      zsmul_zero' := fun _ => rfl,
      zsmul_succ' := fun _ _ => rfl,
      zsmul_neg' := fun _ _ => rfl,
      sub := fun a b => a + (-b),
      sub_eq_add_neg := fun _ _ => rfl }
    -- structure maps of `T` are homomorphisms for the descended abelian structure.
    have mapAddT : ∀ {Y X : C} (f : Y ⟶ X) (a b : ToType (T.obj (op X))),
        T.map f.op (addVal X a b) = addVal Y (T.map f.op a) (T.map f.op b) := by
      intro Y X f a b
      apply hTsep Y (Presheaf.imageSieve η (T.map f.op a) ⊓ Presheaf.imageSieve η (T.map f.op b))
        (J.intersection_covering (Presheaf.imageSieve_mem J η (T.map f.op a))
          (Presheaf.imageSieve_mem J η (T.map f.op b)))
      intro Z g hg
      obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hg
      have ha₀e : η.app (op Z) a₀ = T.map (g ≫ f).op a := by
        rw [ha₀, op_comp, CategoryTheory.Functor.map_comp]
        rfl
      have hb₀e : η.app (op Z) b₀ = T.map (g ≫ f).op b := by
        rw [hb₀, op_comp, CategoryTheory.Functor.map_comp]
        rfl
      have hc : T.map (g ≫ f).op (addVal X a b)
          = T.map g.op (T.map f.op (addVal X a b)) := by
        rw [op_comp, CategoryTheory.Functor.map_comp]
        rfl
      exact hc.symm.trans ((addSpec X a b (g ≫ f) a₀ ha₀e b₀ hb₀e).trans
        (addSpec Y (T.map f.op a) (T.map f.op b) g a₀ ha₀ b₀ hb₀).symm)
    -- the abelian presheaf
    let : ∀ W : Cᵒᵖ, AddCommGroup (T.obj W) := fun W => hInst W.unop
    have hZeroMorph : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y),
        T.map g (η.app X 0) = η.app Y 0 := by
      intro X Y g
      have h1 : η.app Y ((P ⋙ forget (AddCommGrpCat.{w})).map g 0) = T.map g (η.app X 0) :=
        NatTrans.naturality_apply η g 0
      have h2 : ((P ⋙ forget (AddCommGrpCat.{w})).map g) 0
          = (0 : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj Y)) := by
        exact AddMonoidHom.map_zero (P.map g).hom'
      rw [← h1]
      rw [h2]
    let Sobj : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
      { obj := fun W => AddCommGrpCat.of (T.obj W)
        map := fun {X Y} g => CategoryTheory.ConcreteCategory.ofHom (C := AddCommGrpCat) ⟨⟨T.map g, hZeroMorph g⟩, mapAddT (f := g.unop)⟩
        map_id := fun X => by ext x; simp
        map_comp := fun {X Y Z} f g => by ext x; simp [CategoryTheory.Functor.map_comp] }
    let u : P ⟶ Sobj :=
      { app := fun X => CategoryTheory.ConcreteCategory.ofHom (C := AddCommGrpCat) ⟨⟨η.app X, rfl⟩, ηadd X.unop⟩
        naturality := fun {X Y} f => by
          ext x
          have hm : Sobj.map f = CategoryTheory.ConcreteCategory.ofHom (C := AddCommGrpCat) ⟨⟨T.map f, hZeroMorph f⟩, mapAddT (f := f.unop)⟩ := rfl
          rw [hm]
          exact NatTrans.naturality_apply η f x }
    refine ⟨⟨Sobj, ?_⟩, u, ?_,
      J.W_toSheafify (P ⋙ forget (AddCommGrpCat.{w}))⟩
    · -- Sobj is a sheaf, since its underlying type presheaf is
      apply Presheaf.isSheaf_of_isSheaf_comp J Sobj (forget (AddCommGrpCat.{w}))
      show Presheaf.IsSheaf J (Sobj ⋙ forget (AddCommGrpCat.{w}))
      have : (Sobj ⋙ forget (AddCommGrpCat.{w})) = T := rfl
      rw [this]
      exact ((presheafToSheaf J (Type w)).obj (P ⋙ forget (AddCommGrpCat.{w}))).property
    · -- universality
      intro Q g
      have hQsh : Presheaf.IsSheaf J (Q.obj ⋙ forget (AddCommGrpCat.{w})) :=
        Presheaf.isSheaf_comp_of_isSheaf J Q.obj (forget (AddCommGrpCat.{w})) Q.property
      have hQsep : Presheaf.IsSeparated J (Q.obj ⋙ forget (AddCommGrpCat.{w})) :=
        hQsh.isSeparated
      set ψ := CategoryTheory.sheafifyLift J (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))) hQsh with hψdef
      have hψsq : η ≫ ψ = CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w})) :=
        CategoryTheory.toSheafify_sheafifyLift J (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))) hQsh
      -- `ψ` is a group homomorphism at each fiber.
      have hψzero : ∀ (X : C), ψ.app (op X) (η.app (op X) 0) = 0 := by
        intro X
        have h2 : ψ.app (op X) (η.app (op X) 0)
            = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op X) 0 := by
          have hh := congrArg (fun ν => ν.app (op X) 0) hψsq
          rw [CategoryTheory.NatTrans.comp_app] at hh
          simpa only [CategoryTheory.comp_apply] using hh
        rw [h2]
        exact AddMonoidHom.map_zero (g.app (op X)).hom'
      have hψadd : ∀ (X : C) (x y : ToType (T.obj (op X))),
          ψ.app (op X) (x + y) = ψ.app (op X) x + ψ.app (op X) y := by
        intro X x y
        have hQsep : Presheaf.IsSeparated J (Q.obj ⋙ forget (AddCommGrpCat.{w})) :=
          hQsh.isSeparated
        apply hQsep X (Presheaf.imageSieve η x ⊓ Presheaf.imageSieve η y)
          (J.intersection_covering (Presheaf.imageSieve_mem J η x)
            (Presheaf.imageSieve_mem J η y))
        intro Y f hf
        obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hf
        have hxx : (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) (x + y))
            = ψ.app (op Y) (T.map f.op (x + y)) := by
          have h := congrArg (fun m => m (x + y)) (ψ.naturality f.op).symm
          simp only [CategoryTheory.comp_apply] at h
          exact h
        have hrest1 : T.map f.op (x + y) = η.app (op Y) (α + β) :=
          addSpec X x y f α hα β hβ
        have hrest2 : T.map f.op x = η.app (op Y) α := hα.symm
        have hrest3 : T.map f.op y = η.app (op Y) β := hβ.symm
        have hψapp : ∀ (z : ToType ((P ⋙ forget (AddCommGrpCat.{w})).obj (op Y))),
            ψ.app (op Y) (η.app (op Y) z) = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op Y) z := by
          intro z
          have h := congrArg (fun ν => ν.app (op Y) z) hψsq
          rw [NatTrans.comp_app] at h
          simpa only [CategoryTheory.comp_apply] using h
        show (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) (x + y))
          = (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) x + ψ.app (op X) y)
        calc (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) (x + y))
            = ψ.app (op Y) (T.map f.op (x + y)) := by
              have h := congrArg (fun m => m (x + y)) (ψ.naturality f.op).symm
              simp only [CategoryTheory.comp_apply] at h
              exact h
          _ = ψ.app (op Y) (η.app (op Y) (α + β)) := by rw [hrest1]
          _ = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op Y) (α + β) := hψapp (α + β)
          _ = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op Y) α
              + (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op Y) β :=
                AddMonoidHom.map_add (g.app (op Y)).hom' α β
          _ = ψ.app (op Y) (η.app (op Y) α) + ψ.app (op Y) (η.app (op Y) β) := by
                rw [hψapp α, hψapp β]
          _ = ψ.app (op Y) (T.map f.op x) + ψ.app (op Y) (T.map f.op y) := by
                rw [hrest2, hrest3]
          _ = (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) x)
              + (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) y) := by
                have hn1 := congrArg (fun m => m x) (ψ.naturality f.op)
                simp only [CategoryTheory.comp_apply] at hn1
                have hn2 := congrArg (fun m => m y) (ψ.naturality f.op)
                simp only [CategoryTheory.comp_apply] at hn2
                have hn1' : ψ.app (op Y) (T.map f.op x)
                    = (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) x) := hn1
                have hn2' : ψ.app (op Y) (T.map f.op y)
                    = (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) y) := hn2
                rw [hn1', hn2']
          _ = (Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op (ψ.app (op X) x + ψ.app (op X) y) :=
                (AddMonoidHom.map_add (Q.obj.map f.op).hom' (ψ.app (op X) x) (ψ.app (op X) y)).symm
      let constructed : Sobj ⟶ sheafToPresheaf J (AddCommGrpCat.{w}) |>.obj Q :=
        { app := fun X => CategoryTheory.ConcreteCategory.ofHom (C := AddCommGrpCat) ⟨⟨ψ.app X, hψzero X.unop⟩, hψadd X.unop⟩
          naturality := fun {X Y} f => by
            ext x
            have hm : Sobj.map f = CategoryTheory.ConcreteCategory.ofHom (C := AddCommGrpCat) ⟨⟨T.map f, hZeroMorph f⟩, mapAddT (f := f.unop)⟩ := rfl
            rw [hm]
            have h := congrArg (fun m => m x) (ψ.naturality f)
            simp only [CategoryTheory.comp_apply] at h
            exact h }
      refine ⟨ObjectProperty.homMk constructed, ?_, ?_⟩
      · -- the constructed map satisfies the universality equation
        apply CategoryTheory.NatTrans.ext
        funext W
        rw [CategoryTheory.NatTrans.comp_app]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        have hψapp : ψ.app (op W.unop) (η.app (op W.unop) x)
            = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op W.unop) x := by
          have hh := congrArg (fun ν => ν.app (op W.unop) x) hψsq
          rw [CategoryTheory.NatTrans.comp_app] at hh
          simpa only [CategoryTheory.comp_apply] using hh
        exact hψapp
      · -- uniqueness: agreements after `u` determine the map after `η`
        intro h' hh
        apply InducedCategory.hom_ext
        apply CategoryTheory.NatTrans.ext
        funext W
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        apply hQsep W.unop (Presheaf.imageSieve η x) (Presheaf.imageSieve_mem J η x)
        intro Y f hf
        obtain ⟨x₀, hx₀⟩ := hf
        have hnatH : ((Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op)
              ((h'.hom.app (op W.unop)).hom' x)
            = (h'.hom.app (op Y)).hom' ((Sobj ⋙ forget (AddCommGrpCat.{w})).map f.op x) := by
          have h := congrArg (fun m => m.hom' x) (h'.hom.naturality f.op).symm
          have hcomp : ∀ {A B E : AddCommGrpCat.{w}} (f : A ⟶ B) (g : B ⟶ E) (z),
              (f ≫ g).hom' z = g.hom' (f.hom' z) := fun f g z => rfl
          rw [hcomp, hcomp] at h
          exact h
        have heq : ((Sobj ⋙ forget (AddCommGrpCat.{w})).map f.op) x
            = T.map f.op x := rfl
        have he1 : (h'.hom.app (op Y)).hom' (η.app (op Y) x₀) = (g.app (op Y)).hom' x₀ := by
          have hhY := congrArg (fun ν => (ν.app (op Y)).hom' x₀) hh
          rw [CategoryTheory.NatTrans.comp_app] at hhY
          exact hhY
        have hψappY : ψ.app (op Y) (η.app (op Y) x₀)
            = (CategoryTheory.Functor.whiskerRight g (forget (AddCommGrpCat.{w}))).app (op Y) x₀ := by
          have hh2 := congrArg (fun ν => ν.app (op Y) x₀) hψsq
          rw [CategoryTheory.NatTrans.comp_app] at hh2
          exact hh2
        have hψnat : ((Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op) (ψ.app (op W.unop) x)
            = ψ.app (op Y) (T.map f.op x) := by
          have h := congrArg (fun m => m x) (ψ.naturality f.op).symm
          simp only [CategoryTheory.comp_apply] at h
          exact h
        have st1 : ((Q.obj ⋙ forget (AddCommGrpCat.{w})).map f.op) ((h'.hom.app (op W.unop)).hom' x)
            = (h'.hom.app (op Y)).hom' (T.map f.op x) :=
          hnatH.trans (congrArg (fun e => (h'.hom.app (op Y)).hom' e) heq)
        have st2 : (h'.hom.app (op Y)).hom' (T.map f.op x)
            = (h'.hom.app (op Y)).hom' (η.app (op Y) x₀) :=
          congrArg (fun e => (h'.hom.app (op Y)).hom' e) hx₀.symm
        have st3 : (g.app (op Y)).hom' x₀
            = ψ.app (op Y) (η.app (op Y) x₀) :=
          hψappY.symm
        have st4 : ψ.app (op Y) (η.app (op Y) x₀)
            = ψ.app (op Y) (T.map f.op x) :=
          congrArg (fun e => ψ.app (op Y) e) hx₀
        exact ((st1.trans st2).trans he1).trans (st3.trans (st4.trans hψnat.symm))
  choose S u hu hS using fun P => key P
  -- The chosen morphisms, their equations, and their uniqueness.
  let W : ∀ (P) (Q : Sheaf J AddCommGrpCat.{w}) (g : P ⟶ (sheafToPresheaf J AddCommGrpCat.{w}).obj Q),
      S P ⟶ Q := fun P Q g => Classical.choose (hu P Q g).exists
  have Wspec : ∀ (P) (Q) (g), u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map (W P Q g) = g :=
    fun P Q g => Classical.choose_spec (hu P Q g).exists
  have Wuniq : ∀ (P) (Q) (g) (y), u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map y = g → y = W P Q g :=
    fun P Q g y hy => ExistsUnique.unique (hu P Q g) hy
      (Classical.choose_spec (hu P Q g).exists)
  -- The universal maps give the functor and the adjunction.
  let FU : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ Sheaf J AddCommGrpCat.{w} :=
    { obj := fun P => S P
      map := fun {P Q} (g : P ⟶ Q) => W P (S Q) (g ≫ u Q)
      map_id := by
        intro P
        exact (Wuniq P (S P) ((𝟙 P) ≫ u P)
          (𝟙 (S P)) (by
          rw [Category.id_comp, CategoryTheory.Functor.map_id,
            Category.comp_id])).symm
      map_comp := by
        intro P Q R g₁ g₂
        exact (Wuniq P (S R) ((g₁ ≫ g₂) ≫ u R)
          (W P (S Q) (g₁ ≫ u Q) ≫ W Q (S R) (g₂ ≫ u R)) (by
          rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
            Wspec P (S Q) (g₁ ≫ u Q), Category.assoc,
            Wspec Q (S R) (g₂ ≫ u R), ← Category.assoc])).symm }
  have hmap : ∀ (P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (g : P ⟶ Q),
      u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map (FU.map g)
        = g ≫ u Q := fun P Q g => Wspec P (S Q) (g ≫ u Q)
  let adj : FU ⊣ sheafToPresheaf J AddCommGrpCat.{w} := Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q ↦
        { toFun := fun w => u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map w
          invFun := fun g => W P Q g
          left_inv := by
            intro w
            exact (Wuniq P Q (u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map w) w rfl).symm
          right_inv := by
            intro g
            exact Wspec P Q g }
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        exact (Wuniq X' Y (f ≫ g) (W X' (S X) (f ≫ u X) ≫ W X Y g) (by
          rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
            Wspec X' (S X) (f ≫ u X), Category.assoc,
            Wspec X Y g])).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        simp [Category.assoc] }
  have hadj (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : adj.unit.app P = u P := by
    simp only [adj, Adjunction.mkOfHomEquiv_unit_app]
    exact Category.comp_id (u P)
  have hweak : HasWeakSheafify J AddCommGrpCat.{w} := ⟨FU, ⟨adj⟩⟩
  -- the chosen sheafification map agrees with `u` up to an isomorphism of sheaves
  have hloc (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
      J.W (Functor.whiskerRight (toSheafify J P) (forget AddCommGrpCat.{w})) := by
    have e := Adjunction.unit_leftAdjointUniq_hom_app adj
      (sheafificationAdjunction J AddCommGrpCat.{w}) P
    have e' : u P ≫ (sheafToPresheaf J AddCommGrpCat.{w}).map ((Adjunction.leftAdjointUniq adj
        (sheafificationAdjunction J AddCommGrpCat.{w})).hom.app P) = toSheafify J P := by
      rw [← hadj]
      exact e
    rw [← e', Functor.whiskerRight_comp]
    refine J.W.comp_mem _ _ (hS P) (J.W.of_isIso _)
  have (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Presheaf.IsLocallyInjective J (toSheafify J P) :=
    (Presheaf.isLocallyInjective_forget_iff J _).1 (hloc P).isLocallyInjective
  have (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Presheaf.IsLocallySurjective J (toSheafify J P) :=
    (Presheaf.isLocallySurjective_iff_whisker_forget J _).2 (hloc P).isLocallySurjective
  exact ⟨hweak, GrothendieckTopology.WEqualsLocallyBijective.mk' J AddCommGrpCat.{w}⟩

end HodgeAtoms.Stack
