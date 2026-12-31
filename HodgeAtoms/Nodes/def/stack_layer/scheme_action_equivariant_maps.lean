module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}}

/-- Universe-lifting functor from `Grothendieck (F ⋙ discreteCat.{u, u})` to
`((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck` for any presheaf `F`. -/
def grothendieckDiscreteToPseudofunctor {D : Type*} [Category D] (F : D ⥤ Type u) :
    Grothendieck (F ⋙ discreteCat.{u, u}) ⥤ ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck where
  obj x := ⟨x.base, ⟨⟨x.fiber.down.as⟩⟩⟩
  map u := ⟨u.base, ⟨Discrete.eq_of_hom u.fiber⟩⟩
  map_id _ := by
    fapply Pseudofunctor.Grothendieck.Hom.ext
    · rfl
    · have hSub : ∀ (b : D) (x y : ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨b⟩),
          Subsingleton (x ⟶ y) := fun _ _ _ => ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
      exact (hSub _ _ _).elim _ _
  map_comp _ _ := by
    fapply Pseudofunctor.Grothendieck.Hom.ext
    · rfl
    · have hSub : ∀ (b : D) (x y : ((F ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨b⟩),
          Subsingleton (x ⟶ y) := fun _ _ _ => ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
      exact (hSub _ _ _).elim _ _

/-- Let S be a scheme, G a group scheme over S, P an object of Over S with a G-action, Q a G-object in Over S, and a : Q ⟶ ⟨P⟩ a G-equivariant morphism, where ⟨P⟩ is P with its given G-action. Then schemeAction_liftFunctor G P a is the functor SchemeActionLabels G Q ⧤ ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck given by schemeActionLabelsMap G a followed by grothendieckDiscreteToPseudofunctor (schemeActionPoints G P), the comparison from Grothendieck (schemeActionPoints G P ⋙ discreteCat.{u, u}) to that pseudofunctor Grothendieck category. -/
def schemeAction_liftFunctor (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := P, mod := inferInstance } : Mod (Over S) G.X)) :
    SchemeActionLabels G Q ⥤
      ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck :=
  schemeActionLabelsMap G a ⋙ grothendieckDiscreteToPseudofunctor (schemeActionPoints G P)

/-- Let S be a scheme, G a group scheme over S, P an object of Over S with a G-action, and Q a G-object in Over S. Let f be a coherent equivariant map from Q into the scheme action of G on P: an object of the strict fibre over Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) of functors from SchemeActionLabels G Q to the Grothendieck category of the pseudofunctor (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'. For a label x of SchemeActionLabels G Q, schemeAction_ptOf G P f x is the morphism x.base.base.unop ⟶ P in Over S given by eqToHom (congrArg (fun b => b.base.unop) ((Functor.congr_obj f.property x).symm)) ≫ (f.val.obj x).fiber.down.as: the point carried by f at x, transported along the equality (f.val.obj x).base = x.base. -/
def schemeAction_ptOf (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    (x : SchemeActionLabels G Q) : x.base.base.unop ⟶ P :=
  let hx : (f.val.obj x).base = x.base := CategoryTheory.Functor.congr_obj f.property x
  eqToHom (congrArg (fun b : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) => b.base.unop) hx.symm) ≫
    (f.val.obj x).fiber.down.as

/-- Equivariance of `schemeAction_ptOf` along every morphism `u : x ⟶ y` in `SchemeActionLabels G Q`. -/
lemma schemeAction_ptOf_map (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    {x y : SchemeActionLabels G Q} (u : x ⟶ y) :
    (show y.base.base.unop ⟶ G.X from u.base.fiber) •
      (u.base.base.unop ≫ schemeAction_ptOf G P f x) = schemeAction_ptOf G P f y := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  have hx : (f.val.obj x).base = x.base := CategoryTheory.Functor.congr_obj f.property x
  have hy : (f.val.obj y).base = y.base := CategoryTheory.Functor.congr_obj f.property y
  have hm_base : (f.val.map u).base = eqToHom hx ≫ u.base ≫ eqToHom hy.symm :=
    CategoryTheory.Functor.congr_hom f.property u
  have hfib : (show (f.val.obj y).base.base.unop ⟶ G.X from (f.val.map u).base.fiber) •
      ((f.val.map u).base.base.unop ≫ (f.val.obj x).fiber.down.as) = (f.val.obj y).fiber.down.as :=
    Discrete.eq_of_hom (f.val.map u).fiber
  have hGen : ∀ {b₁ b₂ : D} (e₁ : b₁ = x.base) (e₂ : b₂ = y.base)
      (p₁ : b₁.base.unop ⟶ P) (p₂ : b₂.base.unop ⟶ P) (v : b₁ ⟶ b₂),
      v = eqToHom e₁ ≫ u.base ≫ eqToHom e₂.symm →
      (show b₂.base.unop ⟶ G.X from v.fiber) • (v.base.unop ≫ p₁) = p₂ →
      (show y.base.base.unop ⟶ G.X from u.base.fiber) •
        (u.base.base.unop ≫ eqToHom (congrArg (fun b : D => b.base.unop) e₁.symm) ≫ p₁) =
        eqToHom (congrArg (fun b : D => b.base.unop) e₂.symm) ≫ p₂ := by
    rintro _ _ rfl rfl p₁ p₂ _ rfl h
    have hv : (eqToHom rfl ≫ u.base ≫ eqToHom rfl : x.base ⟶ y.base) = u.base := by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [hv] at h
    simpa only [eqToHom_refl, Category.id_comp] using h
  exact hGen hx hy (f.val.obj x).fiber.down.as (f.val.obj y).fiber.down.as (f.val.map u).base
    hm_base hfib

/-- Every value of `schemeAction_ptOf G P f` is determined by its value at the tautological point `𝟙 Q.X`. -/
private lemma schemeAction_ptOf_eq (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
    (x : SchemeActionLabels G Q) :
    schemeAction_ptOf G P f x =
      x.fiber.down.as ≫ schemeAction_ptOf G P f
        ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩ := by
  let x₀ : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  let uBase : x₀.base ⟶ x.base := ⟨x.fiber.down.as.op, (1 : x.base.base.unop ⟶ G.X)⟩
  let u : x₀ ⟶ x := ⟨uBase, ⟨by
    change (1 : x.base.base.unop ⟶ G.X) • (x.fiber.down.as ≫ 𝟙 Q.X) = x.fiber.down.as
    exact (congrArg ((1 : x.base.base.unop ⟶ G.X) • ·) (Category.comp_id x.fiber.down.as)).trans
      (one_smul _ _)⟩⟩
  have h := schemeAction_ptOf_map G P f u
  change (1 : x.base.base.unop ⟶ G.X) • (x.fiber.down.as ≫ schemeAction_ptOf G P f x₀) =
    schemeAction_ptOf G P f x at h
  rw [one_smul] at h
  exact h.symm

/-- Let S be a scheme, G a group scheme over S, P an object of Over S with a G-action, Q a G-object in Over S, and f a coherent equivariant map from Q into the scheme action of G on P: an object of the strict fibre over Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) of functors from SchemeActionLabels G Q to the Grothendieck category of the pseudofunctor (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'. Then schemeAction_evalMap G P f is the G-equivariant morphism Q ⟶ ⟨P⟩ in Mod (Over S) G.X whose underlying morphism Q.X ⟶ P is schemeAction_ptOf G P f at the tautological label of Q (the label over op Q.X with fibre the identity of Q.X), equipped with the equivariance proved from schemeAction_ptOf along the action label. -/
def schemeAction_evalMap (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) :
    Q ⟶ ({ X := P, mod := inferInstance } : Mod (Over S) G.X) :=
  let x₀ : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  let eps : Q.X ⟶ P := schemeAction_ptOf G P f x₀
  { hom := eps
    isModHom := ⟨by
      let xAct : SchemeActionLabels G Q :=
        ⟨⟨op (MonoidalCategory.tensorObj G.X Q.X),
          SingleObj.star (((yonedaGrp.obj G).obj (op (MonoidalCategory.tensorObj G.X Q.X))) : Type u)⟩,
          ⟨⟨γ[G.X, Q.X]⟩⟩⟩
      let uActBase : x₀.base ⟶ xAct.base :=
        ⟨(CartesianMonoidalCategory.snd G.X Q.X).op, CartesianMonoidalCategory.fst G.X Q.X⟩
      have hActPt : (CartesianMonoidalCategory.fst G.X Q.X) •
          (CartesianMonoidalCategory.snd G.X Q.X ≫ 𝟙 Q.X) = γ[G.X, Q.X] := by
        rw [Category.comp_id]
        change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G.X Q.X)
          (CartesianMonoidalCategory.snd G.X Q.X) ≫ γ[G.X, Q.X] = γ[G.X, Q.X]
        rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
      let uAct : x₀ ⟶ xAct := ⟨uActBase, ⟨hActPt⟩⟩
      have h1 := schemeAction_ptOf_map G P f uAct
      have h2 := schemeAction_ptOf_eq G P f xAct
      change (CartesianMonoidalCategory.fst G.X Q.X) •
        (CartesianMonoidalCategory.snd G.X Q.X ≫ eps) = schemeAction_ptOf G P f xAct at h1
      change schemeAction_ptOf G P f xAct = γ[G.X, Q.X] ≫ eps at h2
      have h3 : (CartesianMonoidalCategory.fst G.X Q.X) •
          (CartesianMonoidalCategory.snd G.X Q.X ≫ eps) =
          MonoidalCategory.whiskerLeft G.X eps ≫ γ[G.X, P] := by
        change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G.X Q.X)
          (CartesianMonoidalCategory.snd G.X Q.X ≫ eps) ≫ γ[G.X, P] = _
        congr 1
      exact (h1.trans h2).symm.trans h3⟩ }

/-- Generic 4-step `eqToHom` cancellation in any category. -/
private lemma eqToHom_cancel_4 {C : Type*} [Category C] {X₀ X₁ X₂ : C}
    (e1 : X₀ = X₁) (e2 : X₁ = X₂) :
    eqToHom e1 ≫ eqToHom e2 ≫ eqToHom e2.symm ≫ eqToHom e1.symm = 𝟙 X₀ := by
  subst e1; subst e2
  simp only [eqToHom_refl, Category.id_comp]

/-- Generic 5-step `eqToHom` loop cancellation in any category. -/
private lemma eqToHom_cancel_5 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ : C}
    (e1 : X₀ = X₁) (e2 : X₁ = X₂) (e3 : X₂ = X₃) (e4 : X₃ = X₄) (e5 : X₄ = X₀) :
    𝟙 X₀ = eqToHom e1 ≫ (eqToHom e2 ≫ eqToHom e3 ≫ eqToHom e4) ≫ eqToHom e5 := by
  subst e1; subst e2; subst e3; subst e4
  simp only [eqToHom_refl, Category.id_comp]

/-- Generic 6-step `eqToHom` cancellation for parallel morphisms in any category. -/
lemma eqToHom_cancel_6 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ Y : C}
    (e1 : X₀ = X₁) (e2 : X₁ = X₂) (e3 : X₃ = X₂) (e4 : X₄ = X₃) (g₁ g₂ : X₂ ⟶ Y)
    (h : eqToHom e1 ≫ eqToHom e2 ≫ g₁ =
      (eqToHom e1 ≫ eqToHom e2 ≫ eqToHom e3.symm ≫ eqToHom e4.symm) ≫
        (eqToHom e4 ≫ eqToHom e3 ≫ g₂)) : g₁ = g₂ := by
  subst e1; subst e2; subst e3; subst e4
  simp only [eqToHom_refl, Category.id_comp] at h
  exact h

/-- Generic left `eqToHom` cancellation in any category. -/
private lemma eqToHom_cancel_L {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y : C}
    (e0 : X₀ = X₃) (e1 : X₀ = X₁) (e2 : X₁ = X₂) (e3 : X₃ = X₂) (g : X₃ ⟶ Y) :
    eqToHom e1 ≫ eqToHom e2 ≫ (eqToHom e3.symm ≫ g) = eqToHom e0 ≫ g := by
  subst e1; subst e2; subst e3
  simp only [eqToHom_refl, Category.id_comp]

/-- Generic two-sided `eqToHom` cancellation in any category. -/
private lemma eqToHom_cancel_ends {C : Type*} [Category C] {A₁ B₁ C₁ D₁ : C}
    (e1 : A₁ = B₁) (e2 : C₁ = D₁) (g : B₁ ⟶ D₁) :
    eqToHom e1.symm ≫ (eqToHom e1 ≫ g ≫ eqToHom e2.symm) ≫ eqToHom e2 = g := by
  subst e1; subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- In any category C, given objects a1 a2 b1 b2 c1 c2, equalities e1 : a1 = c1, e2 : a2 = c1, e3 : a1 = a2, e4 : b1 = c2, e5 : b2 = c2 and e6 : b1 = b2, and a morphism v : c1 ⟶ c2, one has eqToHom e1 ≫ v ≫ eqToHom e4.symm = eqToHom e3 ≫ (eqToHom e2 ≫ v ≫ eqToHom e5.symm) ≫ eqToHom e6.symm. -/
private lemma eqToHom_cancel_conj {C : Type*} [Category C] {a₁ a₂ b₁ b₂ c₁ c₂ : C}
    (e1 : a₁ = c₁) (e2 : a₂ = c₁) (e3 : a₁ = a₂)
    (e4 : b₁ = c₂) (e5 : b₂ = c₂) (e6 : b₁ = b₂) (v : c₁ ⟶ c₂) :
    eqToHom e1 ≫ v ≫ eqToHom e4.symm =
      eqToHom e3 ≫ (eqToHom e2 ≫ v ≫ eqToHom e5.symm) ≫ eqToHom e6.symm := by
  subst e1; subst e3; subst e4; subst e6
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Let D be a category with objects in universe u + 1 and morphisms in universe u, and K : LocallyDiscrete D ⧤ᵖ Cat.{u, u + 1} a category-valued pseudofunctor on D. Let a1 = a2 and b1 = b2 be objects of K.Grothendieck, given by equalities ha : a1 = a2 and hb : b1 = b2, and let m1 : a1 ⟶ b1 and m2 : a2 ⟶ b2 be morphisms in K.Grothendieck. If m1.base = eqToHom (congrArg Pseudofunctor.Grothendieck.base ha) ≫ m2.base ≫ eqToHom (congrArg Pseudofunctor.Grothendieck.base hb).symm, then m1.base = (eqToHom ha ≫ m2 ≫ eqToHom hb.symm).base. -/
private lemma grothendieck_base_eq_of_conj {D : Type (u + 1)} [Category.{u} D]
    (K : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    {a₁ a₂ b₁ b₂ : K.Grothendieck} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂)
    (h : m₁.base = eqToHom (congrArg Pseudofunctor.Grothendieck.base ha) ≫ m₂.base ≫
      eqToHom (congrArg Pseudofunctor.Grothendieck.base hb).symm) :
    m₁.base = (eqToHom ha ≫ m₂ ≫ eqToHom hb.symm).base := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h

/-- Two functors into `K.Grothendieck` over a common base functor `base : E ⥤ D` that agree on
objects are equal whenever every fibre category of `K` has subsingleton hom-sets. -/
lemma functor_eq_of_grothendieck_forget {E : Type (u + 1)} [Category.{u} E]
    {D : Type (u + 1)} [Category.{u} D]
    (K : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    (base : E ⥤ D)
    (hSub : ∀ (b : D) (a c : K.obj ⟨b⟩), Subsingleton (a ⟶ c))
    {F₁ F₂ : E ⥤ K.Grothendieck}
    (hF₁ : F₁ ⋙ Pseudofunctor.Grothendieck.forget K = base)
    (hF₂ : F₂ ⋙ Pseudofunctor.Grothendieck.forget K = base)
    (hObj : ∀ x : E, F₁.obj x = F₂.obj x) :
    F₁ = F₂ := by
  refine CategoryTheory.Functor.ext hObj fun x y u => ?_
  fapply Pseudofunctor.Grothendieck.Hom.ext
  · have hx₁ : (F₁.obj x).base = base.obj x := CategoryTheory.Functor.congr_obj hF₁ x
    have hy₁ : (F₁.obj y).base = base.obj y := CategoryTheory.Functor.congr_obj hF₁ y
    have hx₂ : (F₂.obj x).base = base.obj x := CategoryTheory.Functor.congr_obj hF₂ x
    have hy₂ : (F₂.obj y).base = base.obj y := CategoryTheory.Functor.congr_obj hF₂ y
    refine grothendieck_base_eq_of_conj K (hObj x) (hObj y) (F₁.map u) (F₂.map u) ?_
    have h1' : (F₁.map u).base = eqToHom hx₁ ≫ base.map u ≫ eqToHom hy₁.symm :=
      CategoryTheory.Functor.congr_hom hF₁ u
    have h2' : (F₂.map u).base = eqToHom hx₂ ≫ base.map u ≫ eqToHom hy₂.symm :=
      CategoryTheory.Functor.congr_hom hF₂ u
    rw [h1', h2']
    exact eqToHom_cancel_conj hx₁ hx₂ (congrArg _ (hObj x)) hy₁ hy₂ (congrArg _ (hObj y)) (base.map u)
  · exact (hSub _ _ _).elim _ _

/-- Underlying scheme map of `m = eqToHom e1 ≫ k` in `Over S` when `k.left = eqToHom e2 ≫ f`. -/
lemma over_comp_eqToHom_left {U₁ U₂ Bb : Over S} {V : Scheme.{u}}
    (e1 : U₁ = U₂) (e2 : U₂.left = V) {m : U₁ ⟶ Bb} {k : U₂ ⟶ Bb} {f : V ⟶ Bb.left}
    (hm : m = eqToHom e1 ≫ k) (hk : k.left = eqToHom e2 ≫ f) :
    m.left = eqToHom (congrArg Comma.left e1) ≫ eqToHom e2 ≫ f := by
  subst e1
  rw [eqToHom_refl, Category.id_comp] at hm
  rw [hm, hk, eqToHom_refl, Category.id_comp]

/-- An endomorphism in `Over S` whose underlying scheme map is a 4-step `eqToHom` cancellation is
the identity. -/
lemma over_endo_eq_id_of_left {U : Over S} {X₁ V : Scheme.{u}}
    (e1 : U.left = X₁) (e2 : X₁ = V) (u : U ⟶ U)
    (hu : u.left = eqToHom e1 ≫ eqToHom e2 ≫ eqToHom e2.symm ≫ eqToHom e1.symm) :
    u = 𝟙 U := by
  apply Over.OverMorphism.ext
  exact hu.trans ((eqToHom_cancel_4 e1 e2).trans (Over.id_left U).symm)

/-- Morphisms in `P.CoGrothendieck` with the same base morphism are equal when every fibre category
of `P` has subsingleton hom-sets. -/
lemma coGrothendieck_hom_eq_of_base_subsingleton {C : Type*} [Category C]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat)
    (hSub : ∀ (c : C) (a b : P.obj ⟨op c⟩), Subsingleton (a ⟶ b))
    {x y : P.CoGrothendieck} {u v : x ⟶ y} (hb : u.base = v.base) : u = v :=
  Pseudofunctor.CoGrothendieck.Hom.ext u v hb ((hSub _ _ _).elim _ _)

/-- Equality in `Over S` from underlying scheme factorization through `eqToHom`. -/
lemma over_hom_eq_eqToHom_comp {U₁ U₂ Bb : Over S} {X₁ V : Scheme.{u}}
    (hBaseEq : U₁ = U₂) (e1 : U₁.left = X₁) (e2 : X₁ = V) (e3 : U₂.left = V)
    {m : U₁ ⟶ Bb} {fOver : U₂ ⟶ Bb} {f : V ⟶ Bb.left}
    (hf_eq : f = eqToHom e3.symm ≫ fOver.left)
    (hm_left : m.left = eqToHom e1 ≫ eqToHom e2 ≫ f) :
    m = eqToHom hBaseEq ≫ fOver := by
  subst hBaseEq
  rw [eqToHom_refl, Category.id_comp]
  apply Over.OverMorphism.ext
  rw [hm_left, hf_eq]
  have h := eqToHom_cancel_L (rfl : U₁.left = U₁.left) e1 e2 e3 fOver.left
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

/-- Scheme-level lift factorization `𝟙 V = eqToHom s1.symm ≫ jZ_base.left ≫ eqToHom s2` from an
`Over S` conjugation by `eqToHom`. -/
lemma over_lift_fac_of_eqToHom {U₁ U₂ Z₁ Z₂ : Over S} {V : Scheme.{u}}
    (eU : U₁ = U₂) (e1 : U₁ = Z₁) (e2 : U₂ = Z₂) (s1 : Z₁.left = V) (s2 : Z₂.left = V)
    {jZ_base : Z₁ ⟶ Z₂} {jBase_b : U₁ ⟶ U₂}
    (hjZ : jZ_base = eqToHom e1.symm ≫ jBase_b ≫ eqToHom e2)
    (hjB : jBase_b = eqToHom eU) :
    𝟙 V = eqToHom s1.symm ≫ jZ_base.left ≫ eqToHom s2 := by
  subst eU; subst e1; subst e2
  rw [hjB, eqToHom_refl, Category.id_comp, Category.comp_id] at hjZ
  rw [hjZ, Over.id_left, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- Evaluating the lifted equivariant map of `a : Q ⟶ P` recovers `a`. -/
lemma schemeAction_eval_mk (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := P, mod := inferInstance } : Mod (Over S) G.X)) :
    schemeAction_evalMap G P
      (⟨schemeAction_liftFunctor G P a, by rfl⟩ :
        ((Functor.whiskeringRight (SchemeActionLabels G Q)
            (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
            (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
          (Pseudofunctor.Grothendieck.forget
            (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
        (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) = a := by
  apply Mod.Hom.ext
  change eqToHom (rfl : Q.X = Q.X) ≫ (𝟙 Q.X ≫ a.hom) = a.hom
  rw [eqToHom_refl, Category.id_comp, Category.id_comp]

/-- Any morphism between two coherent equivariant maps into a scheme action induces equality of
their evaluated `G`-equivariant morphisms. -/
private lemma schemeAction_eval_eq_of_hom (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    {f₁ f₂ : ((Functor.whiskeringRight (SchemeActionLabels G Q)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))}
    (α : f₁ ⟶ f₂) :
    schemeAction_evalMap G P f₁ = schemeAction_evalMap G P f₂ := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  apply Mod.Hom.ext
  let x₀ : SchemeActionLabels G Q :=
    ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
  have hx₁ : (f₁.val.obj x₀).base = x₀.base := CategoryTheory.Functor.congr_obj f₁.property x₀
  have hx₂ : (f₂.val.obj x₀).base = x₀.base := CategoryTheory.Functor.congr_obj f₂.property x₀
  have hα_base : (α.1.app x₀).base = eqToHom hx₁ ≫ eqToHom hx₂.symm := by
    have hfac := @IsHomLift.fac' _ _ _ _
      ((Functor.whiskeringRight (SchemeActionLabels G Q) K₀.Grothendieck D).obj
        (Pseudofunctor.Grothendieck.forget K₀)) _ _ _ _ (𝟙 _) α.1 α.2
    have h1 := congrArg (fun t => t.app x₀) hfac
    change (α.1.app x₀).base = (eqToHom f₁.2).app x₀ ≫ 𝟙 x₀.base ≫ (eqToHom f₂.2.symm).app x₀ at h1
    rw [eqToHom_app, eqToHom_app] at h1
    exact h1.trans (congrArg (eqToHom hx₁ ≫ ·) (Category.id_comp _))
  have hfib : (show (f₂.val.obj x₀).base.base.unop ⟶ G.X from (α.1.app x₀).base.fiber) •
      ((α.1.app x₀).base.base.unop ≫ (f₁.val.obj x₀).fiber.down.as) = (f₂.val.obj x₀).fiber.down.as :=
    Discrete.eq_of_hom (α.1.app x₀).fiber
  have hGen : ∀ {b₁ b₂ : D} (e₁ : b₁ = x₀.base) (e₂ : b₂ = x₀.base)
      (p₁ : b₁.base.unop ⟶ P) (p₂ : b₂.base.unop ⟶ P) (v : b₁ ⟶ b₂),
      v = eqToHom e₁ ≫ eqToHom e₂.symm →
      (show b₂.base.unop ⟶ G.X from v.fiber) • (v.base.unop ≫ p₁) = p₂ →
      eqToHom (congrArg (fun b : D => b.base.unop) e₁.symm) ≫ p₁ =
        eqToHom (congrArg (fun b : D => b.base.unop) e₂.symm) ≫ p₂ := by
    rintro _ _ rfl rfl p₁ p₂ _ rfl h
    have hv : (show x₀.base.base.unop ⟶ G.X from (𝟙 x₀.base : x₀.base ⟶ x₀.base).fiber) =
        (1 : x₀.base.base.unop ⟶ G.X) := by
      erw [Grothendieck.id_fiber]
      rfl
    rw [eqToHom_refl, Category.comp_id] at h
    change (show x₀.base.base.unop ⟶ G.X from (𝟙 x₀.base : x₀.base ⟶ x₀.base).fiber) •
      (𝟙 x₀.base.base.unop ≫ p₁) = p₂ at h
    rw [hv, Category.id_comp, one_smul] at h
    simpa only [eqToHom_refl, Category.id_comp] using h
  exact hGen hx₁ hx₂ (f₁.val.obj x₀).fiber.down.as (f₂.val.obj x₀).fiber.down.as
    (α.1.app x₀).base hα_base hfib

/-- Two coherent equivariant maps into a scheme action with the same evaluated morphism agree on
every object of `SchemeActionLabels G Q`. -/
private lemma schemeAction_obj_eq_of_eval_eq (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    {f₁ f₂ : ((Functor.whiskeringRight (SchemeActionLabels G Q)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))}
    (hev : schemeAction_evalMap G P f₁ = schemeAction_evalMap G P f₂)
    (x : SchemeActionLabels G Q) :
    f₁.val.obj x = f₂.val.obj x := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  have hx₁ : (f₁.val.obj x).base = x.base := CategoryTheory.Functor.congr_obj f₁.property x
  have hx₂ : (f₂.val.obj x).base = x.base := CategoryTheory.Functor.congr_obj f₂.property x
  have hpt : schemeAction_ptOf G P f₁ x = schemeAction_ptOf G P f₂ x := by
    rw [schemeAction_ptOf_eq G P f₁ x, schemeAction_ptOf_eq G P f₂ x]
    exact congrArg (x.fiber.down.as ≫ ·) (congrArg Mod.Hom.hom hev)
  have hGen : ∀ (a b : K₀.Grothendieck) (ea : a.base = x.base) (eb : b.base = x.base),
      eqToHom (congrArg (fun c : D => c.base.unop) ea.symm) ≫ a.fiber.down.as =
        eqToHom (congrArg (fun c : D => c.base.unop) eb.symm) ≫ b.fiber.down.as →
      a = b := by
    rintro ⟨ba, fa⟩ ⟨bb, fb⟩ ea eb h
    dsimp only at ea eb h
    subst ea; subst eb
    rcases fa with ⟨⟨pa⟩⟩; rcases fb with ⟨⟨pb⟩⟩
    let pa' : x.base.base.unop ⟶ P := pa
    let pb' : x.base.base.unop ⟶ P := pb
    have h1 : 𝟙 x.base.base.unop ≫ pa' = 𝟙 x.base.base.unop ≫ pb' := by
      rw [eqToHom_refl] at h
      exact h
    have h' : pa' = pb' :=
      (Category.id_comp pa').symm.trans (h1.trans (Category.id_comp pb'))
    exact congrArg (fun q : x.base.base.unop ⟶ P => (⟨x.base, ⟨⟨q⟩⟩⟩ : K₀.Grothendieck)) h'
  exact hGen (f₁.val.obj x) (f₂.val.obj x) hx₁ hx₂ hpt

/-- Two coherent equivariant maps into a scheme action with the same evaluated morphism are equal. -/
lemma schemeAction_eq_of_eval_eq (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    {f₁ f₂ : ((Functor.whiskeringRight (SchemeActionLabels G Q)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))}
    (hev : schemeAction_evalMap G P f₁ = schemeAction_evalMap G P f₂) :
    f₁ = f₂ := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  have hSubK₀ : ∀ (b : D) (a c : K₀.obj ⟨b⟩), Subsingleton (a ⟶ c) := fun _ _ _ =>
    ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
  exact Subtype.ext (functor_eq_of_grothendieck_forget K₀
    (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})) hSubK₀
    f₁.property f₂.property (schemeAction_obj_eq_of_eval_eq G P hev))

/-- The hom-set between any two coherent equivariant maps into a scheme action is a subsingleton. -/
lemma schemeAction_hom_subsingleton (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q : Mod (Over S) G.X}
    (f₁ f₂ : ((Functor.whiskeringRight (SchemeActionLabels G Q)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) :
    Subsingleton (f₁ ⟶ f₂) := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  have hSubK₀ : ∀ (b : D) (a c : K₀.obj ⟨b⟩), Subsingleton (a ⟶ c) := fun _ _ _ =>
    ⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩
  refine ⟨fun α β => Subtype.ext ?_⟩
  apply NatTrans.ext
  funext x
  fapply Pseudofunctor.Grothendieck.Hom.ext
  · have h1 := congrArg (fun t => t.app x)
      (@IsHomLift.fac' _ _ _ _
        ((Functor.whiskeringRight (SchemeActionLabels G Q) K₀.Grothendieck D).obj
          (Pseudofunctor.Grothendieck.forget K₀)) _ _ _ _ (𝟙 _) α.1 α.2)
    have h2 := congrArg (fun t => t.app x)
      (@IsHomLift.fac' _ _ _ _
        ((Functor.whiskeringRight (SchemeActionLabels G Q) K₀.Grothendieck D).obj
          (Pseudofunctor.Grothendieck.forget K₀)) _ _ _ _ (𝟙 _) β.1 β.2)
    exact h1.trans h2.symm
  · exact (hSubK₀ _ _ _).elim _ _

/-- Evaluation of coherent equivariant maps into a scheme action respects precomposition. -/
lemma schemeAction_eval_precomp (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂)
    (f : ((Functor.whiskeringRight (SchemeActionLabels G Q₂)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q₂.X ⋙ discreteCat.{u, u})))
    (hf : ((Functor.whiskeringRight (SchemeActionLabels G Q₁)
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.Grothendieck
        (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj
      (Pseudofunctor.Grothendieck.forget
        (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')).Fiber
      (Grothendieck.forget (schemeActionPoints G Q₁.X ⋙ discreteCat.{u, u})))
    (hhf : hf.val = schemeActionLabelsMap G m ⋙ f.val) :
    schemeAction_evalMap G P hf = m ≫ schemeAction_evalMap G P f := by
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  apply Mod.Hom.ext
  let x₀ : SchemeActionLabels G Q₁ :=
    ⟨⟨op Q₁.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q₁.X)) : Type u)⟩, ⟨⟨𝟙 Q₁.X⟩⟩⟩
  let xm : SchemeActionLabels G Q₂ := (schemeActionLabelsMap G m).obj x₀
  have h1 : schemeAction_ptOf G P hf x₀ = schemeAction_ptOf G P f xm := by
    have hObj : hf.val.obj x₀ = f.val.obj xm := by rw [hhf]; rfl
    have hGen : ∀ (a b : K₀.Grothendieck) (h : a = b) (ea : a.base = x₀.base) (eb : b.base = xm.base),
        eqToHom (congrArg (fun c : D => c.base.unop) ea.symm) ≫ a.fiber.down.as =
          eqToHom (congrArg (fun c : D => c.base.unop) eb.symm) ≫ b.fiber.down.as := by
      rintro a _ rfl ea eb; rfl
    exact hGen (hf.val.obj x₀) (f.val.obj xm) hObj
      (CategoryTheory.Functor.congr_obj hf.property x₀)
      (CategoryTheory.Functor.congr_obj f.property xm)
  have h2 := schemeAction_ptOf_eq G P f xm
  change schemeAction_ptOf G P hf x₀ = m.hom ≫ (schemeAction_evalMap G P f).hom
  rw [h1, h2]
  change (𝟙 Q₁.X ≫ m.hom) ≫ (schemeAction_evalMap G P f).hom = m.hom ≫ (schemeAction_evalMap G P f).hom
  rw [Category.id_comp]

/-- When a coherent action `A` comes from a `G`-scheme `P`, equivariant maps from any `G`-scheme
`Q` to `A` correspond bijectively (and discreetly) to `G`-equivariant morphisms `Q ⟶ ⟨P⟩`,
compatibly with precomposition. -/
theorem schemeAction_equivariantMaps_spec (G : Grp (Over S))
    (P : Over S) [ModObj G.X P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    let Pmod : Mod (Over S) G.X := { X := P, mod := inferInstance }
    ∃ (mkEq : ∀ {Q : Mod (Over S) G.X}, (Q ⟶ Pmod) → CoherentEquivariantMaps G A Q)
      (ev : ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G A Q → (Q ⟶ Pmod)),
      (∀ {Q : Mod (Over S) G.X} (a : Q ⟶ Pmod), ev (mkEq a) = a) ∧
      (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂) ∧
      (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, ev f₁ = ev f₂ → f₁ = f₂) ∧
      (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, Subsingleton (f₁ ⟶ f₂)) ∧
      (∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
        ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f) := by
  intro Pmod
  let D := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let K₀ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let Fib (K : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}) (Q : Mod (Over S) G.X) :=
    ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget K)).Fiber
      (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))
  suffices hGen : ∀ (K : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}) (hK : K = K₀),
      ∃ (mkEq : ∀ {Q : Mod (Over S) G.X}, (Q ⟶ Pmod) → Fib K Q)
        (ev : ∀ {Q : Mod (Over S) G.X}, Fib K Q → (Q ⟶ Pmod)),
        (∀ {Q : Mod (Over S) G.X} (a : Q ⟶ Pmod), ev (mkEq a) = a) ∧
        (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : Fib K Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂) ∧
        (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : Fib K Q}, ev f₁ = ev f₂ → f₁ = f₂) ∧
        (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : Fib K Q}, Subsingleton (f₁ ⟶ f₂)) ∧
        (∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : Fib K Q₂) (hf : Fib K Q₁),
          hf.val = schemeActionLabelsMap G m ⋙ f.val → ev hf = m ≫ ev f) by
    obtain ⟨mkEq, ev, h1, h2, h3, h4, h5⟩ := hGen A.action hA
    exact ⟨mkEq, ev, h1, h2, h3, @h4, fun m f => h5 m f _ rfl⟩
  intro K hK
  subst hK
  exact ⟨fun a => ⟨schemeAction_liftFunctor G P a, by rfl⟩, fun f => schemeAction_evalMap G P f,
    fun a => schemeAction_eval_mk G P a,
    fun α => schemeAction_eval_eq_of_hom G P α,
    fun hev => schemeAction_eq_of_eval_eq G P hev,
    fun {Q} {f₁ f₂} => schemeAction_hom_subsingleton G P f₁ f₂,
    fun m f hf hhf => schemeAction_eval_precomp G P m f hf hhf⟩

end HodgeAtoms.Stack
