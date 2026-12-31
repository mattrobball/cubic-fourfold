module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_trans
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
public import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow
import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow_comp_labelled
import HodgeAtoms.Nodes.«def».stack_layer.marked_eval_arrow_comp_map
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

/-! # Cast-free cocone core witness for `markedQuotientTrans`

Constructs the cast-free cocone evaluation family `coconeChi` for `markedQuotientTrans` over a
variable stack `Z` equivalent over `Over S` to `TotalMaps F`, and verifies its base,
labelled-morphism, and total-morphism compatibilities. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option quotPrecheck false in
local notation "TotalMaps" F:max =>
  (Pseudofunctor.CoGrothendieck
    (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_comp_eqToHom_base_heq_core {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : P.Grothendieck} (f : a ⟶ b) (e : b = c) :
    HEq (f ≫ eqToHom e).base f.base := by
  subst e
  simp

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem eqToHom_comp_op_heq_core {C : Type*} [Category* C] {a b c : C}
    (e : a = b) (f : b ⟶ c) : HEq (eqToHom e ≫ f).op f.op := by
  subst e
  simp

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem delooped_eqToHom_fiber_core
    {b₁ b₂ : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (e : b₁ = b₂) :
    (show (yonedaGrp.obj G).obj b₂.base from (eqToHom e).fiber) = 1 := by
  subst e
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem coGrothReverse_conj_comp {C : Type*} [Category* C]
    {a b₁ b₂ c₁ c₂ : C} (e₁ : b₁ = c₁) (e₂ : b₂ = c₂)
    (u : a ⟶ c₁) (f : b₁ ⟶ b₂) (r : c₁ ⟶ c₂)
    (h : eqToHom e₁.symm ≫ f ≫ eqToHom e₂ = r) :
    (u ≫ eqToHom e₁.symm) ≫ f = (u ≫ r) ≫ eqToHom e₂.symm := by
  subst e₁ e₂ h
  simp

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem eqToHom_conj_of_trans_eq
    {D : Type*} [Category* D]
    {P Q : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    {q₁ q₂ : P ⟶ Q} (hq : q₁ = q₂)
    {C : Type*} [Category* C] (K : Q.Grothendieck ⥤ C)
    {w₁ w₂ : P.Grothendieck} (φ : w₁ ⟶ w₂) {c₁ c₂ : C}
    (e₁ : K.obj ((Pseudofunctor.Grothendieck.map q₁).obj w₁) = c₁)
    (e₂ : K.obj ((Pseudofunctor.Grothendieck.map q₁).obj w₂) = c₂)
    (e₁' : K.obj ((Pseudofunctor.Grothendieck.map q₂).obj w₁) = c₁)
    (e₂' : K.obj ((Pseudofunctor.Grothendieck.map q₂).obj w₂) = c₂)
    {r : c₁ ⟶ c₂}
    (h : eqToHom e₁'.symm ≫ K.map ((Pseudofunctor.Grothendieck.map q₂).map φ) ≫ eqToHom e₂' = r) :
    eqToHom e₁.symm ≫ K.map ((Pseudofunctor.Grothendieck.map q₁).map φ) ≫ eqToHom e₂ = r := by
  subst hq
  exact h

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem coGrothReverse_comp_eq_of_eq
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ U, IsGroupoid (Z.obj U)]
    {a b c : Z.CoGrothendieck} (t : a ⟶ a) (f : a ⟶ b) (p₁ : b ⟶ c) (p₂ : a ⟶ c)
    {w : Z.Grothendieck} (e : w = ⟨op a.base, a.fiber⟩)
    (h : t ≫ f ≫ p₁ = p₂) :
    (coGrothReverse Z p₁ ≫ coGrothReverse Z (t ≫ f)) ≫ eqToHom e.symm =
      coGrothReverse Z p₂ ≫ eqToHom e.symm := by
  rw [← coGrothReverse_comp, Category.assoc, h]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem coGrothReverse_map_eq_of_eq
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ U, IsGroupoid (Z.obj U)]
    {a b c d : Z.CoGrothendieck} (f : a ⟶ b) (p₁ : b ⟶ c) (m : c ⟶ d) (p₂ : a ⟶ d)
    {w : Z.Grothendieck} (e : w = ⟨op a.base, a.fiber⟩)
    (h : f ≫ p₁ ≫ m = p₂) :
    coGrothReverse Z m ≫ (coGrothReverse Z p₁ ≫ coGrothReverse Z f) ≫ eqToHom e.symm =
      coGrothReverse Z p₂ ≫ eqToHom e.symm := by
  rw [← Category.assoc, ← Category.assoc, ← coGrothReverse_comp, ← coGrothReverse_comp, h]

private theorem markedQuotientTrans_forget_obj
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (w : (trivialCoherentAction (yonedaGrp.obj G) F).action.Grothendieck) :
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    K.obj ((Pseudofunctor.Grothendieck.map
        (markedQuotientTrans G hF E j N θ hE hθ)).obj w) =
      (⟨op w.base.base.unop, (j.app ⟨op w.base.base.unop⟩).toFunctor.obj w.fiber⟩ :
        Z.Grothendieck) := by
  intro K
  rw [markedQuotientTrans_eq]
  exact twistedQuotientTrans_forget_obj (yonedaGrp.obj G) F Z j
    (markedTranslationOnZ G hF E j N θ)
    (markedTranslationOnZ_base G hF E j N θ hE hθ)
    (markedTranslationOnZ_one G hF E j N θ)
    (markedTranslationOnZ_mul G hF E j N θ)
    (fun f g' => markedTranslationOnZ_nat G hF E j N θ f g') w

set_option backward.isDefEq.respectTransparency false in
private theorem coGrothReverse_markedQuotientTrans
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    {w₁ w₂ : (trivialCoherentAction (yonedaGrp.obj G) F).action.Grothendieck}
    (φ : w₁ ⟶ w₂) :
    letI : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj ⟨w₂.base⟩) :=
      hF w₂.base.base
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    let k : (⟨w₂.base.base.unop, w₂.fiber⟩ : F.CoGrothendieck) ⟶
        ⟨w₁.base.base.unop, w₁.fiber⟩ :=
      ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
    eqToHom (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₁).symm ≫
      K.map ((Pseudofunctor.Grothendieck.map
        (markedQuotientTrans G hF E j N θ hE hθ)).map φ) ≫
      eqToHom (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂) =
      coGrothReverse Z
        (markedTranslationOnZ G hF E j N θ w₂.base.base.unop φ.base.fiber w₂.fiber ≫
          (Pseudofunctor.CoGrothendieck.map j).map k) := by
  have : ∀ U, IsGroupoid (F.obj U) := fun U => hF U.as
  intro K k
  exact eqToHom_conj_of_trans_eq (markedQuotientTrans_eq G hF E j N θ hE hθ) K φ
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₁)
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂)
    (twistedQuotientTrans_forget_obj (yonedaGrp.obj G) F Z j
      (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (fun f g' => markedTranslationOnZ_nat G hF E j N θ f g') w₁)
    (twistedQuotientTrans_forget_obj (yonedaGrp.obj G) F Z j
      (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (fun f g' => markedTranslationOnZ_nat G hF E j N θ f g') w₂)
    (coGrothReverse_twistedQuotientTrans (yonedaGrp.obj G) F Z j
      (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (fun f g' => markedTranslationOnZ_nat G hF E j N θ f g') φ)

private def coconeChi
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (t : Z.CoGrothendieck)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)) :
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    let q := markedQuotientTrans G hF E j N θ hE hθ
    (⟨op t.base, t.fiber⟩ : Z.Grothendieck) ⟶
      K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.functor.obj t).fiber.val.obj l)) :=
  coGrothReverse Z
      (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t) l)) ≫
    eqToHom (markedQuotientTrans_forget_obj G hF E j N θ hE hθ
      ((E.functor.obj t).fiber.val.obj l)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coconeChi_base
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (t : Z.CoGrothendieck)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)) :
    HEq (coconeChi G hF E j N mk hvert θ hE hθ t l).base
      (l.fiber.down.as ≫ (E.functor.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj hE t)).op := by
  unfold coconeChi
  let α := markedEvalArrow G hF N mk hvert (E.functor.obj t) l
  let p := markedPreimage G E j N θ α
  have h1 := groth_comp_eqToHom_base_heq_core (coGrothReverse Z p)
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ ((E.functor.obj t).fiber.val.obj l)).symm
  have h2 : (coGrothReverse Z p).base = p.base.op := by
    rw [coGrothReverse_eq]
  have hp_base : p.base =
      eqToHom (congrArg (fun b => b.base.unop)
        (Functor.congr_obj (E.functor.obj t).fiber.property l)) ≫
      l.fiber.down.as ≫ (E.functor.obj t).base.fiber.π ≫
      eqToHom (Functor.congr_obj hE t) := by
    have hpb := markedPreimage_base G E j N θ hE hθ α
    have hαb := markedEvalArrow_base G hF N mk hvert (E.functor.obj t) l
    dsimp only at hαb
    refine hpb.trans ?_
    dsimp only [α]
    rw [hαb]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have h3 : HEq p.base.op
      (l.fiber.down.as ≫ (E.functor.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj hE t)).op := by
    rw [hp_base]
    exact eqToHom_comp_op_heq_core _ _
  exact h1.trans ((heq_of_eq h2).trans h3)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem transportConj_twisted_comp_cs
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type (u + 1)} [cat : Category.{u + 1} T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    {V₁ V₂ : Over S} {x₁ : F.obj ⟨op V₁⟩} {x₂ : F.obj ⟨op V₂⟩} {d : Z.CoGrothendieck}
    {c₁ c₂ : T} (hc₁ : c V₁ x₁ = c₁) (hc₂ : c V₂ x₂ = c₂)
    (e₁ : M.obj ⟨V₁, x₁⟩ = c₁) (e₂ : M.obj ⟨V₂, x₂⟩ = c₂)
    (f : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩)
    (α_f : c₂ ⟶ c₁) (hf : HEq (M.map f) α_f)
    (g : (yonedaGrp.obj G).obj (op V₂))
    (t₂ : c₂ ⟶ c₂) (ht₂ : HEq (arr V₂ x₂ (eqToHom (hb V₂) ≫ g)) t₂)
    (α₁ : c₁ ⟶ E.functor.obj d) (α₂ : c₂ ⟶ E.functor.obj d)
    {m : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶
      ⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩}
    {p₁ : (⟨V₁, (j.app ⟨op V₁⟩).toFunctor.obj x₁⟩ : Z.CoGrothendieck) ⟶ d}
    {p₂ : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶ d}
    (hm : m = transportConj E j M θ B hb c e arr V₂ g x₂)
    (hp₁ : p₁ = preimageMark E j M θ e₁ α₁)
    (hp₂ : p₂ = preimageMark E j M θ e₂ α₂)
    (cs : CategoryStruct.{u + 1} T)
    {a b c₀ d₀ : T}
    {t₂' : @Quiver.Hom T cs.toQuiver a b}
    {α_f' : @Quiver.Hom T cs.toQuiver b c₀}
    {α₁' : @Quiver.Hom T cs.toQuiver c₀ d₀}
    {α₂' : @Quiver.Hom T cs.toQuiver a d₀}
    (hcomp_cs : @CategoryStruct.comp T cs a b d₀ t₂'
      (@CategoryStruct.comp T cs b c₀ d₀ α_f' α₁') = α₂')
    (hcs : cs = cat.toCategoryStruct)
    (ha : a = c₂) (hb₀ : b = c₂) (hc₀ : c₀ = c₁) (hd₀ : d₀ = E.functor.obj d)
    (ht₂' : HEq t₂' t₂) (hαf' : HEq α_f' α_f) (hα₁' : HEq α₁' α₁) (hα₂' : HEq α₂' α₂) :
    m ≫ (Pseudofunctor.CoGrothendieck.map j).map f ≫ p₁ = p₂ := by
  subst hcs ha hb₀ hc₀ hd₀
  have ht₂e : t₂' = t₂ := eq_of_heq ht₂'
  have hαfe : α_f' = α_f := eq_of_heq hαf'
  have hα₁e : α₁' = α₁ := eq_of_heq hα₁'
  have hα₂e : α₂' = α₂ := eq_of_heq hα₂'
  subst ht₂e hαfe hα₁e hα₂e
  exact transportConj_twisted_comp E j M θ B hb c e arr hc₁ hc₂ e₁ e₂ f α_f' hf g t₂' ht₂ α₁' α₂'
    hm hp₁ hp₂ hcomp_cs

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem preimageMark_map_comp_cs
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type (u + 1)} [cat : Category.{u + 1} T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    {V₁ V₂ : Over S} {x₁ : F.obj ⟨op V₁⟩} {x₂ : F.obj ⟨op V₂⟩} {d d' : Z.CoGrothendieck}
    {c₁ c₂ : T} (e₁ : M.obj ⟨V₁, x₁⟩ = c₁) (e₂ : M.obj ⟨V₂, x₂⟩ = c₂)
    (f : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩)
    (α_f : c₂ ⟶ c₁) (hf : HEq (M.map f) α_f)
    (u : d ⟶ d') (α₁ : c₁ ⟶ E.functor.obj d) (α₂ : c₂ ⟶ E.functor.obj d')
    {p₁ : (⟨V₁, (j.app ⟨op V₁⟩).toFunctor.obj x₁⟩ : Z.CoGrothendieck) ⟶ d}
    {p₂ : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶ d'}
    (hp₁ : p₁ = preimageMark E j M θ e₁ α₁)
    (hp₂ : p₂ = preimageMark E j M θ e₂ α₂)
    (cs : CategoryStruct.{u + 1} T)
    {a b c₀ d₀ : T}
    {α_f' : @Quiver.Hom T cs.toQuiver a b}
    {α₁' : @Quiver.Hom T cs.toQuiver b c₀}
    {Eu' : @Quiver.Hom T cs.toQuiver c₀ d₀}
    {α₂' : @Quiver.Hom T cs.toQuiver a d₀}
    (hcomp_cs : @CategoryStruct.comp T cs a b d₀ α_f'
      (@CategoryStruct.comp T cs b c₀ d₀ α₁' Eu') = α₂')
    (hcs : cs = cat.toCategoryStruct)
    (ha : a = c₂) (hb₀ : b = c₁) (hc₀ : c₀ = E.functor.obj d) (hd₀ : d₀ = E.functor.obj d')
    (hαf' : HEq α_f' α_f) (hα₁' : HEq α₁' α₁) (hEu' : HEq Eu' (E.functor.map u))
    (hα₂' : HEq α₂' α₂) :
    (Pseudofunctor.CoGrothendieck.map j).map f ≫ p₁ ≫ u = p₂ := by
  subst hcs ha hb₀ hc₀ hd₀
  have hαfe : α_f' = α_f := eq_of_heq hαf'
  have hα₁e : α₁' = α₁ := eq_of_heq hα₁'
  have hEue : Eu' = E.functor.map u := eq_of_heq hEu'
  have hα₂e : α₂' = α₂ := eq_of_heq hα₂'
  subst hαfe hα₁e hEue hα₂e
  exact preimageMark_map_comp_right E j M θ e₁ e₂ f α_f' hf u α₁' α₂' hp₁ hp₂ hcomp_cs

set_option backward.isDefEq.respectTransparency false in
private theorem coconeChi_labelled
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hrel : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z')
        (m : unit z'.base ⟶ imageLabel ((trivialTorsorFunctor G).map f.base) (unit z.base)),
      (mk z').hom ≫ (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).map f.op ≫
        (mk z).inv ≫ (Functor.Fiber.fiberInclusion.map (N.hom f)).app (unit z.base) =
        (Functor.Fiber.fiberInclusion.obj (markedPt G N z'.base z'.fiber)).map m)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (t : Z.CoGrothendieck)
    {l₁ l₂ : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)}
    (a : l₁ ⟶ l₂) :
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    let q := markedQuotientTrans G hF E j N θ hE hθ
    coconeChi G hF E j N mk hvert θ hE hθ t l₁ ≫
        K.map ((Pseudofunctor.Grothendieck.map q).map ((E.functor.obj t).fiber.val.map a)) =
      coconeChi G hF E j N mk hvert θ hE hθ t l₂ := by
  intro K q
  let y := E.functor.obj t
  let w₁ := y.fiber.val.obj l₁
  let w₂ := y.fiber.val.obj l₂
  let _ : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj ⟨w₂.base⟩) :=
    hF w₂.base.base
  let φ : w₁ ⟶ w₂ := y.fiber.val.map a
  let k : (⟨w₂.base.base.unop, w₂.fiber⟩ : F.CoGrothendieck) ⟶ ⟨w₁.base.base.unop, w₁.fiber⟩ :=
    ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
  have hcomp_Z :
      markedTranslationOnZ G hF E j N θ w₂.base.base.unop φ.base.fiber w₂.fiber ≫
        (Pseudofunctor.CoGrothendieck.map j).map k ≫
        markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert y l₁) =
      markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert y l₂) :=
    transportConj_twisted_comp_cs G E j N.functor θ
      (fun U => ((trivialTorsorFunctor G).obj U).base)
      (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
      (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps F))
      (markedObjEq G N)
      (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
      rfl rfl (markedObjEq G N w₁.base.base.unop w₁.fiber)
      (markedObjEq G N w₂.base.base.unop w₂.fiber) k
      ⟨(trivialTorsorFunctor G).map k.base, N.hom k⟩
      (markedFunctorMap_heq G N k) φ.base.fiber
      (translationArrow hF (markedPt G N w₂.base.base.unop w₂.fiber)
        (eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) w₂.base.base.unop) ≫
          φ.base.fiber))
      HEq.rfl
      (markedEvalArrow G hF N mk hvert y l₁)
      (markedEvalArrow G hF N mk hvert y l₂)
      (markedTranslationOnZ_eq G hF E j N θ w₂.base.base.unop φ.base.fiber w₂.fiber)
      (markedPreimage_eq G E j N θ (markedEvalArrow G hF N mk hvert y l₁))
      (markedPreimage_eq G E j N θ (markedEvalArrow G hF N mk hvert y l₂))
      _ (markedEvalArrow_comp_labelled G hF N mk hvert hrel y a)
      rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  unfold coconeChi
  exact (coGrothReverse_conj_comp
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₁)
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂)
    (coGrothReverse Z (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert y l₁)))
    (K.map ((Pseudofunctor.Grothendieck.map q).map φ))
    (coGrothReverse Z
      (markedTranslationOnZ G hF E j N θ w₂.base.base.unop φ.base.fiber w₂.fiber ≫
        (Pseudofunctor.CoGrothendieck.map j).map k))
    (coGrothReverse_markedQuotientTrans G hF E j N θ hE hθ φ)).trans
    (coGrothReverse_comp_eq_of_eq
      (markedTranslationOnZ G hF E j N θ w₂.base.base.unop φ.base.fiber w₂.fiber)
      ((Pseudofunctor.CoGrothendieck.map j).map k)
      (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert y l₁))
      (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert y l₂))
      (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂)
      hcomp_Z)

set_option backward.isDefEq.respectTransparency false in
private theorem coconeChi_map
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hrel : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z')
        (m : unit z'.base ⟶ imageLabel ((trivialTorsorFunctor G).map f.base) (unit z.base)),
      (mk z').hom ≫ (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).map f.op ≫
        (mk z).inv ≫ (Functor.Fiber.fiberInclusion.map (N.hom f)).app (unit z.base) =
        (Functor.Fiber.fiberInclusion.obj (markedPt G N z'.base z'.fiber)).map m)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    {t₁ t₂ : Z.CoGrothendieck} (m : t₁ ⟶ t₂)
    (l₁ : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t₁).base)) :
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    let q := markedQuotientTrans G hF E j N θ hE hθ
    coGrothReverse Z m ≫ coconeChi G hF E j N mk hvert θ hE hθ t₁ l₁ ≫
        K.map ((Pseudofunctor.Grothendieck.map q).map
          ((Functor.Fiber.fiberInclusion.map (E.functor.map m).fiber).app l₁)) =
      coconeChi G hF E j N mk hvert θ hE hθ t₂ (imageLabel (E.functor.map m).base l₁) := by
  intro K q
  let Em := E.functor.map m
  let l₂ := imageLabel Em.base l₁
  let w₁ := (E.functor.obj t₁).fiber.val.obj l₁
  let w₂ := (E.functor.obj t₂).fiber.val.obj l₂
  let _ : IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj ⟨w₂.base⟩) :=
    hF w₂.base.base
  let φ : w₁ ⟶ w₂ := (Functor.Fiber.fiberInclusion.map Em.fiber).app l₁
  let V₁ : Over S := w₁.base.base.unop
  let V₂ : Over S := w₂.base.base.unop
  let x₁ : F.obj ⟨op V₁⟩ := w₁.fiber
  let x₂ : F.obj ⟨op V₂⟩ := w₂.fiber
  let k : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩ :=
    ⟨φ.base.base.unop, CategoryTheory.inv φ.fiber⟩
  have hφ_base : φ.base =
      eqToHom ((Functor.congr_obj (E.functor.obj t₁).fiber.property l₁).trans
        (Functor.congr_obj (E.functor.obj t₂).fiber.property l₂).symm) :=
    PointedTorsorFamily.hom_app_base (trivialCoherentAction (yonedaGrp.obj G) F)
      (x := (E.functor.obj t₁).fiber)
      (y := (coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F)
        ((torsorTotalSpace G).map Em.base)).obj (E.functor.obj t₂).fiber)
      Em.fiber l₁
      ((Functor.congr_obj (E.functor.obj t₁).fiber.property l₁).trans
        (Functor.congr_obj (E.functor.obj t₂).fiber.property l₂).symm)
  have hφ_fib : (show (yonedaGrp.obj G).obj w₂.base.base from φ.base.fiber) = 1 := by
    have h := congrArg (fun u : w₁.base ⟶ w₂.base =>
      (show (yonedaGrp.obj G).obj w₂.base.base from u.fiber)) hφ_base
    exact h.trans (delooped_eqToHom_fiber_core G _)
  have hcomp_Z : (Pseudofunctor.CoGrothendieck.map j).map k ≫
      markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₁) l₁) ≫ m =
      markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₂) l₂) :=
    preimageMark_map_comp_cs E j N.functor θ
      (markedObjEq G N V₁ x₁) (markedObjEq G N V₂ x₂) k
      ⟨(trivialTorsorFunctor G).map k.base, N.hom k⟩
      (markedFunctorMap_heq G N k) m
      (markedEvalArrow G hF N mk hvert (E.functor.obj t₁) l₁)
      (markedEvalArrow G hF N mk hvert (E.functor.obj t₂) l₂)
      (markedPreimage_eq G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₁) l₁))
      (markedPreimage_eq G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₂) l₂))
      _ (markedEvalArrow_comp_map G hF N mk hvert hrel Em l₁)
      rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  have hrev_q :
      eqToHom (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₁).symm ≫
        K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
        eqToHom (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂) =
      coGrothReverse Z ((Pseudofunctor.CoGrothendieck.map j).map k) := by
    refine (coGrothReverse_markedQuotientTrans G hF E j N θ hE hθ φ).trans ?_
    have ht1 : markedTranslationOnZ G hF E j N θ V₂ φ.base.fiber x₂ = 𝟙 _ := by
      change markedTranslationOnZ G hF E j N θ V₂
        (show (yonedaGrp.obj G).obj w₂.base.base from φ.base.fiber) x₂ = 𝟙 _
      rw [hφ_fib]
      exact markedTranslationOnZ_one G hF E j N θ V₂ x₂
    rw [ht1, Category.id_comp]
  unfold coconeChi
  rw [coGrothReverse_conj_comp
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₁)
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂)
    (coGrothReverse Z (markedPreimage G E j N θ
      (markedEvalArrow G hF N mk hvert (E.functor.obj t₁) l₁)))
    (K.map ((Pseudofunctor.Grothendieck.map q).map φ))
    (coGrothReverse Z ((Pseudofunctor.CoGrothendieck.map j).map k))
    hrev_q]
  exact coGrothReverse_map_eq_of_eq
    ((Pseudofunctor.CoGrothendieck.map j).map k)
    (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₁) l₁))
    m
    (markedPreimage G E j N θ (markedEvalArrow G hF N mk hvert (E.functor.obj t₂) l₂))
    (markedQuotientTrans_forget_obj G hF E j N θ hE hθ w₂)
    hcomp_Z

/-- Cast-free cocone evaluation witness for `markedQuotientTrans`, proved over a variable stack
`Z` equivalent over `Over S` to `TotalMaps F`. -/
theorem markedQuotientTrans_cocone_core
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ≌ TotalMaps F)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hrel : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z')
        (m : unit z'.base ⟶ imageLabel ((trivialTorsorFunctor G).map f.base) (unit z.base)),
      (mk z').hom ≫ (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F) hF).map f.op ≫
        (mk z).inv ≫ (Functor.Fiber.fiberInclusion.map (N.hom f)).app (unit z.base) =
        (Functor.Fiber.fiberInclusion.obj (markedPt G N z'.base z'.fiber)).map m)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h) :
    let q := markedQuotientTrans G hF E j N θ hE hθ
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    ∃ χ : ∀ (t : Z.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Z.Grothendieck) ⟶
        K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.functor.obj t).fiber.val.obj l)),
      (∀ t l,
        HEq (χ t l).base
          (l.fiber.down.as ≫ (E.functor.obj t).base.fiber.π ≫
            eqToHom (Functor.congr_obj hE t)).op) ∧
      (∀ t {l l'} (a : l ⟶ l'),
        χ t l ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
          ((E.functor.obj t).fiber.val.map a)) = χ t l') ∧
      ∀ {t t'} (m : t ⟶ t')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
        coGrothReverse Z m ≫ χ t l ≫
          K.map ((Pseudofunctor.Grothendieck.map q).map
            ((Functor.Fiber.fiberInclusion.map (E.functor.map m).fiber).app l)) =
        χ t' (imageLabel (E.functor.map m).base l) :=
  ⟨coconeChi G hF E j N mk hvert θ hE hθ,
    coconeChi_base G hF E j N mk hvert θ hE hθ,
    fun t {_ _} a => coconeChi_labelled G hF E j N mk hvert hrel θ hE hθ t a,
    fun {_ _} m l => coconeChi_map G hF E j N mk hvert hrel θ hE hθ m l⟩

end HodgeAtoms.Stack
