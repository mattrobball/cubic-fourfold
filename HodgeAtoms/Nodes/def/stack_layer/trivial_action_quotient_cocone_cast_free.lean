module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.base

/-! # Cast-free reduction of `IsTorsorQuotientCoconeEvaluation` at `𝟙 G`

Eliminates the `trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G))` transports and the
`coconePost` / `coconeForgetLabels` / `stackActionQuotientTotalMap` wrappers from
`IsTorsorQuotientCoconeEvaluation (𝟙 G) F Zs A q (hA.symm ▸ 𝟙 P.1)`. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))

private def CoconeEvalAt
    {D Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ U, IsGroupoid (Z.obj U)]
    (d : D ⟶ Z)
    {B' : CoherentGroupPresheafAction (yonedaGrp.obj G) Z}
    (post : D.CoGrothendieck ⥤ StackActionQuotientTotal G B')
    (hpost_base : ∀ t, (post.obj t).base.base = t.base)
    (K' : B'.action.Grothendieck ⥤ Z.Grothendieck) : Prop :=
  ∃ χ : ∀ (t : D.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
    (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
      ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : Z.Grothendieck) ⟶
      K'.obj ((post.obj t).fiber.val.obj l),
    (∀ t l,
      HEq (χ t l).base
        (l.fiber.down.as ≫ (post.obj t).base.fiber.π ≫ eqToHom (hpost_base t)).op) ∧
    (∀ t {l l'} (a : l ⟶ l'),
      χ t l ≫ K'.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t'} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
        inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : Z.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫
        χ t l ≫ K'.map ((Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
      χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (post.map m).base)).obj l)

private theorem coconeEvalAt_transport
    {D₁ D₂ Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ U, IsGroupoid (Z.obj U)]
    (hD : D₁ = D₂)
    {B₁ B₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) Z} (hB : B₁ = B₂)
    {d₁ : D₁ ⟶ Z} {d₂ : D₂ ⟶ Z} (hd : HEq d₁ d₂)
    {post₁ : D₁.CoGrothendieck ⥤ StackActionQuotientTotal G B₁}
    {post₂ : D₂.CoGrothendieck ⥤ StackActionQuotientTotal G B₂} (hpost : HEq post₁ post₂)
    {hb₁ : ∀ t, (post₁.obj t).base.base = t.base}
    {hb₂ : ∀ t, (post₂.obj t).base.base = t.base}
    {K₁ : B₁.action.Grothendieck ⥤ Z.Grothendieck}
    {K₂ : B₂.action.Grothendieck ⥤ Z.Grothendieck} (hK : HEq K₁ K₂) :
    CoconeEvalAt G d₂ post₂ hb₂ K₂ → CoconeEvalAt G d₁ post₁ hb₁ K₁ := by
  subst hD hB
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hpost
  obtain rfl := eq_of_heq hK
  exact id

private theorem eqRec_heq_id {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h
  exact HEq.rfl

private theorem comp_totalMap_heq (F : FppfSliceStack S)
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {A₁ A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val} (hA : A₁ = A₂)
    {B₁ B₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) Z} (hB : B₁ = B₂)
    (q₁ : A₁.action ⟶ B₁.action) (q₂ : A₂.action ⟶ B₂.action) (hq : HEq q₁ q₂) :
    HEq ((stackActionQuotientSlicePresentation G F A₁).2.val.functor ⋙
        stackActionQuotientTotalMap G q₁)
      ((stackActionQuotientSlicePresentation G F A₂).2.val.functor ⋙
        stackActionQuotientTotalMap G q₂) := by
  subst hA hB
  obtain rfl := eq_of_heq hq
  exact HEq.rfl

private theorem groth_comp_eqToHom_base_heq {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : P.Grothendieck} (f : a ⟶ b) (e : b = c) :
    HEq (f ≫ eqToHom e).base f.base := by
  subst e
  simp

private theorem comp_eqToHom_of_heq_left {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) {X : D} {a b a' b' : C} (ha : a = a') (hb : b = b')
    (χ₁ : X ⟶ K.obj a') (χ₂ : X ⟶ K.obj b')
    (f : a ⟶ b) (g : a' ⟶ b') (h : HEq f g) (hχ : χ₁ ≫ K.map g = χ₂) :
    (χ₁ ≫ eqToHom (congrArg K.obj ha.symm)) ≫ K.map f =
      χ₂ ≫ eqToHom (congrArg K.obj hb.symm) := by
  subst ha hb
  obtain rfl := eq_of_heq h
  simpa using hχ

private theorem comp_eqToHom_of_heq_mid {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) {X Y : D} {a b a' b' : C} (ha : a = a') (hb : b = b')
    (r₁ r₂ : Y ⟶ X) (hr : r₁ = r₂) (χ₁ : X ⟶ K.obj a') (χ₂ : Y ⟶ K.obj b')
    (f : a ⟶ b) (g : a' ⟶ b') (h : HEq f g) (hχ : r₂ ≫ χ₁ ≫ K.map g = χ₂) :
    r₁ ≫ (χ₁ ≫ eqToHom (congrArg K.obj ha.symm)) ≫ K.map f =
      χ₂ ≫ eqToHom (congrArg K.obj hb.symm) := by
  subst ha hb hr
  obtain rfl := eq_of_heq h
  simpa using hχ

private theorem coconeEvalAt_of_core
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ U, IsGroupoid (Z.obj U)]
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z}
    (E : Z.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hE : ∀ t, (E.obj t).base.base = t.base)
    (q : A.action ⟶ B.action)
    (K : B.action.Grothendieck ⥤ Z.Grothendieck)
    (hcore : ∃ χ : ∀ (t : Z.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Z.Grothendieck) ⟶
        K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.obj t).fiber.val.obj l)),
      (∀ t l,
        HEq (χ t l).base
          (l.fiber.down.as ≫ (E.obj t).base.fiber.π ≫ eqToHom (hE t)).op) ∧
      (∀ t {l l'} (a : l ⟶ l'),
        χ t l ≫ K.map ((Pseudofunctor.Grothendieck.map q).map ((E.obj t).fiber.val.map a)) =
          χ t l') ∧
      ∀ {t t'} (m : t ⟶ t')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj t).base)),
        coGrothReverse Z m ≫ χ t l ≫
          K.map ((Pseudofunctor.Grothendieck.map q).map
            ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app l)) =
        χ t' (imageLabel (E.map m).base l)) :
    CoconeEvalAt G (𝟙 Z) (E ⋙ stackActionQuotientTotalMap G q) hE K := by
  obtain ⟨χ, hbase, hlab, hmap⟩ := hcore
  refine ⟨fun t l =>
      χ t l ≫ eqToHom (congrArg K.obj (stackActionQuotientTotalMap_obj_val G q (E.obj t) l).symm),
    ?_, ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ t l) _).trans (hbase t l)
  · intro t l l' a
    exact comp_eqToHom_of_heq_left K
      (stackActionQuotientTotalMap_obj_val G q (E.obj t) l)
      (stackActionQuotientTotalMap_obj_val G q (E.obj t) l')
      (χ t l) (χ t l') _ _ (stackActionQuotientTotalMap_obj_map G q (E.obj t) a) (hlab t a)
  · intro t t' m l
    have hrev :
        (⟨((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).map m).fiber⟩ :
          (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).obj t').base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).obj t').fiber⟩ : Z.Grothendieck) ⟶
          ⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 Z)).obj t).fiber⟩) =
        coGrothReverse Z m := by
      rw [Pseudofunctor.CoGrothendieck.map_id_map]
      exact (coGrothReverse_eq Z m).symm
    exact comp_eqToHom_of_heq_mid K
      (stackActionQuotientTotalMap_obj_val G q (E.obj t) l)
      (stackActionQuotientTotalMap_obj_val G q (E.obj t') (imageLabel (E.map m).base l))
      _ (coGrothReverse Z m) hrev (χ t l) (χ t' (imageLabel (E.map m).base l))
      _ _ (stackActionQuotientTotalMap_fiber_app G q (E.map m) l) (hmap m l)

private theorem isTorsorQuotientCoconeEvaluation_of_coconeEvalAt
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X
      (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ Z.val)
    (hb : ∀ t, ((TorsorCoconeDescent.coconePost (𝟙 G) X Z A c).obj t).base.base = t.base) :
    CoconeEvalAt G d
      (TorsorCoconeDescent.coconePost (𝟙 G) X Z A c) hb
      (TorsorCoconeDescent.coconeForgetLabels (𝟙 G) Z) →
    IsTorsorQuotientCoconeEvaluation (𝟙 G) X Z A c d :=
  (TorsorCoconeDescent.isTorsorQuotientCoconeEvaluation_coconePost_iff (𝟙 G) X Z A c d).mpr

/-- Cast-free criterion for `IsTorsorQuotientCoconeEvaluation (𝟙 G)` at the transported identity
morphism of the slice presentation of `[F/G]` for the trivial action. -/
theorem isTorsorQuotientCoconeEvaluation_id_of_core
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    (q : (trivialCoherentAction (yonedaGrp.obj G) F.val).action ⟶
      (trivialCoherentAction (yonedaGrp.obj G)
        (stackActionQuotientSlicePresentation G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).1).action) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let Zs : FppfSliceStack S :=
      ⟨P.1, stackActionQuotient_isStack G F A P.1 P.2.val P.2.property⟩
    letI : ∀ U, IsGroupoid (P.1.obj U) := fun U => Zs.property.1 U.as
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) P.1
    (∃ χ : ∀ (t : P.1.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (P.2.val.functor.obj t).base)),
      (⟨op t.base, t.fiber⟩ : P.1.Grothendieck) ⟶
        K.obj ((Pseudofunctor.Grothendieck.map q).obj ((P.2.val.functor.obj t).fiber.val.obj l)),
      (∀ t l,
        HEq (χ t l).base
          (l.fiber.down.as ≫ (P.2.val.functor.obj t).base.fiber.π ≫
            eqToHom (Functor.congr_obj P.2.property t)).op) ∧
      (∀ t {l l'} (a : l ⟶ l'),
        χ t l ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
          ((P.2.val.functor.obj t).fiber.val.map a)) = χ t l') ∧
      ∀ {t t'} (m : t ⟶ t')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (P.2.val.functor.obj t).base)),
        coGrothReverse P.1 m ≫ χ t l ≫
          K.map ((Pseudofunctor.Grothendieck.map q).map
            ((Functor.Fiber.fiberInclusion.map (P.2.val.functor.map m).fiber).app l)) =
        χ t' (imageLabel (P.2.val.functor.map m).base l)) →
    IsTorsorQuotientCoconeEvaluation (𝟙 G) F Zs A q
      ((trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val).symm ▸ 𝟙 P.1) := by
  intro A P Zs K hcore
  haveI : ∀ U, IsGroupoid (P.1.obj U) := fun U => Zs.property.1 U.as
  have hA : A.restrictGroup (yonedaGrp.map (𝟙 G)) = A :=
    trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val
  have hD : (stackActionQuotientSlicePresentation G F (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 =
      P.1 :=
    congrArg (fun X => (stackActionQuotientSlicePresentation G F X).1) hA
  have hB : (trivialCoherentAction (yonedaGrp.obj G) Zs.val).restrictGroup (yonedaGrp.map (𝟙 G)) =
      trivialCoherentAction (yonedaGrp.obj G) Zs.val :=
    trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Zs.val
  have hd : HEq ((hA.symm ▸ 𝟙 P.1 :
        (stackActionQuotientSlicePresentation G F (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
          Zs.val)) (𝟙 P.1) :=
    eqRec_heq_id (P := fun B => (stackActionQuotientSlicePresentation G F B).1 ⟶ Zs.val)
      hA.symm (𝟙 P.1)
  have hpost : HEq (TorsorCoconeDescent.coconePost (𝟙 G) F Zs A q)
      (P.2.val.functor ⋙ stackActionQuotientTotalMap G q) := by
    rw [TorsorCoconeDescent.coconePost_eq]
    exact comp_totalMap_heq G F Zs.val hA hB _ q (restrictGroupHom_trivial_id_heq G q)
  have hK : HEq (TorsorCoconeDescent.coconeForgetLabels (𝟙 G) Zs) K := by
    rw [TorsorCoconeDescent.coconeForgetLabels_eq]
    exact trivialAction_restrictId_K_heq G Zs
  have hb_post : ∀ t, ((TorsorCoconeDescent.coconePost (𝟙 G) F Zs A q).obj t).base.base = t.base :=
    fun t => (congrArg (fun y => y.base.base) (TorsorCoconeDescent.coconePost_obj (𝟙 G) F Zs A q t)).trans
      (Functor.congr_obj
        (stackActionQuotientSlicePresentation G F
          (A.restrictGroup (yonedaGrp.map (𝟙 G)))).2.property t)
  exact isTorsorQuotientCoconeEvaluation_of_coconeEvalAt G F Zs A q (hA.symm ▸ 𝟙 P.1) hb_post
    (coconeEvalAt_transport G hD hB hd hpost hK
      (coconeEvalAt_of_core G P.2.val.functor (fun t => Functor.congr_obj P.2.property t) q K hcore))

end HodgeAtoms.Stack
