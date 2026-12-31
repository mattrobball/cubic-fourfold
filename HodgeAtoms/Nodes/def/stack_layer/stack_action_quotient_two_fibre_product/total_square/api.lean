module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.sections_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.square_modification
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.total_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.groth_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.postcomp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u v w

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

section Free

variable {W : Type*} [Category* W] {W₁ : Type*} [Category* W₁] {W₂ : Type*} [Category* W₂]
  {W₀ : Type*} [Category* W₀] {D : Type*} [Category* D]

/-- A square of functors is a 2-pullback by an isomorphism lying over identities of `D`. -/
private def IsTwoPullbackSquare (K : W ⥤ W₁) (R : W ⥤ W₂) (Q : W₁ ⥤ W₀) (T : W₂ ⥤ W₀)
    (π : W₀ ⥤ D) : Prop :=
    ∃ E : K ⋙ Q ≅ R ⋙ T,
      (∀ x, ∃ h, π.map (E.hom.app x) = eqToHom h) ∧
      (∀ {x y} (n : K.obj x ⟶ K.obj y) (g : R.obj x ⟶ R.obj y),
        Q.map n ≫ E.hom.app y = E.hom.app x ≫ T.map g →
          ∃! h : x ⟶ y, K.map h = n ∧ R.map h = g) ∧
      ∀ (y : W₁) (c : W₂) (ζ : Q.obj y ≅ T.obj c),
        ∃ (z : W) (a : y ≅ K.obj z) (b : c ≅ R.obj z),
          Q.map a.hom ≫ E.hom.app z = ζ.hom ≫ T.map b.hom

/-- The defining property of a 2-pullback square of functors. -/
private theorem isTwoPullbackSquare_elim {K : W ⥤ W₁} {R : W ⥤ W₂} {Q : W₁ ⥤ W₀} {T : W₂ ⥤ W₀}
    {π : W₀ ⥤ D}
    (h : IsTwoPullbackSquare K R Q T π) :
    ∃ E : K ⋙ Q ≅ R ⋙ T,
      (∀ x, ∃ h, π.map (E.hom.app x) = eqToHom h) ∧
      (∀ {x y} (n : K.obj x ⟶ K.obj y) (g : R.obj x ⟶ R.obj y),
        Q.map n ≫ E.hom.app y = E.hom.app x ≫ T.map g →
          ∃! h : x ⟶ y, K.map h = n ∧ R.map h = g) ∧
      ∀ (y : W₁) (c : W₂) (ζ : Q.obj y ≅ T.obj c),
        ∃ (z : W) (a : y ≅ K.obj z) (b : c ≅ R.obj z),
          Q.map a.hom ≫ E.hom.app z = ζ.hom ≫ T.map b.hom := h

end Free

section Cog
variable {C : Type*} [Category* C]
  {M M₁ M₂ M₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

open Pseudofunctor in
/-- The total categories of a square of pseudofunctors which is a 2-pullback in every fibre form a
2-pullback square. -/
private theorem isTwoPullbackSquare_of_eq (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀)
    (t : M₂ ⟶ M₀) (ε : k ≫ q ≅ r ≫ t)
    (full : ∀ (j : C) {x y : M.obj ⟨op j⟩}
      (n : (k.app ⟨op j⟩).toFunctor.obj x ⟶ (k.app ⟨op j⟩).toFunctor.obj y)
      (g : (r.app ⟨op j⟩).toFunctor.obj x ⟶ (r.app ⟨op j⟩).toFunctor.obj y),
      (q.app ⟨op j⟩).toFunctor.map n ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app y =
        (ε.hom.as.app ⟨op j⟩).toNatTrans.app x ≫ (t.app ⟨op j⟩).toFunctor.map g →
      ∃! h : x ⟶ y, (k.app ⟨op j⟩).toFunctor.map h = n ∧ (r.app ⟨op j⟩).toFunctor.map h = g)
    (ess : ∀ (j : C) (y : M₁.obj ⟨op j⟩) (c : M₂.obj ⟨op j⟩)
      (ζ : (q.app ⟨op j⟩).toFunctor.obj y ≅ (t.app ⟨op j⟩).toFunctor.obj c),
      ∃ (z : M.obj ⟨op j⟩) (a : y ≅ (k.app ⟨op j⟩).toFunctor.obj z)
        (b : c ≅ (r.app ⟨op j⟩).toFunctor.obj z),
        (q.app ⟨op j⟩).toFunctor.map a.hom ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app z =
          ζ.hom ≫ (t.app ⟨op j⟩).toFunctor.map b.hom)
    {D : Type*} [Category* D] (K : M.CoGrothendieck ⥤ M₁.CoGrothendieck)
    (R : M.CoGrothendieck ⥤ M₂.CoGrothendieck) (Q : M₁.CoGrothendieck ⥤ M₀.CoGrothendieck)
    (T : M₂.CoGrothendieck ⥤ M₀.CoGrothendieck) (L : C ⥤ D) (π : M₀.CoGrothendieck ⥤ D)
    (hK : K = CoGrothendieck.map k) (hR : R = CoGrothendieck.map r)
    (hQ : Q = CoGrothendieck.map q) (hT : T = CoGrothendieck.map t)
    (hπ : π = CoGrothendieck.forget M₀ ⋙ L) :
    IsTwoPullbackSquare K R Q T π :=
  exists_coGrothendieck_pullback_of_eq k r q t ε full ess K R Q T L π hK hR hQ hT hπ

end Cog

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F₀ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}

/-- Isomorphisms between composites of equivariant postcompositions given on components by one
isomorphism of squares of Grothendieck constructions commute with precomposition. -/
private theorem coherentEquivariantMapsSquare_precomp
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (E : Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductFst G f g) ⋙
          Pseudofunctor.Grothendieck.map f ≅
        Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductSnd G f g) ⋙
          Pseudofunctor.Grothendieck.map g)
    {Q R : Mod (Over S) G.X} (c : Q ⟶ R)
    (εQ : coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductFst G f g) Q ⋙
          coherentEquivariantMapsPostcomp G f Q ≅
        coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductSnd G f g) Q ⋙
          coherentEquivariantMapsPostcomp G g Q)
    (εR : coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductFst G f g) R ⋙
          coherentEquivariantMapsPostcomp G f R ≅
        coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductSnd G f g) R ⋙
          coherentEquivariantMapsPostcomp G g R)
    (hQ : ∀ Φ d, ∃ h₁ h₂, ((εQ.hom.app Φ).1).app d =
      eqToHom h₁ ≫ E.hom.app (Φ.1.obj d) ≫ eqToHom h₂)
    (hR : ∀ Φ d, ∃ h₁ h₂, ((εR.hom.app Φ).1).app d =
      eqToHom h₁ ≫ E.hom.app (Φ.1.obj d) ≫ eqToHom h₂)
    (Φ : CoherentEquivariantMaps G (coherentActionTwoFibreProductAction G f g) R) :
    HEq (εQ.hom.app ((coherentEquivariantMapsPrecomp G
        (coherentActionTwoFibreProductAction G f g) c).obj Φ))
      ((coherentEquivariantMapsPrecomp G A₀ c).map (εR.hom.app Φ)) := by
  refine heq_of_eq ?_
  apply Functor.Fiber.hom_ext
  refine NatTrans.ext (funext fun d => ?_)
  obtain ⟨_, _, e1⟩ := hQ ((coherentEquivariantMapsPrecomp G
    (coherentActionTwoFibreProductAction G f g) c).obj Φ) d
  obtain ⟨_, _, e2⟩ := hR Φ ((schemeActionLabelsMap G c).obj d)
  exact e1.trans e2.symm

/-- The strong transformation underlying `stackActionQuotientTotalMap`. -/
private def totalTrans {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (α : A.action ⟶ B.action) :
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor') ⟶
      (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G B).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor') :=
  (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α))

private theorem totalMap_eq_map {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (α : A.action ⟶ B.action) :
    stackActionQuotientTotalMap G α = Pseudofunctor.CoGrothendieck.map (totalTrans G α) :=
  rfl

private theorem projection_eq_forget {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget _ ⋙
        Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) :=
  rfl

/-- The squares of categories of equivariant torsor maps of the action-diagram fibre product
assemble to a modification which is a 2-pullback over every torsor. -/
private theorem exists_totalSquare_modification
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    ∃ σ : totalTrans G (coherentActionTwoFibreProductFst G f g) ≫ totalTrans G f ≅
        totalTrans G (coherentActionTwoFibreProductSnd G f g) ≫ totalTrans G g,
      (∀ (j) {x y} (n) (m),
        ((totalTrans G f).app ⟨op j⟩).toFunctor.map n ≫
            (σ.hom.as.app ⟨op j⟩).toNatTrans.app y =
          (σ.hom.as.app ⟨op j⟩).toNatTrans.app x ≫
            ((totalTrans G g).app ⟨op j⟩).toFunctor.map m →
        ∃! h : x ⟶ y,
          ((totalTrans G (coherentActionTwoFibreProductFst G f g)).app ⟨op j⟩).toFunctor.map h = n ∧
          ((totalTrans G (coherentActionTwoFibreProductSnd G f g)).app ⟨op j⟩).toFunctor.map h =
            m) ∧
      ∀ (j) (y) (c) (ζ : ((totalTrans G f).app ⟨op j⟩).toFunctor.obj y ≅
          ((totalTrans G g).app ⟨op j⟩).toFunctor.obj c),
        ∃ (z : _)
          (a : y ≅ ((totalTrans G (coherentActionTwoFibreProductFst G f g)).app
            ⟨op j⟩).toFunctor.obj z)
          (b : c ≅ ((totalTrans G (coherentActionTwoFibreProductSnd G f g)).app
            ⟨op j⟩).toFunctor.obj z),
          ((totalTrans G f).app ⟨op j⟩).toFunctor.map a.hom ≫
              (σ.hom.as.app ⟨op j⟩).toNatTrans.app z =
            ζ.hom ≫ ((totalTrans G g).app ⟨op j⟩).toFunctor.map b.hom := by
  obtain ⟨εf, hfull, hess⟩ := exists_coherentActionTwoFibreProduct_square G f g
  obtain ⟨E, hEcomp, hvert, gfull, gess⟩ := exists_grothendieck_pullback
    (coherentActionTwoFibreProductFst G f g) (coherentActionTwoFibreProductSnd G f g) f g εf
    (fun j => hfull ⟨j⟩) (fun j y c ζ => hess ⟨j⟩ y c ζ)
  choose ε' hε' hfull' hess' using fun Q : Mod (Over S) G.X =>
    exists_coherentEquivariantMaps_fibre_square_of G f g εf E hEcomp hvert gfull gess Q
  obtain ⟨σ, hσ⟩ := exists_mapNatTransSquareIso
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G
      (coherentActionTwoFibreProductFst G f g)))
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G f))
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G
      (coherentActionTwoFibreProductSnd G f g)))
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G g))
    (fun b => Cat.Hom.isoMk (ε' ((torsorTotalSpace G).obj b.unop)))
    (fun {a b} m Φ => coherentEquivariantMapsSquare_precomp G f g E
      ((torsorTotalSpace G).map m.unop) (ε' _) (ε' _) (hε' _) (hε' _) Φ)
  refine ⟨σ, fun j x y n m h => ?_, fun j y c ζ => ?_⟩
  · rw [hσ] at h
    exact hfull' ((torsorTotalSpace G).obj j) n m h
  · rw [hσ]
    exact hess' ((torsorTotalSpace G).obj j) y c ζ

/-- The square of total categories of equivariant torsor maps is a 2-pullback. -/
private theorem isTwoPullbackSquare_total
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    IsTwoPullbackSquare (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g))
      (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g))
      (stackActionQuotientTotalMap G f) (stackActionQuotientTotalMap G g)
      (stackActionQuotientProjection G A₀) := by
  obtain ⟨σ, hfull, hess⟩ := exists_totalSquare_modification G f g
  have e1 := isTwoPullbackSquare_of_eq (D := Over S)
    (totalTrans G (coherentActionTwoFibreProductFst G f g))
    (totalTrans G (coherentActionTwoFibreProductSnd G f g))
    (totalTrans G f) (totalTrans G g) σ hfull hess
  have e2 := e1 (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g))
  have e3 := e2 (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g))
  have e4 := e3 (stackActionQuotientTotalMap G f)
  have e5 := e4 (stackActionQuotientTotalMap G g)
  have e6 := e5 (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))))
  have e7 := e6 (stackActionQuotientProjection G A₀)
  have e8 := e7 (totalMap_eq_map G _) (totalMap_eq_map G _) (totalMap_eq_map G f)
    (totalMap_eq_map G g) (projection_eq_forget G A₀)
  with_reducible exact e8

/-- The square of total categories of equivariant torsor maps of the action-diagram fibre
product is a 2-pullback. -/
theorem exists_stackActionQuotientTotal_productSquare
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    ∃ ε : stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g) ⋙
          stackActionQuotientTotalMap G f ≅
        stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g) ⋙
          stackActionQuotientTotalMap G g,
      (∀ x, ∃ h, (stackActionQuotientProjection G A₀).map (ε.hom.app x) = eqToHom h) ∧
      (∀ {x y} (n : (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g)).obj x ⟶
          (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g)).obj y)
        (m : (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g)).obj x ⟶
          (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g)).obj y),
        (stackActionQuotientTotalMap G f).map n ≫ ε.hom.app y =
          ε.hom.app x ≫ (stackActionQuotientTotalMap G g).map m →
          ∃! h : x ⟶ y,
            (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g)).map h = n ∧
            (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g)).map h = m) ∧
      ∀ (y : StackActionQuotientTotal G A₁) (c : StackActionQuotientTotal G A₂)
        (ζ : (stackActionQuotientTotalMap G f).obj y ≅
          (stackActionQuotientTotalMap G g).obj c),
        ∃ (z : StackActionQuotientTotal G (coherentActionTwoFibreProductAction G f g))
          (k : y ≅ (stackActionQuotientTotalMap G (coherentActionTwoFibreProductFst G f g)).obj z)
          (l : c ≅ (stackActionQuotientTotalMap G (coherentActionTwoFibreProductSnd G f g)).obj z),
          (stackActionQuotientTotalMap G f).map k.hom ≫ ε.hom.app z =
            ζ.hom ≫ (stackActionQuotientTotalMap G g).map l.hom :=
  isTwoPullbackSquare_elim (isTwoPullbackSquare_total G f g)

/-- The total functor of an equivariant map which is an equivalence on every fibre is an
equivalence. -/
theorem stackActionQuotientTotalMap_isEquivalence
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (α : A.action ⟶ B.action) (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    (stackActionQuotientTotalMap G α).IsEquivalence := by
  have h := coGrothendieckMap_isEquivalence
    ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
      (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α)))
    (fun a => coherentEquivariantMapsPostcomp_isEquivalence G α hα
      ((torsorTotalSpace G).obj a.as.unop))
  exact h

end HodgeAtoms.Stack
