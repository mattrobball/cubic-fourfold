module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.strict_total_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.translation_fiber

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w w'

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- Commuting endomorphisms, read as an equation between composites. -/
theorem comp_comm_of_commute {C : Type*} [Category* C] {X : C} {n m : X ⟶ X}
    (h : Commute (End.of n) (End.of m)) : n ≫ m = m ≫ n :=
  (congrArg End.asHom h.eq).symm

/-- A commutation law up to transport for a fibre arrow and two functors holds for the same data
read in an equal category. Only the data are compared, never the composites. -/
theorem fibre_comm_law_congr {D D' : Cat.{w, w'}} (hD : D = D')
    {T A : D ⥤ D} {T' A' : D' ⥤ D'} (hT : HEq T T') (hA : HEq A A') {V : D} {V' : D'}
    (hV : HEq V V') {t : V ⟶ T.obj V} {t' : V' ⟶ T'.obj V'} (ht : HEq t t')
    (h : ∀ a : V ⟶ A.obj V, ∃ e : T.obj (A.obj V) = A.obj (T.obj V),
      (t ≫ T.map a) ≫ eqToHom e = a ≫ A.map t) :
    ∀ a : V' ⟶ A'.obj V', ∃ e : T'.obj (A'.obj V') = A'.obj (T'.obj V'),
      (t' ≫ T'.map a) ≫ eqToHom e = a ≫ A'.map t' := by
  subst hD
  cases hT
  cases hA
  cases hV
  cases ht
  exact h

/-- In the total category of a contravariant diagram of categories, the lift of a fibre arrow over
`f` commutes with every endomorphism over `g`, if `f` and `g` commute and the fibre arrow commutes
with all fibre arrows over `g`. -/
theorem strictTotal_commute {C : Type*} [Category* C] (K : Cᵒᵖ ⥤ Cat.{w, w'})
    (X : (strictPseudofunctor K).CoGrothendieck) (f g : X.base ⟶ X.base) (hfg : f ≫ g = g ≫ f)
    (T A : K.obj (op X.base) ⥤ K.obj (op X.base))
    (hT : (K.map f.op).toFunctor = T) (hA : (K.map g.op).toFunctor = A)
    (t : X.fiber ⟶ T.obj X.fiber)
    (h : ∀ a : X.fiber ⟶ A.obj X.fiber, ∃ e : T.obj (A.obj X.fiber) = A.obj (T.obj X.fiber),
      (t ≫ T.map a) ≫ eqToHom e = a ≫ A.map t)
    (m : X ⟶ X) (hm : m.base = g) :
    Commute (End.of (⟨f, t ≫ eqToHom (Functor.congr_obj hT.symm X.fiber)⟩ : X ⟶ X)) (End.of m) :=
  congrArg End.of (strictTotal_comm_of_precomp K X f g hfg T A hT hA t h m hm).symm

/-- For a commutative group the pointed torsor translation commutes with all vertical
endomorphisms. -/
theorem translation_commute_vertical {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hG : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    (F : FppfSliceStack S) {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q))
    (g : (yonedaGrp.obj G).obj (op U)) :
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    let X : StackActionQuotientTotal G B := ⟨⟨U, q⟩, V⟩
    let τ := pointedTorsorTranslation G q s hs g
    let t := trivialActionSectionTranslateMap G F.property.1 q s hs g V
    let n : X ⟶ X := ⟨verticalBaseAt G q τ,
      t ≫ eqToHom (Functor.congr_obj (total_functor_verticalBase_eq G F q τ).symm V)⟩
    ∀ m : X ⟶ X, m.base.base = 𝟙 U → Commute (End.of n) (End.of m) := by
  let B := trivialCoherentAction (yonedaGrp.obj G) F.val
  let X : StackActionQuotientTotal G B := ⟨⟨U, q⟩, V⟩
  let τ := pointedTorsorTranslation G q s hs g
  refine fun m hm => ?_
  obtain ⟨β, hβ⟩ := exists_verticalBaseAt_of_base_eq_id G q m.base hm
  have hc := pointedTorsorTranslation_comm_hom G hG s hs s hs g β
  have hb : verticalBaseAt G q τ ≫ verticalBaseAt G q β =
      verticalBaseAt G q β ≫ verticalBaseAt G q τ :=
    (verticalBaseAt_comp G q τ β).trans
      ((congrArg (verticalBaseAt G q) hc).trans (verticalBaseAt_comp G q β τ).symm)
  have hd : torsorModHom G q τ ≫ torsorModHom G q β =
      torsorModHom G q β ≫ torsorModHom G q τ := congrArg (torsorModHom G q) hc
  exact strictTotal_commute ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G B)
    ⟨⟨U, q⟩, V⟩ (verticalBaseAt G q τ) (verticalBaseAt G q β) hb
    (coherentEquivariantMapsPrecomp G B (torsorModHom G q τ))
    (coherentEquivariantMapsPrecomp G B (torsorModHom G q β))
    (total_functor_verticalBase_eq G F q τ) (total_functor_verticalBase_eq G F q β)
    (trivialActionSectionTranslateMap G F.property.1 q s hs g V)
    (fibre_comm_law_congr (D := Cat.of (CoherentEquivariantMaps G B (qMod G q)))
      rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (translation_comm_of_torsor_comm G F q s hs g V β hd)) m hβ

end HodgeAtoms.Stack
