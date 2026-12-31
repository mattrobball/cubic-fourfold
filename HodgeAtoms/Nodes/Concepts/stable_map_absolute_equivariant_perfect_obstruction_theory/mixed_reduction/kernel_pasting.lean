module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.strict_action
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.strict_nodal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_nodal.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_product_lift
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local infixr:80 " ≫ₛ " => @CategoryStruct.comp SchPseudofunctor _ _ _ _
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- The kernel pair of the mixed leg admits all six Cartesian pastings for
trace and direct image descent, given an action lift over the base cell. -/
theorem nodalKernelPastings
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X W : StackOver S}
    {V P Y Z : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom Y Z} {q : StackInGroupoids.Hom P Z}
    {g : StackInGroupoids.Hom W.X X.X} {p : StackInGroupoids.Hom P X.X}
    {l : StackInGroupoids.Hom V W.X} {u : StackInGroupoids.Hom V P}
    {k : StackInGroupoids.Hom V Y}
    {A : DmStackGroupAction (G := G) W.X W.toBase}
    {B : DmStackGroupAction (G := G) X.X X.toBase}
    (m : EquivariantDmStackMorphism W.X X.X W.toBase X.toBase g A B)
    (hg : g.vcomp X.toBase = W.toBase)
    (sqY : Square[V.toSchPseudofunctor; k, u; f, q])
    (sqC : Square[V.toSchPseudofunctor; l, u; g, p])
    (sqPr : Square[(groupSchemeActionProduct G W).X.toSchPseudofunctor;
      groupSchemeActionProjectionPseudofunctor G W, m.onProduct; g, groupSchemeActionProjectionPseudofunctor G X])
    (sqSm : Square[(groupSchemeActionProduct G W).X.toSchPseudofunctor; A.smul, m.onProduct; g, B.smul])
    (eY : k ≫ₛ f = u ≫ₛ q) (eC : l ≫ₛ g = u ≫ₛ p)
    (hY : cartesianSquareCell sqY = eqToIso eY)
    (hC : cartesianSquareCell sqC = eqToIso eC)
    (hp : cartesianSquareCell sqPr = @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ m.onProduct_snd.symm)
    (hm : cartesianSquareCell sqSm = @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ m.smul_hom) :
    let D := twoFibreProductStack k k
    let R := twoFibreProductStack q q
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst q q
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd q q
    let i : StackInGroupoids.Hom D V := TauCeti.Stack.twoFiberProduct.fst k k
    let j : StackInGroupoids.Hom D V := TauCeti.Stack.twoFiberProduct.snd k k
    let s := groupSchemeActionProjectionPseudofunctor G X
    let pr := groupSchemeActionProjectionPseudofunctor G W
    let v := m.onProduct
    let c := cartesianSquareCell sqY
    let r : StackInGroupoids.Hom D R := twoFiberProductCubeMap q q k k u u f c.symm c.symm
    ∀ (d : StackInGroupoids.Hom R (groupSchemeActionProduct G X).X)
      (L : Cell[R,X.X;b ≫ₛ p,d ≫ₛ B.smul]) (e1 : a ≫ₛ p = d ≫ₛ s),
      (∀ (ea : i ≫ₛ u = r ≫ₛ a) (eb : j ≫ₛ u = r ≫ₛ b),
        (∀ T (x : D.toSchPseudofunctor.obj T),
          (f.app T).toFunctor.map x.iso.hom ≫ cellAt (eqToIso eY).hom T x.snd =
          cellAt (eqToIso eY).hom T x.fst ≫ (q.app T).toFunctor.map (cellAt (eqToIso ea).hom T x) ≫
          ((r.app T).toFunctor.obj x).iso.hom ≫ (q.app T).toFunctor.map (cellAt (eqToIso eb).inv T x)) →
        ∀ (t : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X),
          t ≫ₛ pr = i ≫ₛ l → t ≫ₛ v = r ≫ₛ d →
          ∀ (h₀ : (j ≫ₛ l) ≫ₛ g = r ≫ₛ b ≫ₛ p) (h₁ : r ≫ₛ d ≫ₛ B.smul = (t ≫ₛ A.smul) ≫ₛ g),
          ∃ β : Cell[D,W.X;j ≫ₛ l,t ≫ₛ A.smul],
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) β g =
              eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r L ≪≫ eqToIso h₁) →
      ∃ (t : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X)
        (sa : Square[D.toSchPseudofunctor; i, r; u, a])
        (sb : Square[D.toSchPseudofunctor; j, r; u, b])
        (st : Square[D.toSchPseudofunctor; t, r; v, d])
        (U : Square[D.toSchPseudofunctor; j.vcomp k, r; f, b.vcomp q])
        (M : Square[D.toSchPseudofunctor; t.vcomp pr, r; g, d.vcomp s])
        (N : Square[D.toSchPseudofunctor; t.vcomp A.smul, r; g, d.vcomp B.smul])
        (e0 : i ≫ₛ l = t ≫ₛ pr) (β : Cell[D,W.X;j ≫ₛ l,t ≫ₛ A.smul]),
        IsNodalPasting sqY sa U (twoFibreProductComm k k) (twoFibreProductComm q q) ∧
        IsNodalPasting sqY sb U (Iso.refl _) (Iso.refl _) ∧
        IsNodalPasting sqC sa M (eqToIso e0) (eqToIso e1) ∧
        IsNodalPasting sqC sb N β L ∧
        IsNodalPasting sqPr st M (Iso.refl _) (Iso.refl _) ∧
        IsNodalPasting sqSm st N (Iso.refl _) (Iso.refl _) := by
  intro D R a b i j s pr v c r d L e1 lift
  obtain ⟨ea,eb,sa,sb,U,ha,hb,hU,hU',hf⟩ := kernelPairNodalPaste k q u f sqY
  change i ≫ₛ u = r ≫ₛ a at ea
  change j ≫ₛ u = r ≫ₛ b at eb
  have he : (i ≫ₛ l) ≫ₛ g = (r ≫ₛ d) ≫ₛ s := by
    rw [sch_comp_assoc, eC, ← sch_comp_assoc, ea, sch_comp_assoc, e1, sch_comp_assoc]
  obtain ⟨t,e0,et⟩ := curveActionProductLift (D := D) (W := W) (M := X) m
    (i ≫ₛ l) (r ≫ₛ d) hg he
  obtain ⟨st,M,ht,hM,hM'⟩ := strictNodalProjectionPaste (t := t) (d := d)
    sqC sa sqPr eC ea m.onProduct_snd.symm hC ha hp e0.symm e1 et
  have h₀ : (j ≫ₛ l) ≫ₛ g = r ≫ₛ b ≫ₛ p := by
    rw [sch_comp_assoc, eC, ← sch_comp_assoc, eb, sch_comp_assoc]
  have h₁ : r ≫ₛ d ≫ₛ B.smul = (t ≫ₛ A.smul) ≫ₛ g := by
    change t ≫ₛ v = r ≫ₛ d at et
    have em : A.smul ≫ₛ g = v ≫ₛ B.smul := m.smul_hom
    rw [← sch_comp_assoc, ← et, sch_comp_assoc, sch_comp_assoc t A.smul, em]
  obtain ⟨β,hβ⟩ := lift ea eb (by rw [← hY]; exact hf) t e0 et h₀ h₁
  obtain ⟨N,hN,hN'⟩ := strictNodalActionPaste sqC sb st sqSm eC eb et m.smul_hom
    hC hb ht hm β L h₀ h₁ hβ
  exact ⟨t,sa,sb,st,U,M,N,e0.symm,β,hU,hU',hM,hN,hM',hN'⟩

end HodgeAtoms
