module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import Mathlib.CategoryTheory.CommSq
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof_mark

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])


/-- The two specified isomorphisms of composite legs identify the pasted
Cartesian square with the chosen outer square. -/
def IsNodalPasting
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    : Prop :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell

set_option cleanup.letToHave false
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))


/-- A direct image comparison with specified Cartesian mates is marked if
the coefficient comparisons compose on the lifted overlap of the curves. -/
theorem nodalDirectImageOverlap
    {Y C V W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Y Z} {g : StackInGroupoids.Hom C X.X}
    {u : StackInGroupoids.Hom V P}
    {v : StackInGroupoids.Hom W (groupSchemeActionProduct G X).X}
    {k : StackInGroupoids.Hom V Y} {l : StackInGroupoids.Hom V C}
    {pr sm : StackInGroupoids.Hom W C}
    (hY : IsDeligneMumford Y) (hC : IsDeligneMumford C)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (sqY : Square[V.toSchPseudofunctor; k, u; f, q])
    (sqC : Square[V.toSchPseudofunctor; l, u; g, p])
    (sqPr : Square[W.toSchPseudofunctor; pr, v; g, groupSchemeActionProjectionPseudofunctor G X])
    (sqSm : Square[W.toSchPseudofunctor; sm, v; g, action.smul])
    (E : DerivedCategory (Mod[Y])) (A : DerivedCategory (Mod[C]))
    (w : (K[k,hY,hV]).obj E ⟶ (K[l,hC,hV]).obj A)
    (δ : (K[pr,hC,hW]).obj A ⟶ (K[sm,hC,hW]).obj A)
    (j : (K[q,hZ,hP]).obj ((F[f,hZ,hY]).obj E) ≅ (K[p,hX,hP]).obj ((F[g,hX,hC]).obj A))
    (α : EquivariantActionGroupoidDescent S G hX action ((F[g,hX,hC]).obj A) hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (hj : j.hom ≫ nodalCartesianDerivedComparison sqC hC hX hV hP A =
      nodalCartesianDerivedComparison sqY hY hZ hV hP E ≫ (F[u,hP,hV]).map w)
    (hδ : α.descentIso.hom ≫ nodalCartesianDerivedComparison sqSm hC hX hW hGX A =
      nodalCartesianDerivedComparison sqPr hC hX hW hGX A ≫ (F[v,hGX,hW]).map δ) :
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let d := O.transition

  ∀ {D : StackInGroupoids.{u}} {r : StackInGroupoids.Hom D R}
    {i i' : StackInGroupoids.Hom D V} {t : StackInGroupoids.Hom D W}
    (hD : IsDeligneMumford D)
    (sa : Square[D.toSchPseudofunctor; i, r; u, a])
    (sb : Square[D.toSchPseudofunctor; i', r; u, b])
    (st : Square[D.toSchPseudofunctor; t, r; v, d])
    (U : Square[D.toSchPseudofunctor; i'.vcomp k, r; f, b.vcomp q])
    (M : Square[D.toSchPseudofunctor; t.vcomp pr, r; g, d.vcomp s])
    (N : Square[D.toSchPseudofunctor; t.vcomp sm, r; g, d.vcomp action.smul])
    (c : Cell[D,Y;i.vcomp k,i'.vcomp k])
    (b₀ : Cell[D,C;i.vcomp l,t.vcomp pr]) (b₁ : Cell[D,C;i'.vcomp l,t.vcomp sm]),
    IsNodalPasting sqY sa U c (twoFibreProductComm q q) →
    IsNodalPasting sqY sb U (Iso.refl _) (Iso.refl _) →
    IsNodalPasting sqC sa M b₀ O.before →
    IsNodalPasting sqC sb N b₁ O.afterAction →
    IsNodalPasting sqPr st M (Iso.refl _) (Iso.refl _) →
    IsNodalPasting sqSm st N (Iso.refl _) (Iso.refl _) →
    ∀ [hm : Mono (nodalCartesianDerivedComparison N hC hX hD hR A)],
    let l₀ := dmEtaleDerivedTriangleComparison k i (i'.vcomp k) c hV hY hD
    let l₁ := dmEtaleDerivedTriangleComparison k i' (i'.vcomp k) (Iso.refl _) hV hY hD
    let r₀ := dmEtaleDerivedTriangleComparison l i (t.vcomp pr) b₀ hV hC hD
    let r₁ := dmEtaleDerivedTriangleComparison l i' (t.vcomp sm) b₁ hV hC hD
    let s₀ := dmEtaleDerivedTriangleComparison pr t (t.vcomp pr) (Iso.refl _) hW hC hD
    let s₁ := dmEtaleDerivedTriangleComparison sm t (t.vcomp sm) (Iso.refl _) hW hC hD
    (l₀.inv.app E ≫ (K[i,hV,hD]).map w ≫ r₀.hom.app A) ≫
      (s₀.inv.app A ≫ (K[t,hW,hD]).map δ ≫ s₁.hom.app A) =
        l₁.inv.app E ≫ (K[i',hV,hD]).map w ≫ r₁.hom.app A →
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j α := by
  intro R hR a b product s d D r i i' t hD sa sb st U M N c b₀ b₁
    ha hb h₀ h₁ hp hs hm l₀ l₁ r₀ r₁ s₀ s₁ eq
  refine dmTorsorObjectMarking_directImage q p action O hX hP hZ hGX hTriple j α
    (F[r,hR,hD]) (nodalCartesianDerivedComparison U hY hZ hD hR E)
    (nodalCartesianDerivedComparison M hC hX hD hR A)
    (nodalCartesianDerivedComparison N hC hX hD hR A) _ _ _ ?_ ?_ ?_ eq
  · exact @nodalCartesianDerivedComparison_roofFace Y Z C X.X V P D R f g k q u i a r (i'.vcomp k) (b.vcomp q) l p (t.vcomp pr) (d.vcomp s)
      sqY sa U c (twoFibreProductComm q q) ha
      sqC M b₀ O.before h₀ hC hX A hY hZ hV hP hD hR E w j.hom hj
  · exact @nodalCartesianDerivedComparison_roofFace Y Z C X.X V P D R f g k q u i' b r (i'.vcomp k) (b.vcomp q) l p (t.vcomp sm) (d.vcomp action.smul)
      sqY sb U (Iso.refl _) (Iso.refl _) hb
      sqC N b₁ O.afterAction h₁ hC hX A hY hZ hV hP hD hR E w j.hom hj
  · exact @nodalCartesianDerivedComparison_roofFace C X.X C X.X W product D R g g pr s v t d r (t.vcomp pr) (d.vcomp s) sm action.smul (t.vcomp sm) (d.vcomp action.smul)
      sqPr st M (Iso.refl _) (Iso.refl _) hp
      sqSm N (Iso.refl _) (Iso.refl _) hs hC hX A hC hX hW hGX hD hR A δ α.descentIso.hom hδ

end HodgeAtoms
