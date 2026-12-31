module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A family of curves `π : C ⟶ D` glued from two families `πL : L ⟶ D` and `πR : R ⟶ D` along one
section of each. On the curve over a scheme `T ⟶ D` there is an étale atlas `V` by a scheme on which
the two pieces and the section become the legs of a pushout along closed immersions. -/
structure OneNodeFamily {D C L R : StackInGroupoids.{u}} (π : StackInGroupoids.Hom C D)
    (πL : StackInGroupoids.Hom L D) (πR : StackInGroupoids.Hom R D) where
  /-- The first piece. -/
  l : StackInGroupoids.Hom L C
  /-- The second piece. -/
  r : StackInGroupoids.Hom R C
  /-- The section of the first piece. -/
  s : StackInGroupoids.Hom D L
  /-- The section of the second piece. -/
  t : StackInGroupoids.Hom D R
  overL : Cell(L, D; πL, l.vcomp π)
  overR : Cell(R, D; πR, r.vcomp π)
  sectionL : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL)
  sectionR : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, t.vcomp πR)
  /-- The two sections meet in the glued curve. -/
  node : Cell(D, C; t.vcomp r, s.vcomp l)
  node_over : sectionR ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t overR ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) t r π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) node π =
    sectionL ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s overL ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) s l π).symm
  glued : ∀ (T : Scheme.{u}) (d : StackInGroupoids.Hom (schemeStack T) D),
    ∃ (V VL VR VZ : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack π d))
      (jL : VZ ⟶ VL) (jR : VZ ⟶ VR) (iL : VL ⟶ V) (iR : VR ⟶ V)
      (vL : StackInGroupoids.Hom (schemeStack VL) L) (vR : StackInGroupoids.Hom (schemeStack VR) R)
      (vZ : StackInGroupoids.Hom (schemeStack VZ) D),
      let vC : StackInGroupoids.Hom (schemeStack V) C :=
        v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π d)
      IsRepresentableWith (HoldsViaSome @Etale) v ∧ IsRepresentableWith (HoldsViaSome @Surjective) v ∧
      IsClosedImmersion jL ∧ IsClosedImmersion jR ∧ IsClosedImmersion iL ∧ IsClosedImmersion iR ∧
      IsPushout jL jR iL iR ∧ IsTwoCartesian vL (schemeStackMap iL) l vC ∧
      IsTwoCartesian vR (schemeStackMap iR) r vC ∧
      IsTwoCartesian vZ (schemeStackMap (jL ≫ iL)) (s.vcomp l) vC

end HodgeAtoms.Stack
