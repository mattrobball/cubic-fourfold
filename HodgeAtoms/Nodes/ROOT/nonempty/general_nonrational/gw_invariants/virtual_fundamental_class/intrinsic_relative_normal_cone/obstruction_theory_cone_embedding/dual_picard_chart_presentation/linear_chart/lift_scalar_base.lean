module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Natural automorphisms of the base schemes of scalar-labelled tests
are trivial, by extension from scalar sections to the action domain. -/
theorem chartLiftScalarBase {S : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X N π p)
    (e : ∀ (x : N.toSchPseudofunctor.CoGrothendieck) (_ : Γ(x.base, ⊤)), x.base ≅ x.base)
    (h : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)),
      f.base ≫ (e y s).hom = (e x (f.base.appTop s)).hom ≫ f.base)
    (x : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)) :
    (e x s).hom = 𝟙 x.base := by
  let D := actionDomain X N π p
  have hn : ∀ (z w : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤))
      (t : Γ(w.base, ⊤))
      (k : (⟨z.base, (scalarSectionOnTest π p z.base r).obj z.fiber⟩ : D.CoGrothendieck) ⟶
        ⟨w.base, (scalarSectionOnTest π p w.base t).obj w.fiber⟩),
      k.base ≫ (e w t).hom = (e z r).hom ≫ k.base := by
    intro z w r t k
    let q := TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) p) π
    have hr : r = k.base.appTop t := (normalSectionActionMap π p A z w r t k).choose
    exact (h (x := z) (y := w) ((map q).map k) t).trans
      (congrArg (fun a => (e z a).hom ≫ k.base) hr.symm)
  obtain ⟨j, hj⟩ := normalSectionNatIso π p (forget D) (forget D) e hn
  exact (hj x s).symm.trans (forget_auto_trivial D j _)

end HodgeAtoms.Stack
