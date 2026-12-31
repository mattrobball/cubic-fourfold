module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack


variable {S : Scheme.{0}} {X Y U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U Y p d)
    (B : PointedContractingA1Action X Z π b)
    (φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- For actions over possibly different bases, a total scalar square
evaluated on Cartesian lifts gives the fibre restriction equation. -/
theorem chartLiftScalarPull
    (α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
      A.m T s ⋙ (φ.app ⟨op T⟩).toFunctor ≅ (φ.app ⟨op T⟩).toFunctor ⋙ B.m T s)
    (hn : ∀ {x y : Y.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
      (ι Z.toSchPseudofunctor x.base).map ((α x.base (k.base.appTop s)).hom.app x.fiber) ≫
          normalActionScaledArrow B ((Pseudofunctor.CoGrothendieck.map φ).map k) s =
        (Pseudofunctor.CoGrothendieck.map φ).map (normalActionScaledArrow A k s) ≫
          (ι Z.toSchPseudofunctor y.base).map ((α y.base s).hom.app y.fiber))
    {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (x : Y.toSchPseudofunctor.obj ⟨op T⟩) :
    let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let r := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let a := (φ.naturality f.op.toLoc).hom.toNatTrans
    (α T' (f.appTop s)).hom.app (u.obj x) ≫
        (B.m T' (f.appTop s)).map (a.app x) ≫
        scalarActionPullbackAt π b B.action f s (B.restrictSection f s)
          ((φ.app ⟨op T⟩).toFunctor.obj x) =
      (φ.app ⟨op T'⟩).toFunctor.map
        (scalarActionPullbackAt p d A.action f s (A.restrictSection f s) x) ≫
        a.app ((A.m T s).obj x) ≫ r.map ((α T s).hom.app x) := by
  have e := hn (cartesianLift x f) s
  open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck in
    erw [ι_map_comp_eq, comp_ι_map_eq] at e
  rw [normalActionScaledArrow_apply, normalActionScaledArrow_apply] at e
  have h' := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  intro u r a
  change (α T' (f.appTop s)).hom.app (u.obj x) ≫
        (B.m T' (f.appTop s)).map ((φ.app ⟨op T'⟩).toFunctor.map (𝟙 _) ≫ a.app x) ≫
        scalarActionPullbackAt π b B.action f s (B.restrictSection f s)
          ((φ.app ⟨op T⟩).toFunctor.obj x) =
      ((φ.app ⟨op T'⟩).toFunctor.map
        ((A.m T' (f.appTop s)).map (𝟙 _) ≫
          scalarActionPullbackAt p d A.action f s (A.restrictSection f s) x) ≫
        a.app ((A.m T s).obj x)) ≫ r.map ((α T s).hom.app x) at h'
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] using h'


end HodgeAtoms.Stack
