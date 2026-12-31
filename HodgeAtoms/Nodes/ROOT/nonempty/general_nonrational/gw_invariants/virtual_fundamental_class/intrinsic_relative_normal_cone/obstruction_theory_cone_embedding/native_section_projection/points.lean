module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩

/-- The components of a comparison point given by a record. -/
theorem comparisonPoint_components {D E : Type*} [Category* D] [Category* E]
    {pr act : D ⥤ E} {i o : E} {U : ScalarActionComparisonAt pr act i o} {w : D}
    {p : i ≅ pr.obj w} {m : o ≅ act.obj w} (h : U = ⟨w, p, m⟩) :
    U.point = w ∧ HEq U.projection p := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

/-- The second projection of the image of a point under the map of action domains is the image of
its second projection. -/
theorem actionDomainMap_obj_snd {Base : Scheme.{0}}
    {Y N V : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y} {πV : StackInGroupoids.Hom V Y}
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) (σ : φ ≫ πV ≅ πN)
    (x : (actionDomain Y N πN p).CoGrothendieck) :
    let l := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p
    (map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} l πV)).obj
      ((map (HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ)).obj x) =
    (map φ).obj ((map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} l πN)).obj x) := rfl

/-- The second projection of a scalar section point is the original point. -/
theorem sectionPoint_snd {Base : Scheme.{0}}
    {Y N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    (πN : StackInGroupoids.Hom N Y) (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(N, T)) :
    (map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)).obj
      ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
        ((scalarSectionOnTest πN p T s).obj z)) =
      (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj z :=
  congrArg (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj
    (scalarSectionOnTest_obj_snd πN p T s z)

end HodgeAtoms.Stack
