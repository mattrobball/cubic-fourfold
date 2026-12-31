module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) 
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardBaseIso_hom (w : W.toSchPseudofunctor.CoGrothendieck) :
    (chartForwardBaseIso q n E u o hn w).hom =
      (eqToIso hn).hom.app ((map q).obj w) ≫
        E.map ((ι X.toSchPseudofunctor w.base).map (onTest(o,w.base) w.fiber)) := by
  rw [← totalModificationComponent_hom o w]
  rfl

end HodgeAtoms.Stack.CotangentLocal
