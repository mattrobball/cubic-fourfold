module

public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
import all HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.def.stack_layer.edidin_graham_descended_obstruction_theory
public import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The degree-`a` component of the equivariant virtual fundamental class is the
reindexed Behrend–Fantechi class of the stage. -/
theorem tequivariantVirtualFundamentalClass_val {K : Type} [Field K]
    {t : ℕ} {Q : StackOver (Spec (CommRingCat.of K))}
    {q : StackOver.Hom Q
      (quotientStackOver
        (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
    {i d : ℤ} {r₁ r₀ : ℕ} {D : EdidinGrahamRelativeMixedSpaces q}
    {h : EdidinGrahamChowComparisons q i d}
    (degree : i = 0 + (r₀ : ℤ) - r₁)
    (F : EdidinGrahamCompatibleObstructionTheories D h 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F)
    (a : EdidinGrahamStablePair (K := K) t i d) :
    (tequivariantVirtualFundamentalClass degree F H).val a =
      rationalChowReindex (X := (a.mixed q).X) (by omega)
        (behrendFantechiVirtualClass (h.mixedDM a) (F.stageBase a) (F.diagram.stage a)
          (F.stage a) (H.stage a)) := by
  rfl

end HodgeAtoms.Stack
