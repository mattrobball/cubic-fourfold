module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
public import HodgeAtoms.Nodes.Concepts.equivariant_descendant_product
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import Mathlib.RingTheory.PicardGroup

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The equivariant descendant insertion is the ordered product of marking
evaluations and powers of the first Chern classes of the descended lines. -/
@[blueprint "stable_map_descendant_insertion"]
def stableMapDescendantInsertion (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (insertion : Fin n → equivariantOperationalChowRing (schemeActionEquivariantChowStack T Y.over ρ))
    (a : Fin n → ℕ) :
    let M := stableMapEquivariantChowStack Y T hT n β ρ
    (∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))) M.stack M.action).X //
      IsStableMapQuotientMarkedLine Y T hT n β ρ i L}) → equivariantOperationalChowRing M := by
  intro M lines
  exact equivariantDescendantProduct M (schemeActionEquivariantChowStack T Y.over ρ)
    (stableMapChowEvaluation Y T hT n β ρ) (fun i => (lines i).val) insertion a

end HodgeAtoms.Stack
