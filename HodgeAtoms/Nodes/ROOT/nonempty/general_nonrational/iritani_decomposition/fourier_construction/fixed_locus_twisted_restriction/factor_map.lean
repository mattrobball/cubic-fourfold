module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- The source of a complex stable map is reduced, so containment of its image in the closed target gives a scheme map to that target. -/
theorem bigJFixed_factor_map (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    [IsClosedImmersion i.left] {n : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) n)
    (h : Set.range (G.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i.left) :
    ∃ g : G.of.obj.curve.total ⟶ F.scheme,
      g ≫ i.left = G.of.obj.map ≫ pullback.fst _ _ := by
  have : IsReduced G.of.obj.curve.total := isReduced_of_prestableFamily_field ℂ G.of.obj.curve.toBase
  have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset i.left
    (G.of.obj.map ≫ pullback.fst _ _) h
  exact ⟨_, IsClosedImmersion.lift_fac _ _ hk⟩

end HodgeAtoms
