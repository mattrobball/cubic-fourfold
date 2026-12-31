module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- The finite biproduct of the ordered residue-difference components of a scheme morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference"]
noncomputable def branchDifference {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} [Finite ι] (q : ι → Y) (x : ι → Fin 2 → X)
    (hx : ∀ i j, f (x i j) = q i)
    (hbij : ∀ i j, Function.Bijective
      (((Y.residueFieldCongr (hx i j)).inv ≫ f.residueFieldMap (x i j)).hom))
    [HasBiproduct (fun i => Y.skyscraperResidueField (q i))] :
    (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      ⨁ fun i => Y.skyscraperResidueField (q i) :=
  biproduct.lift fun i =>
    nodalNormalizationBranchDifferenceComponent X Y f (q i) (x i 0) (x i 1)
      (hx i 0) (hx i 1) (hbij i 0) (hbij i 1)

end HodgeAtoms
