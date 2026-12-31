module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes.closed_immersion_higher_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes.affine_quasicoherent_vanishing

public section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes"]
theorem HodgeAtoms.positive_degree_vanishes
    {X Z : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine Z]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (G : Z.Modules) [G.IsQuasicoherent]
    [CategoryTheory.HasExt
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]
    (j : ℕ) (hj : 1 ≤ j) :
    Subsingleton
      (CategoryTheory.Sheaf.H
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)) j) := by
  have hvan : Subsingleton
      (CategoryTheory.Sheaf.H
        ((SheafOfModules.toSheaf Z.ringCatSheaf).obj G) j) :=
    HodgeAtoms.affine_quasicoherent_vanishing G j hj
  obtain ⟨e⟩ := HodgeAtoms.closed_immersion_higher_cohomology i G j hj
  let eX : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)) j ≃
      CategoryTheory.Sheaf.H.{u_1}
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)) j :=
    CategoryTheory.Abelian.Ext.chgUniv
  let total := e.toEquiv.trans eX
  constructor
  intro a b
  apply total.symm.injective
  exact hvan.elim _ _
