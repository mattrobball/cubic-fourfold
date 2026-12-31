module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian

import TauCeti.AlgebraicGeometry.Cohomology.Affine

public section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes.affine_quasicoherent_vanishing"]
theorem HodgeAtoms.affine_quasicoherent_vanishing
    {Z : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine Z]
    (G : Z.Modules) [G.IsQuasicoherent]
    [CategoryTheory.HasExt
      (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat)] :
    ∀ j : ℕ, 1 ≤ j →
      Subsingleton
        (CategoryTheory.Sheaf.H
          ((SheafOfModules.toSheaf Z.ringCatSheaf).obj G) j) := by
  intro j hj
  rcases j with (_ | j)
  · simp at hj
  ·
    have hlow : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G (j + 1)) :=
      AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_isAffine G j
    let e : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G (j + 1) ≃
        CategoryTheory.Sheaf.H
          ((SheafOfModules.toSheaf Z.ringCatSheaf).obj G) (j + 1) :=
      CategoryTheory.Abelian.Ext.chgUniv
    refine ⟨?_⟩
    intro x y
    exact e.symm.injective (hlow.elim _ _)

end
