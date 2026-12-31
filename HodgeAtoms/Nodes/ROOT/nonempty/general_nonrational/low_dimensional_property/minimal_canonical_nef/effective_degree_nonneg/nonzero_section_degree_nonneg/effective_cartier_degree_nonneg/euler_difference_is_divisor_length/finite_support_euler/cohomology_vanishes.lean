module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes"]
theorem cohomology_vanishes
    {X Z : Scheme.{u}} [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Z.Modules) [G.IsQuasicoherent]
    [hExt : HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)] :
    (∃ e : ((SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((Scheme.Modules.pushforward i).obj G)).H 0 ≃+ ↑(Γ(G, ⊤)),
      e = (Sheaf.H.equiv₀
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj
            ((Scheme.Modules.pushforward i).obj G)) isTerminalTop).trans
        ((G.val.presheaf.mapIso
          (eqToIso (congrArg op (TopologicalSpace.Opens.map_top i.base)))).addCommGroupIsoToAddEquiv)) ∧
      ∀ j : ℕ, 1 ≤ j →
        Subsingleton
          (((SheafOfModules.toSheaf X.ringCatSheaf).obj
            ((Scheme.Modules.pushforward i).obj G)).H j) := by
  refine ⟨?_, ?_⟩
  · -- degree zero: canonical identification with Γ(Z, G), as in `pushforward_sections`
    exact ⟨_, rfl⟩
  · -- higher degrees: transport the vanishing on Z through the closed immersion
    intro j hj
    exact positive_degree_vanishes (X := X) (Z := Z) i G j hj

end HodgeAtoms
