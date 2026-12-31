module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity.module_fine
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe u

/-- Let `Y` be a Hausdorff, second-countable complex manifold of finite complex dimension, and let
`p` and `r` be arbitrary natural numbers. For every natural number `j` with `1 ≤ j`, the existing
sheaf cohomology group `Sheaf.H((D_p,Ab)^r, j)` of the degree-`r` abelian sheaf of the actual smooth
Dolbeault complex is zero, equivalently a subsingleton. Here `D_p` is the existing
`HodgeAtoms.dolbeaultSheafComplex Y p`; its degree-`r` sheaf has sections
`A^{p,r}(U) = HodgeAtoms.smoothFormsOfTypePQ U p r`, and `(D_p,Ab)^r` is obtained by applying
Mathlib's existing `forget₂ (ModuleCat ℂ) AddCommGrpCat` sheafwise with `sheafCompose`. This asserts
vanishing in every positive cohomological degree, including for every `p` and `r`, without assuming
compactness, projectivity, a metric, or finite-dimensional cohomology. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity"]
theorem HodgeAtoms.dolbeaultSheafComplex_smoothFormAcyclicity
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    [T2Space Y] [SecondCountableTopology Y]
    (p r : ℕ) :
    ∀ j : ℕ, 1 ≤ j → Subsingleton (CategoryTheory.Sheaf.H.{u}
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
          (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})).obj
        ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r)) j) := by
  intro j hj
  letI : TopCat.Sheaf.IsFine ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r) :=
    HodgeAtoms.dolbeaultSheafComplex_smoothFormFine (E := E) Y p r
  letI : TopCat.Sheaf.IsFine ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
      (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})).obj
    ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r)) :=
    TopCat.Sheaf.isFine_sheafCompose (G := forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u}) _
  exact TopCat.Sheaf.IsFine.subsingleton_H_of_pos j (by omega)

end
