module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.of_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Pretriangulated TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The cone of a map from a finite locally free sheaf in degree zero to a complex of finite locally free
sheaves in degrees minus one and zero is again such a complex. -/
theorem verticalFamilyResolution {M : StackInGroupoids.{0}}
    {R : CochainComplex (DifferentialStackModules M) ℤ}
    (hge : R.IsStrictlyGE (-1)) (hle : R.IsStrictlyLE 0)
    (h₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R.X (-1)))
    (h₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R.X 0))
    {V : DifferentialStackModules M}
    (hV : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) V)
    {E : DerivedCategory (DifferentialStackModules M)}
    {k : (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V ⟶
      DerivedCategory.Q.obj R}
    {u : DerivedCategory.Q.obj R ⟶ E}
    {w : E ⟶ ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk k u w ∈ distTriang _) :
    ∃ (R₀ : CochainComplex (DifferentialStackModules M) ℤ) (_ : R₀.IsStrictlyGE (-1))
      (_ : R₀.IsStrictlyLE 0)
      (_ : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R₀.X i)),
      Nonempty (DerivedCategory.Q.obj R₀ ≅ E) := by
  obtain ⟨T, θ, f, g, zero, tge, tle, -, h0, hs⟩ :=
    HodgeAtoms.exists_twoTerm_of_triangle hge hle (Iso.refl _) k u w ht
  refine ⟨T, tge, tle, ?_, ⟨θ⟩⟩
  rintro i (rfl | rfl)
  · exact isFiniteLocallyFree_of_shortExact_site.{1, 1, 1}
      (R := structureSheafCommRing M.toSchPseudofunctor) _ hs h₁ hV
  · exact (SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))).prop_of_iso (asIso (f.f 0)) h₀

end HodgeAtoms.Stack
