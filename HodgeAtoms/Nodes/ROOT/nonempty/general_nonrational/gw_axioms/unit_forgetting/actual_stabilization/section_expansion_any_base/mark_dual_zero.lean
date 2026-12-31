module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.pullback_curry_comparison

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical section of the dual of a Cartier ideal vanishes along the divisor. -/
theorem idealDualSection_pullback_zero {X T : Scheme.{u}} (s : T ⟶ X)
    (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier) (hs : J ≤ s.ker) :
    (Scheme.Modules.pullback s).map (idealDualSection J) = 0 := by
  have hz : IsZero (J.comap s).sheaf := by
    rw [(J.le_ker_iff_comap_eq_bot s).mp hs]
    exact Scheme.IdealSheafData.isZero_sheaf_bot
  have hι : (Scheme.Modules.pullback s).map J.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso s).hom = 0 := by
    rw [← J.pullbackSheafHom_sheafι, hz.eq_zero_of_src (J.comap s).sheafι]
    exact comp_zero (C := T.Modules) (f := J.pullbackSheafHom s)
  have : IsIso ((Scheme.Modules.pullback s).ihomComparison J.sheaf) := by
    rw [← hJ.toInvertibleSheaf_obj]
    exact FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison
      ((InvertibleSheaf.toFiniteLocallyFree X).obj hJ.toInvertibleSheaf) s
  have hc := curry_rightUnitor_map_ihomComparison (Scheme.Modules.pullback s) J.sheafι
  rw [Scheme.Modules.pullback_η, Scheme.Modules.pullback_ε, hι, comp_zero] at hc
  rw [idealDualSection_def, ← cancel_mono
    (((Scheme.Modules.pullback s).ihomComparison J.sheaf).app (𝟙_ X.Modules) ≫
      (ihom ((Scheme.Modules.pullback s).obj J.sheaf)).map
        (Scheme.Modules.pullbackObjUnitIso s).hom),
    ← cancel_epi (Scheme.Modules.pullbackObjUnitIso s).inv, hc, zero_comp, comp_zero]
  apply uncurry_injective
  rw [uncurry_curry, Stacks.MonoidalClosed.uncurry_eq_zero]

end HodgeAtoms.Stack
