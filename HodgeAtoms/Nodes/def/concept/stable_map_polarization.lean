module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The line `ω_{C/S}(x₁ + ⋯ + xₙ) ⊗ f^*(H^{⊗3})` on a pointed prestable family. -/
@[blueprint "def.concept.stable_map_polarization"]
noncomputable def stableMapPolarization
    {S Y : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    (f : P.total ⟶ Y) (H : InvertibleSheaf Y) : InvertibleSheaf P.total :=
  let ω := (schemeNodalDualizingDescent (𝟙 S) P.toBase P.toBase
    (Category.comp_id P.toBase)).1
  let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
  let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
  InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I))
    ((InvertibleSheaf.pullback f).obj H₃)

end HodgeAtoms
