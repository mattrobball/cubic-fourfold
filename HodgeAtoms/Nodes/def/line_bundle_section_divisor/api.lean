module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.OfflineLineSectionDivisor

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor in
/-- The Weil divisor of a nonzero section maps to the class of its invertible sheaf. -/
@[blueprint "section_divisor_picard_class"]
theorem lineBundleSectionDivisor_picard_class
    {d : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension d X.hom]
    [ConnectedSpace X.left] [AlgebraicGeometry.IsNoetherian X.left] [AlgebraicGeometry.IsIntegral X.left]
    [∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilToLineBundleClassHom X.left
        (lineBundleSectionDivisor (d := d) L.obj s hs) =
      Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by
  obtain ⟨D, hD, hClass⟩ := lineBundleSectionDivisor_cartier_picard_lift (d := d) L s hs
  rw [← hD, weilToLineBundleClassHom_toWeilDivisor, hClass]

end HodgeAtoms.OfflineLineSectionDivisor

end
