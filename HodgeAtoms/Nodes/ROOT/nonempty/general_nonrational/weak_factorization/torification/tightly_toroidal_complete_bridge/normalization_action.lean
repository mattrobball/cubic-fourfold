module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Functorial
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Normalization commutes with smooth base change twice along the same morphism: given
two cartesian squares over `f` with smooth bottom arrows `w₁, w₂`, and cartesian squares
of `wᵢ` over `πP`, the normalization maps give cartesian squares over `πP` for both
bottom arrows. -/
theorem isPullback_normalizationMap_comp_of_smooth_paste
    {T P Z₀ W W₀ TW : Scheme}
    (f : T ⟶ P) [QuasiCompact f] [QuasiSeparated f]
    (πP : P ⟶ Z₀)
    (w₁ w₂ : W ⟶ P) [Smooth w₁] [Smooth w₂]
    (v : W ⟶ W₀) (u₁ u₂ : W₀ ⟶ Z₀)
    {a₁ a₂ : TW ⟶ T} {p : TW ⟶ W} [QuasiCompact p] [QuasiSeparated p]
    (sq₁ : IsPullback a₁ p f w₁) (sq₂ : IsPullback a₂ p f w₂)
    (hsq₁ : IsPullback w₁ v πP u₁) (hsq₂ : IsPullback w₂ v πP u₂) :
    IsPullback (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap f p a₁ w₁ sq₁.w)
        (p.fromNormalization ≫ v) (f.fromNormalization ≫ πP) u₁ ∧
      IsPullback (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap f p a₂ w₂ sq₂.w)
        (p.fromNormalization ≫ v) (f.fromNormalization ≫ πP) u₂ :=
  ⟨IsPullback.paste_vert
      (Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth f w₁ sq₁) hsq₁,
    IsPullback.paste_vert
      (Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth f w₂ sq₂) hsq₂⟩

end HodgeAtoms
