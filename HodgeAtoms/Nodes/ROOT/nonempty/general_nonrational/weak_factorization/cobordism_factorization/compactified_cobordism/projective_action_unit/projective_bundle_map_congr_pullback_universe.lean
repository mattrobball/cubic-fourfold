module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Precomposing the module map with transport along an equal base morphism does
not change the projective-bundle map, at the universe of the schemes. -/
@[blueprint "projective_bundle_map_congr_pullback_universe"]
theorem projectiveBundleMap_congr_pullback_universe
    {X Y : Scheme.{u}} {f g : Y ⟶ X} (hfg : g = f)
    {E : X.Modules} {F : Y.Modules}
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj E ⟶ F)
    [Epi φ] [Epi ψ]
    (hφ : (Scheme.Modules.pullbackCongr hfg).hom.app E ≫ φ = ψ) :
    Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap g E F ψ := by
  cases hfg
  simp [Scheme.Modules.pullbackCongr] at hφ
  subst ψ
  rfl

end HodgeAtoms
