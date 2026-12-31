module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_chartwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_section_formula

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Projective-bundle maps compose as the module maps compose, up to the native
pullback-composition isomorphism. -/
@[blueprint "projective_bundle_map_comp_pullback"]
theorem projectiveBundleMap_comp_pullback
    {X Y Z : Scheme} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    [Epi φ] [Epi ψ]
    [Epi ((Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ)] :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ) := by
  classical
  exact projectiveBundleMap_comp_pullback_chartwise g f E F H φ ψ
    (projectiveBundleMap_comp_pullback_section_formula g f E F H φ ψ)

end HodgeAtoms
