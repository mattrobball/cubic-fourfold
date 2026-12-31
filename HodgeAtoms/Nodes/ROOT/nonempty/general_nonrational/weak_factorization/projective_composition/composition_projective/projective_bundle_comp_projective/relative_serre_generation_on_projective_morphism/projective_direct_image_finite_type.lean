module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_affine_base_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_coherence_local_descent

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- If `g : Y ⟶ S` is projective with Noetherian target and `M` is a finite-type
quasi-coherent `𝒪_Y`-module, then its direct image is a coherent `𝒪_S`-module. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type"]
theorem projective_direct_image_finite_type
    (S Y : Scheme.{u}) (g : Y ⟶ S) [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsGrothendieckProjective g]
    (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    (SheafOfModules.IsCoherent ((Scheme.Modules.pushforward g).obj M)) := by
  have hfinite :=
    HodgeAtoms.projective_pushforward_affine_base_finiteness S Y g M
  have hcoh :=
    HodgeAtoms.projective_pushforward_coherence_local_descent S Y g M hfinite
  exact hcoh.2

end HodgeAtoms
