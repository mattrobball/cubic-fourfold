module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For a projective morphism to a Noetherian scheme, the direct image of a finite-type
quasi-coherent module is quasi-coherent and coherent when its sections over each inverse image
of an affine open are finite over the base sections. Coherence means finite type together with
finite type kernels for all maps from finite free modules specified by finite families of local
sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_coherence_local_descent"]
theorem projective_pushforward_coherence_local_descent
    (S Y : Scheme.{u}) (g : Y ⟶ S) [AlgebraicGeometry.IsNoetherian S]
    [IsGrothendieckProjective g] (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType]
    (hfinite : ∀ (U : S.Opens) (hU : IsAffineOpen U),
      Module.Finite Γ(S, U)
        Γ((Scheme.Modules.pushforward g).obj M, U)) :
    ((Scheme.Modules.pushforward g).obj M).IsQuasicoherent ∧
      (SheafOfModules.IsCoherent ((Scheme.Modules.pushforward g).obj M)) := by
  let N := (Scheme.Modules.pushforward g).obj M
  have hNqc : N.IsQuasicoherent := inferInstance
  have hNfinite : N.IsFiniteType :=
    (AlgebraicGeometry.Scheme.Modules.isFiniteType_iff_finite_sections N).2 hfinite
  refine ⟨hNqc, ?_⟩
  exact (HodgeAtoms.locally_noetherian_qc_module_iff_coherent N).2 ⟨hNqc, hNfinite⟩

end HodgeAtoms
