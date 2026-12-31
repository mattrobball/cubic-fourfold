module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

open TauCeti.AlgebraicGeometry.ProjectiveBundles

theorem projectiveCompletion_conormal_localRank {Z : Scheme.{0}} (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (s : Z ⟶ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    [IsClosedImmersion s]
    (hs : s ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (r : ℕ) (hr : ∀ x, C.dual.rank x = r) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} C.obj r ∧
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0}
      s.conormal.obj r := by
  refine ⟨Stack.isFiniteLocallyFreeOfRank_of_forall_rank_eq C r (fun x =>
    (C.rank_dual_apply x).symm.trans (hr x)), ?_⟩
  let E : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
  let O : InvertibleSheaf Z := ⟨𝟙_ Z.Modules, inferInstance⟩
  let L := (InvertibleSheaf.toFiniteLocallyFree Z).obj O
  have hL : ∀ x, L.rank x = 1 :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L).mp O.property
  have hsum : E.obj ≅ (C.dual ⊞ L).obj :=
    ((Scheme.Modules.isFiniteLocallyFree Z).ι.mapBiprod C.dual L).symm
  have hEr : ∀ x, E.dual.rank x = r + 1 := by
    intro x
    rw [E.rank_dual_apply, FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := E) (F := C.dual ⊞ L) hsum, FiniteLocallyFreeSheaf.rank_biprod_apply, hr, hL]
  let F : FiniteLocallyFreeSheaf.FixedRank Z (r + 1) :=
    ⟨E.dual, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr hEr⟩
  let G := Stack.dualQuasicoherent E
  let p := Scheme.Modules.projectiveBundleπ (G.obj : Z.Modules)
  have hp : SmoothOfRelativeDimension r p := by
    let e := Stack.projectiveBundleIsoRelativeProj G
    let π := ProjectiveBundles.projectiveBundle.projection Z G.obj
    have hπ : SmoothOfRelativeDimension r π :=
      ProjectiveBundles.projectiveBundle.smoothOfRelativeDimension_projection F
    have he : e.hom ≫ π = p := Stack.projectiveBundleIsoRelativeProj_toBase G
    rw [← he]
    simpa only [Nat.zero_add] using
      (AlgebraicGeometry.smoothOfRelativeDimension_comp 0 r e.hom π (hg := hπ))
  have hs' : SmoothOfRelativeDimension 0 (s ≫ p) := by
    rw [show s ≫ p = 𝟙 Z from hs]; infer_instance
  exact Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (closedImmersionConormalBridge s)
    (Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension s p r 0)

end HodgeAtoms
