module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The weight-one associated line bundle is glued with the quotient coordinates z/v_j.
Thus the change j → k is multiplication by v_j/v_k. This constructs O(1), the dual
of the tautological line, on TC's projective space. Reference: Hatcher, Vector Bundles
and K-Theory, §1.1 (associated bundles) and §3.1 (Chern classes). -/

/-- The specified homogeneous-ratio gluing is holomorphic. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_holomorphic"]
theorem weightOneLineBundle_holomorphic (n : ℕ) :
    (weightOneLineBundle n).IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := by
  refine ⟨?_⟩
  intro j k
  have hcoord : ContDiff ℂ ω
      (fun z : Fin n → ℂ => Fin.insertNth (α := fun _ ↦ ℂ) k 1 z j) := by
    induction j using k.succAboveCases with
    | x =>
        simpa using (contDiff_const :
          ContDiff ℂ ω (fun _ : Fin n → ℂ => (1 : ℂ)))
    | p j =>
        simpa using (contDiff_apply ℂ (fun _ : Fin n => ℂ) j :
          ContDiff ℂ ω (fun z : Fin n → ℂ => z j))
  have hratio_insert :
      ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
        (fun p : TauCeti.ComplexProjectiveSpace n =>
          Fin.insertNth (α := fun _ ↦ ℂ) k 1
            (TauCeti.ComplexProjectiveSpace.affineChart k p) j)
        (TauCeti.ComplexProjectiveSpace.affineOpen k) := by
    exact hcoord.contMDiff.comp_contMDiffOn
      (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ω)
  have hratio :
      ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
        (TauCeti.ComplexProjectiveSpace.ratio k j)
        (TauCeti.ComplexProjectiveSpace.affineOpen k) := by
    refine hratio_insert.congr ?_
    intro p hp
    exact (TauCeti.ComplexProjectiveSpace.insertNth_affineChart k hp j).symm
  have hscalar : ContDiff ℂ ω
      (fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ) := by
    exact contDiff_id.smul contDiff_const
  change ContMDiffOn 𝓘(ℂ, Fin n → ℂ)
    𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
    (fun p => (fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ)
      (TauCeti.ComplexProjectiveSpace.ratio k j p))
    (TauCeti.ComplexProjectiveSpace.affineOpen j ∩
      TauCeti.ComplexProjectiveSpace.affineOpen k)
  exact hscalar.contMDiff.comp_contMDiffOn
    (hratio.mono Set.inter_subset_right)

end HodgeAtoms
