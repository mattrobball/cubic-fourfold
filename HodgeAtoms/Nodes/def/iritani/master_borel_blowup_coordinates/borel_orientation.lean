module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Orientation

public noncomputable section

open CategoryTheory Bundle Filter
open scoped Topology

namespace HodgeAtoms

instance (s : ℕ) : VectorBundle ℝ ℂ (weightOneLineBundle s).Fiber :=
  VectorBundleCore.vectorBundleRestrictScalars ℝ (weightOneLineBundle s)

/-- The complex orientation of the weight-one line bundle over complex projective
space, as a real vector bundle orientation. -/
noncomputable def weightOneOrientation (s : ℕ) :
    TauCeti.VectorBundleOrientation ℂ (weightOneLineBundle s).Fiber (Fin 2) := by
  letI : ∀ b, Module ℝ ((weightOneLineBundle s).Fiber b) :=
    fun b => inferInstanceAs (Module ℝ ℂ)
  letI : ∀ b, FiniteDimensional ℂ ((weightOneLineBundle s).Fiber b) :=
    fun b => inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hfinrank : ∀ b : TauCeti.ComplexProjectiveSpace s,
      Module.finrank ℂ ((weightOneLineBundle s).Fiber b) = 1 :=
    fun b => Module.finrank_self ℂ
  have key : ∀ (b x : TauCeti.ComplexProjectiveSpace s)
      (hx : x ∈ (trivializationAt ℂ (weightOneLineBundle s).Fiber b).baseSet),
      (trivializationAt ℂ (weightOneLineBundle s).Fiber b).mapOrientation (Fin 2) hx
        (Orientation.reindex ℝ ((weightOneLineBundle s).Fiber x)
          (finCongr (by rw [hfinrank x])) (TauCeti.complexOrientation _)) =
        Orientation.reindex ℝ ℂ (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2))
          (TauCeti.complexOrientation ℂ) := by
    intro b x hx
    rw [Bundle.Trivialization.mapOrientation_apply, Orientation.map_reindex]
    rw [show (trivializationAt ℂ (weightOneLineBundle s).Fiber b).linearEquivAt ℝ x hx =
        ((trivializationAt ℂ (weightOneLineBundle s).Fiber b).linearEquivAt ℂ x hx).restrictScalars ℝ from
      rfl]
    rw [LinearEquiv.map_complexOrientation, ← Orientation.reindex_trans]
    congr 1
  exact TauCeti.VectorBundleOrientation.ofEventually (ι := Fin 2) (by simp [Complex.finrank_real_complex])
    (fun b => Orientation.reindex ℝ ((weightOneLineBundle s).Fiber b)
      (finCongr (by rw [hfinrank b])) (TauCeti.complexOrientation _))
    (fun b => trivializationAt ℂ (weightOneLineBundle s).Fiber b)
    (fun b => FiberBundle.mem_baseSet_trivializationAt' b)
    (fun b => Filter.Eventually.of_forall fun x hx => by
      rw [key b x hx, key b b (FiberBundle.mem_baseSet_trivializationAt' b)])

end HodgeAtoms
