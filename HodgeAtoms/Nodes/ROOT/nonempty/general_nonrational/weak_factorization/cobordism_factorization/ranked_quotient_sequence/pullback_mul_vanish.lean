module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.multiplication.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- If a section of `𝒪(m)` on a relative Proj pulls back to zero, then so does its product with
any section of `𝒪(n)`. -/
theorem pullbackSectionsLE_relativeProjTwistingSheafMul_eq_zero
    {X Y : Scheme} (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (m n : ℤ) (W : A.relativeProj.Opens) (V : X.Opens)
    (hV : V ≤ i ⁻¹ᵁ W)
    (s : Γ(A.relativeProjTwistingSheaf m, W)) (t : Γ(A.relativeProjTwistingSheaf n, W))
    (hs : i.pullbackSectionsLE (A.relativeProjTwistingSheaf m) W V hV s = 0) :
    i.pullbackSectionsLE (A.relativeProjTwistingSheaf (m + n)) W V hV
      (A.relativeProjTwistingSheafMul W m n s t) = 0 := by
  have hmul := HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.relativeProjTwistingSheafMultiplication_pureTensor
    ⟨A, (isGradedQuasicoherentAlgebra_iff A).mpr fun _ => inferInstance⟩ m n W s t
  rw [← hmul, ← Scheme.Hom.pullbackSectionsLE_naturality,
    pullbackSectionsLE_tmulRight i (A.relativeProjTwistingSheaf m)
      (A.relativeProjTwistingSheaf n), hs, map_zero, map_zero, map_zero]

end HodgeAtoms
