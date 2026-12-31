module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

/-- The identification of the fibre `κ(x) ⊗ M_x` with the global sections of the pullback of
`M` to `Spec κ(x)` is natural in the quasi-coherent module `M`. -/
@[blueprint "residue_fibre_identification_natural"]
theorem residueFieldPullbackSectionsEquiv_lTensor_stalkₗ {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) (x : X)
    (u : X.residueField x ⊗[X.presheaf.stalk x] M.presheaf.stalk x) :
    Scheme.Modules.residueFieldPullbackSectionsEquiv x N
        ((φ.stalkₗ x).lTensor (X.residueField x) u) =
      ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ).app ⊤
        (Scheme.Modules.residueFieldPullbackSectionsEquiv x M u) := by
  induction u using TensorProduct.inductionOn with
  | tmul c m₀ =>
      obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m₀
      rw [← hs, LinearMap.lTensor_tmul, Scheme.Modules.Hom.stalkₗ_germ,
        Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ,
        Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ]
      -- The `κ(x)`-action on sections over `Spec κ(x)` is the action of the corresponding
      -- global function, at the top open.
      have hsmul {P : (Spec (X.residueField x)).Modules} (a : X.residueField x)
          (t : Γ(P, ⊤)) :
          a • t = ((Scheme.ΓSpecIso (X.residueField x)).inv a) • t := by
        have hmap : (Spec (X.residueField x)).presheaf.map
              (⊤ : (Spec (X.residueField x)).Opens).leTop.op
              ((Scheme.ΓSpecIso (X.residueField x)).inv a) =
            (Scheme.ΓSpecIso (X.residueField x)).inv a := by
          have h1 : (⊤ : (Spec (X.residueField x)).Opens).leTop.op =
              𝟙 (Opposite.op ⊤) := Subsingleton.elim _ _
          rw [h1]
          simp
        rw [Scheme.Modules.smul_Spec_def, hmap]
      rw [hsmul c, hsmul c, Scheme.Modules.Hom.app_smul,
        Scheme.Hom.pullbackSectionsLE_naturality, ← hsmul c]
  | add y z hy hz =>
      simp only [map_add, hy, hz]

end HodgeAtoms
