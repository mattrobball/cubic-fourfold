module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

public noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A spanning family of global sections on an affine scheme still spans after
pullback to any affine scheme. -/
theorem affine_pullback_span_of_span {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent] {I : Type u} (s : I → Γ(M, ⊤))
    (hs : Submodule.span Γ(X, ⊤) (Set.range s) = ⊤) :
    Submodule.span Γ(Y, ⊤) (Set.range fun i =>
      (show Γ((Scheme.Modules.pullback g).obj M, ⊤) from g.pullbackSections M ⊤ (s i))) = ⊤ := by
  have h : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let _ : Algebra Γ(X, ⊤) Γ(Y, ⊤) := (g.appLE ⊤ ⊤ h).hom.toAlgebra
  let _ : Module Γ(X, ⊤) Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(X, ⊤) Γ(Y, ⊤))
  have : IsScalarTower Γ(X, ⊤) Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let φ : Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
    { toFun := fun x => g.pullbackSectionsLE M ⊤ ⊤ h x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a b => (g.pullbackSectionsLE M ⊤ ⊤ h).map_smulₛₗ a b }
  have hφ := (g.isBaseChange_pullbackSectionsLE M (isAffineOpen_top X)
    (isAffineOpen_top Y) h (fun _ => rfl) φ (fun _ => rfl)).span_range_eq_top
  let P : Submodule Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, ⊤) := Submodule.span Γ(Y, ⊤) (Set.range fun i =>
      (show Γ((Scheme.Modules.pullback g).obj M, ⊤) from g.pullbackSections M ⊤ (s i)))
  have hle : Submodule.span Γ(X, ⊤) (Set.range s) ≤ (P.restrictScalars Γ(X, ⊤)).comap φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change g.pullbackSectionsLE M ⊤ ⊤ h (s i) ∈ P
    erw [Scheme.Hom.pullbackSectionsLE_self]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [hs] at hle
  refine top_unique (le_trans hφ.ge ?_)
  exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hle (show x ∈ ⊤ from trivial))

end HodgeAtoms
