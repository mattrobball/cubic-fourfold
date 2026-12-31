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
/-- Semilinear maps out of sections on an affine scheme extend along pullback
to an affine scheme. The target can carry scalars via a further ring map. -/
theorem affine_pullback_lift {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    {A : Type*} [CommRing A] (σ : Γ(Y, ⊤) →+* A) {Q : Type*} [AddCommGroup Q] [Module A Q]
    (f : Γ(M, ⊤) → Q) (hf : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (a : Γ(X, ⊤)) x, f (a • x) = σ (g.appTop a) • f x) :
    ∃ l : Γ((Scheme.Modules.pullback g).obj M, ⊤) → Q,
      (∀ x y, l (x + y) = l x + l y) ∧
      (∀ (a : Γ(Y, ⊤)) x, l (a • x) = σ a • l x) ∧
      ∀ x, l (g.pullbackSections M ⊤ x) = f x := by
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
  have hφ := g.isBaseChange_pullbackSectionsLE M (isAffineOpen_top X)
    (isAffineOpen_top Y) h (fun _ => rfl) φ (fun _ => rfl)
  let _ : Module Γ(Y, ⊤) Q := Module.compHom Q σ
  let _ : Module Γ(X, ⊤) Q := Module.compHom Q (algebraMap Γ(X, ⊤) Γ(Y, ⊤))
  have : IsScalarTower Γ(X, ⊤) Γ(Y, ⊤) Q := IsScalarTower.of_compHom _ _ _
  let F : Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Q :=
    { toFun := f
      map_add' := hf
      map_smul' := fun a x => by
        change f (a • x) = σ (g.appLE ⊤ ⊤ h a) • f x
        have hg : g.appLE ⊤ ⊤ h = g.appTop := g.appLE_eq_app
        rw [hg, hs] }
  refine ⟨hφ.lift F, map_add _, fun a x => (hφ.lift F).map_smul a x, fun x => ?_⟩
  have he := hφ.lift_eq F x
  change hφ.lift F (g.pullbackSectionsLE M ⊤ ⊤ h x) = f x at he
  erw [Scheme.Hom.pullbackSectionsLE_self] at he
  exact he

end HodgeAtoms
