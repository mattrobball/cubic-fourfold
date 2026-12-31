module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.scaled_extension

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Any morphism from a proper integral scheme over an algebraically closed field `k`
to an affine scheme takes the same value on all `k`-rational points. -/
theorem proper_integral_hom_to_affine_const {k : Type u} [Field k] [IsAlgClosed k]
    {X W : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsAffine W]
    (sX : X ⟶ Spec (.of k)) [IsProper sX] (g : X ⟶ W)
    (y₁ y₂ : Spec (.of k) ⟶ X) (hy₁ : y₁ ≫ sX = 𝟙 _) (hy₂ : y₂ ≫ sX = 𝟙 _) :
    y₁ ≫ g = y₂ ≫ g := by
  have : IsDomain Γ(X, ⊤) :=
    Stacks.AlgebraicGeometry.UnitsNormalProper.isDomain_globalSections (X := X)
  let _ : Algebra k Γ(X, ⊤) :=
    (((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop).hom : k →+* Γ(X, ⊤)).toAlgebra
  have : Algebra.IsIntegral k Γ(X, ⊤) :=
    ⟨Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap sX⟩
  have hbij : Function.Bijective (((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop).hom) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))
  have happ : y₁.appTop = y₂.appTop := by
    ext a
    obtain ⟨c, rfl⟩ := hbij.2 a
    have h1 : sX.appTop ≫ y₁.appTop = 𝟙 _ := by
      have := congrArg Scheme.Hom.appTop hy₁
      simpa using this
    have h2 : sX.appTop ≫ y₂.appTop = 𝟙 _ := by
      have := congrArg Scheme.Hom.appTop hy₂
      simpa using this
    change (sX.appTop ≫ y₁.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
      (sX.appTop ≫ y₂.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
    rw [h1, h2]
  rw [eq_specMap_comp_isoSpec_inv (y₁ ≫ g), eq_specMap_comp_isoSpec_inv (y₂ ≫ g)]
  simp only [Scheme.Hom.comp_appTop, happ]

end HodgeAtoms
