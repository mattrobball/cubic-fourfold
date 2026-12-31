module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Taking sections over an open `U` identifies the sections of a binary biproduct with the
product of the section modules, and this identification is compatible with `biprod.lift` on
morphism components. -/
theorem biprodLiftSections {X : Scheme.{u}} (U : X.Opens) (M N : X.Modules) :
    ∃ e : Γ(M ⊞ N, U) ≃ₗ[Γ(X, U)] (Γ(M, U) × Γ(N, U)),
      ∀ (A : X.Modules) (f : A ⟶ M) (g : A ⟶ N) (s : Γ(A, U)),
        e ((biprod.lift f g).app U s) = (f.app U s, g.app U s) := by
  let F := Scheme.Modules.sectionsFunctor U
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  refine ⟨(F.mapBiprod M N ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv, ?_⟩
  intro A f g s
  have h : F.map (biprod.lift f g) ≫ (F.mapBiprod M N).hom ≫
        (ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom ((F.map f).hom.prod (F.map g).hom) := by
    rw [← Category.assoc, biprod.map_lift_mapBiprod,
      ModuleCat.biprod_lift_comp_biprodIsoProd_hom]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) s

end HodgeAtoms.Stack
