module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The residue field at a closed point of a scheme locally of finite type over an
algebraically closed field is isomorphic to the base field, compatibly with the base
algebra structure. -/
@[blueprint "closed_point_residue_field_equiv_base_compat"]
theorem closed_point_residue_field_equiv_base_compat
    {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    [X.Over (Spec (CommRingCat.of K))]
    [AlgebraicGeometry.LocallyOfFiniteType (X ↘ Spec (CommRingCat.of K))]
    {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ r : IsLocalRing.ResidueField (X.presheaf.stalk x) ≃+* K,
      ∀ c : K, r (IsLocalRing.residue (X.presheaf.stalk x)
        (algebraMap K (X.presheaf.stalk x) c)) = c := by
  let φ : K →+* X.residueField x :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (X ↘ Spec (CommRingCat.of K)).appTop ≫ X.Γevaluation x).hom
  letI : Algebra K (X.residueField x) := φ.toAlgebra
  have hbij : Function.Bijective (algebraMap K (X.residueField x)) :=
    Stacks.AlgebraicGeometry.bijective_algebraMap_residueField_of_isClosed
      (X ↘ Spec (CommRingCat.of K)) x hx
  let e : K ≃ₐ[K] X.residueField x := AlgEquiv.ofBijective (Algebra.ofId K _) hbij
  refine ⟨e.toRingEquiv.symm, fun c => ?_⟩
  have hres :
      IsLocalRing.residue (X.presheaf.stalk x) (algebraMap K (X.presheaf.stalk x) c) =
        φ c := by
    change X.residue x (Scheme.baseRingToStalk K X x c) = φ c
    rw [Scheme.residue_baseRingToStalk]
    change X.Γevaluation x (Scheme.Modules.baseRingToGlobalSections K X c) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (X ↘ Spec (CommRingCat.of K)).appTop ≫ X.Γevaluation x).hom c
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  rw [hres]
  change e.symm (φ c) = c
  rw [AlgEquiv.symm_apply_eq]
  exact e.commutes c

end HodgeAtoms
