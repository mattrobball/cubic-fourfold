module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_normal_model
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_rees
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme)

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The double deformation of an integral affine chart is an integral
finite type scheme with a finite normal model and two rational units. -/
theorem regularSpecialization_reesModel (K : Type) [Field K] {R : Type} [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (I J : Ideal R) :
    let B := doubleExtRees I J
    let X := Spec (.of B)
    let p := Spec.map (CommRingCat.ofHom ((algebraMap R B).comp (algebraMap K R)))
    LocallyOfFiniteType p ∧ IsNoetherian X ∧
    ∃ (hX : AlgebraicGeometry.IsIntegral X),
      letI := hX
      ∃ a b : X.functionFieldˣ,
        a.val = X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv (u I J)) ∧
        b.val = X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv (v I J)) ∧
        ∃ (Y : Scheme.{0}) (n : Y ⟶ X), AlgebraicGeometry.IsIntegral Y ∧ IsNormalScheme Y ∧
          IsFinite n ∧ IsDominant n ∧ Stacks.AlgebraicGeometry.IsBirational n ∧
          ∀ U : X.Opens, (U : Set X).Nonempty → IsNormalScheme U →
            Dense (n ⁻¹ᵁ U : Set Y) ∧ IsIso (n ∣_ U) := by
  intro B X p
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have ft := doubleExtRees.finiteType I J
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have dom : IsDomain B := inferInstanceAs (IsDomain ↥(doubleExtRees I J))
  have int : AlgebraicGeometry.IsIntegral X := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of B)))
  have hp : LocallyOfFiniteType p := by
    apply (LocallyOfFiniteType.SpecMap_iff _).mpr
    exact (RingHom.finiteType_algebraMap.mpr ft).comp
      (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType K R)))
  have hu : u I J ≠ 0 := by
    intro he
    have h := congrArg (fun x : B => x.val.coeff (-1, 0)) he
    simp [AddMonoidAlgebra.coeff_single] at h
  have hv : v I J ≠ 0 := by
    intro he
    have h := congrArg (fun x : B => x.val.coeff (0, -1)) he
    simp [AddMonoidAlgebra.coeff_single] at h
  have hn (r : B) (hr : r ≠ 0) :
      X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv r) ≠ 0 := by
    rw [TauCeti.germToFunctionField_ΓSpecIso_inv B]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B (Spec (.of B)).functionField)).mpr hr
  exact ⟨hp, inferInstanceAs (IsNoetherian (Spec (.of B))), int,
    Units.mk0 _ (hn _ hu), Units.mk0 _ (hn _ hv), rfl, rfl, regularSpecialization_normalModel p⟩

end HodgeAtoms.Stack
