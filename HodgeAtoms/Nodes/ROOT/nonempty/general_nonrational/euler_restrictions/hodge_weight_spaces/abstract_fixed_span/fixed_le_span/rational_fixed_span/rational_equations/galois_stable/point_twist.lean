module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom

import TauCeti.RingTheory.TensorProduct.Free

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Twisting by a field automorphism `σ` of `ℂ` over `ℚ` intertwines the action of complex
points of the Hodge group: for every complex point `g'` there is a complex point `g` with
`g' • (σ ⊗ id) z = (σ ⊗ id) (g • z)` for all `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_stable.point_twist"]
theorem hodgeGroupComplexPointActionHom_galois_twist
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (g' : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X) :
    ∃ g : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X,
      ∀ z : ℂ ⊗[ℚ] H,
        hodgeGroupComplexPointActionHom H D g'
            (TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) z) =
          TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H)
            (hodgeGroupComplexPointActionHom H D g z) := by
  let b := Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)
  let ι := ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).map
    (Subobject.arrow (Offline.hodgeGroup H D).1)).hom
  let points := TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (Module.finrank ℚ H) ℂ
  have act (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X) (x : ℂ ⊗[ℚ] H) :
      (b.repr (hodgeGroupComplexPointActionHom H D p x) : Fin (Module.finrank ℚ H) → ℂ) =
        points (p ≫ ι) • (b.repr x : Fin (Module.finrank ℚ H) → ℂ) := by
    rw [← b.toGL_smul_repr]
    have mat : b.toGL (hodgeGroupComplexPointActionHom H D p) = points (p ≫ ι) := by
      rw [hodgeGroupComplexPointActionHom.eq_def]
      exact b.toGL.apply_symm_apply (points (p ≫ ι))
    rw [mat]
  have twist (x : ℂ ⊗[ℚ] H) (i : Fin (Module.finrank ℚ H)) :
      b.repr (TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) x) i =
        σ (b.repr x i) :=
    Algebra.TensorProduct.basis_repr_rTensor (Module.finBasis ℚ H) σ.toAlgHom x i
  let f := (Spec.map (CommRingCat.ofHom σ.symm.toAlgHom.toRingHom)).asOver
    (Spec (CommRingCat.of ℚ))
  refine ⟨f ≫ g', fun z => ?_⟩
  have pull : points ((f ≫ g') ≫ ι) =
      Matrix.GeneralLinearGroup.map σ.symm.toAlgHom.toRingHom (points (g' ≫ ι)) := by
    refine (congrArg points (Category.assoc f g' ι)).trans ?_
    exact TauCeti.GeneralLinear.schemePointsMulEquiv_mapValue (Module.finrank ℚ H) ℂ
      σ.symm.toAlgHom (g' ≫ ι)
  apply b.repr.injective
  ext i
  rw [twist, congrFun (act g' _) i, congrFun (act (f ≫ g') z) i, pull]
  simp only [Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, map_sum,
    map_mul, twist]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * σ (b.repr z j))
    (σ.apply_symm_apply ((points (g' ≫ ι)).val i j)).symm

end HodgeAtoms
