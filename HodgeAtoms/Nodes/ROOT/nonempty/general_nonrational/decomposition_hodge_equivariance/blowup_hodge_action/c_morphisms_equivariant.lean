module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_tensor_equivariance
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.CategoryTheory.Shift.OrbitCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra Classical
open scoped TensorProduct DirectSum
open HodgeAtoms.OrbitTate HodgeAtoms.Offline

universe u

namespace HodgeAtoms





/-- Hodge morphisms up to Tate twist commute with the Hodge group. Let `H` be a
finite-dimensional rational vector space with a rational Hodge structure `D`, Hodge group
`Hod_H`, `m` an integer and `e : H → H` a rational linear map whose complexification carries
every Hodge piece `H^{p,q}` into `H^{p+m,q+m}`. Then the complexification of `e` commutes with
the action of every complex point of `Hod_H` on `ℂ ⊗ H`. Consequently, for every rational group
scheme `G` and homomorphism `λ : G → Hod_H`, it commutes with the action of every complex point
of `G` through `λ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant"]
theorem c_morphisms_equivariant
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (m : ℤ) (e : H →ₗ[ℚ] H)
    (he : ∀ p q : ℤ, (D.piece (p, q)).map (e.baseChange ℂ) ≤ D.piece (p + m, q + m)) :
    let QGrp := Grp (Over (Spec (CommRingCat.of ℚ)))
    let F := Grp.forget (Over (Spec (CommRingCat.of ℚ)))
    let hodgeGrp : QGrp := Subobject.underlying.obj (hodgeGroup H D).1
    (∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶ F.obj hodgeGrp)
        (v : ℂ ⊗[ℚ] H),
      e.baseChange ℂ (hodgeGroupComplexPointActionHom H D p v) =
        hodgeGroupComplexPointActionHom H D p (e.baseChange ℂ v)) ∧
    (∀ (G : QGrp) (lam : G ⟶ hodgeGrp)
        (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶ F.obj G)
        (v : ℂ ⊗[ℚ] H),
      e.baseChange ℂ (hodgeGroupComplexPointActionHom H D (p ≫ F.map lam) v) =
        hodgeGroupComplexPointActionHom H D (p ≫ F.map lam) (e.baseChange ℂ v)) := by
  intro QGrp F hodgeGrp
  classical
  let b := Module.finBasis ℚ H
  let B := Algebra.TensorProduct.basis ℂ b
  let E := e.baseChange ℂ
  let T := MultilinearMap.ofSubsingleton (RingHom.id ℚ) H H (0 : Fin 1) e
  let T_C (v : Fin 1 → ℂ ⊗[ℚ] H) :=
    ∑ k, formStabilizerScalarExtension ((b.coord k).compMultilinearMap T) ℂ v •
      ((1 : ℂ) ⊗ₜ[ℚ] b k)
  have hCoord (k : Fin (Module.finrank ℚ H)) :
      formStabilizerScalarExtension ((b.coord k).compMultilinearMap T) ℂ =
        MultilinearMap.ofSubsingleton (RingHom.id ℂ) (ℂ ⊗[ℚ] H) ℂ (0 : Fin 1)
          ((B.coord k).comp E) := by
    refine Module.Basis.ext_multilinear (fun _ => B) fun a => ?_
    simp only [formStabilizerScalarExtension, sum_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiRing_apply, Fin.prod_univ_one, LinearMap.compMultilinearMap_apply]
    rw [Finset.sum_eq_single a]
    · simp [T, B, b, E, MultilinearMap.ofSubsingleton, Module.Basis.coord_apply,
        Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_repr_tmul,
        LinearMap.baseChange_tmul, Finsupp.mapRange_apply]
    · intro a' _ hne
      have h0 : a 0 ≠ a' 0 := by
        intro h
        exact hne (funext fun j => Subsingleton.elim j 0 ▸ h.symm)
      simp only [B, b, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
        ite_eq_right h0, zero_smul]
    · simp
  have hTC (v : Fin 1 → ℂ ⊗[ℚ] H) : T_C v = E (v 0) := by
    have hEval (f : (ℂ ⊗[ℚ] H) →ₗ[ℂ] ℂ) :
        MultilinearMap.ofSubsingleton (RingHom.id ℂ) (ℂ ⊗[ℚ] H) ℂ (0 : Fin 1) f v =
          f (v 0) := by simp [MultilinearMap.ofSubsingleton]
    simp only [T_C, hCoord, hEval, LinearMap.comp_apply, ← Algebra.TensorProduct.basis_apply]
    exact B.sum_repr _
  let tower := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
  let c : Circle → (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H) := fun z =>
    tower.symm.trans ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
      (CircleAction.circle_action D z)).trans tower)
  have hc (z : Circle) (x : ℂ ⊗[ℚ] H) : c z x = D.complexWeightAction z x := by
    have h := (CircleAction.circle_action_complexification D).2 z (tower.symm x)
    change D.complexWeightAction z (tower (tower.symm x)) = c z x at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hcomm (z : Circle) (x : ℂ ⊗[ℚ] H) : E (c z x) = c z (E x) := by
    simp only [hc]
    have hx : x ∈ ⨆ pq, D.piece pq := by
      rw [D.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D.piece
      (motive := fun y => E (D.complexWeightAction z y) = D.complexWeightAction z (E y))
      hx (fun pq y hy => ?_) (by simp) (fun x y hx hy => by simp [map_add, hx, hy])
    have hy' : E y ∈ D.piece (pq.1 + m, pq.2 + m) :=
      he pq.1 pq.2 ⟨y, hy, rfl⟩
    rw [D.complexWeightAction_apply_of_mem z hy, map_smul,
      D.complexWeightAction_apply_of_mem z hy', add_sub_add_right_eq_sub]
  have hT := hodgeTensorEquivariance H D 1 T (by
    change ∀ z v, T_C (fun i => c z (v i)) = c z (T_C v)
    intro z v
    simpa only [hTC] using hcomm z (v 0))
  have h1 : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶ F.obj hodgeGrp)
      (v : ℂ ⊗[ℚ] H),
      E (hodgeGroupComplexPointActionHom H D p v) =
        hodgeGroupComplexPointActionHom H D p (E v) := by
    intro p v
    have hv := hT p (fun _ => v)
    change T_C (fun _ => hodgeGroupComplexPointActionHom H D p v) =
      hodgeGroupComplexPointActionHom H D p (T_C (fun _ => v)) at hv
    simpa only [hTC] using hv
  exact ⟨h1, fun G lam p v => h1 (p ≫ F.map lam) v⟩

end HodgeAtoms

end
