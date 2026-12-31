module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.scalar_extension_basis_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_equivariance

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Let `e : H ≃ H'` carry each Hodge piece of `D` into the corresponding piece of `D'`. A rational
multilinear form on `H'` whose complexification is invariant under the Hodge circle of `D'` is,
after transport along `e`, invariant under the complex points of the Hodge group of `D`. -/
@[blueprint "rational_form_hodge_invariant_of_piece_map"]
theorem rationalFormHodgeInvariant_of_pieceMap
    {H H' : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    [AddCommGroup H'] [Module ℚ H'] [FiniteDimensional ℚ H']
    (e : H ≃ₗ[ℚ] H') (D : RationalHodgeStructure H) (D' : RationalHodgeStructure H')
    (hPieces : ∀ pq, (D.piece pq).map (LinearEquiv.baseChange ℚ ℂ H H' e).toLinearMap ≤
      D'.piece pq)
    (n : ℕ) (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H') ℚ)
    (hF : ∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H'),
      formStabilizerScalarExtension F ℂ (fun i => D'.complexWeightAction z (v i)) =
        formStabilizerScalarExtension F ℂ v) :
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ∀ (g : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
      (v : Fin n → ℂ ⊗[ℚ] H),
      formStabilizerScalarExtension F ℂ (fun i =>
          LinearEquiv.baseChange ℚ ℂ H H' e (hodgeGroupComplexPointActionHom H D g (v i))) =
        formStabilizerScalarExtension F ℂ (fun i => LinearEquiv.baseChange ℚ ℂ H H' e (v i)) := by
  intro g v
  let E := LinearEquiv.baseChange ℚ ℂ H H' e
  let G : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ :=
    F.compLinearMap (fun _ => e.toLinearMap)
  have hG : formStabilizerScalarExtension G ℂ =
      (formStabilizerScalarExtension F ℂ).compLinearMap (fun _ => E.toLinearMap) := by
    let b := Module.finBasis ℚ H
    refine Module.Basis.ext_multilinear (fun _ => b.baseChange ℂ) fun w => ?_
    have h : (fun i => E.toLinearMap ((b.baseChange ℂ) (w i))) =
        fun i => ((b.map e).baseChange ℂ) (w i) := by
      funext i
      simp only [E, LinearEquiv.coe_toLinearMap, Module.Basis.baseChange_apply,
        LinearEquiv.baseChange_tmul, Module.Basis.map_apply]
    rw [MultilinearMap.compLinearMap_apply, h, scalarExtension_basis_value ℂ b n G w,
      scalarExtension_basis_value ℂ (b.map e) n F w]
    simp only [G, MultilinearMap.compLinearMap_apply, Module.Basis.map_apply,
      LinearEquiv.coe_toLinearMap]
  have hG' (u : Fin n → ℂ ⊗[ℚ] H) : formStabilizerScalarExtension G ℂ u =
      formStabilizerScalarExtension F ℂ (fun i => E (u i)) := by
    rw [hG]
    rfl
  have hE (z : Circle) (x : ℂ ⊗[ℚ] H) :
      E (D.complexWeightAction z x) = D'.complexWeightAction z (E x) :=
    LinearMap.congr_fun (dec_hodge_quotient_equivariance D D' E.toLinearMap hPieces z) x
  have h := rationalFormHodgeInvariant H D n G (fun z u => by
    have hc (x : ℂ ⊗[ℚ] H) :
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) x =
          D.complexWeightAction z x := by
      have h := (CircleAction.circle_action_complexification D).2 z
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    simp only [hc]
    rw [hG', hG']
    simp only [hE]
    exact hF z _) g v
  rwa [hG', hG'] at h

end HodgeAtoms
