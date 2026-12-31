module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.koszulTopUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_ext_carrying_theta_base_change_koszul
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Regular.RegularSequence

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- On a weakly regular quotient, evaluation at a specified coefficient gives
a unique derived trace in the ordered Koszul presentation. -/
theorem IsKoszulTopEvaluation.existsUnique
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (T : ModuleCat.{u} A) (t : T) :
    ∃! σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T,
      IsKoszulTopEvaluation A r T t σ := by
  let φ := dotProductEquiv A (Fin c) r
  let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
  let K := TauCeti.koszulComplex φ
  let e := ComplexShape.embeddingDownNat
  let k : ℤ := -(c : ℤ)
  let γ := K.extendXIso e (i := c) (i' := k) rfl
  let v := Pi.basisFun A (Fin c)
  let top : K.X c ⟶ T := ModuleCat.ofHom
    (LinearMap.smulRight (exteriorPower.alternatingMapLinearEquiv v.det) t)
  have eval : top.hom (exteriorPower.ιMulti A c (fun j => Pi.single j 1)) = t := by
    have hv : ⇑v = fun j => Pi.single j 1 := funext (Pi.basisFun_apply A (Fin c))
    change (exteriorPower.alternatingMapLinearEquiv v.det
      (exteriorPower.ιMulti A c (fun j => Pi.single j 1))) • t = t
    rw [← hv, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Module.Basis.det_self, one_smul]
  have hz (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i k) :
      (K.extend e).d i k ≫ (γ.hom ≫ top) = 0 := by
    change i + 1 = k at hi
    have hie : e.f (c + 1) = i := by
      change -((c + 1 : ℕ) : ℤ) = i
      dsimp [k] at hi
      omega
    rw [K.extend_d_eq e hie (show e.f c = k from rfl),
      koszulComplex_top_differential_eq_zero r φ, Limits.zero_comp, Limits.comp_zero,
      Limits.zero_comp]
  let q := HomologicalComplex.mkHomToSingle (K := K.extend e) (j := k) (γ.hom ≫ top) hz
  let aug := koszulAugmentationChainMap A (Fin c → A) φ
  let α := (e.extendFunctor (ModuleCat.{u} A)).map aug
  let β := HomologicalComplex.extendSingleIso e B 0 0 rfl
  have haug : QuasiIso aug := by
    obtain ⟨P, isoK, hP⟩ := koszulProjectiveResolutionOfWeaklyRegular r hr
    apply (quasiIso_iff_comp_left isoK.hom aug).mp
    rw [← hP]
    infer_instance
  have hα : QuasiIso α := (HomologicalComplex.quasiIso_extendMap_iff aug e).mpr haug
  have hi : IsIso (DerivedCategory.Q.map (α ≫ β.hom)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (by infer_instance)
  let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
  let shift := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)
  let b := (s.shiftIso 1 (-1) 0 (by omega)).hom.app B
  let t' := (s.shiftIso 1 (-1 - c) k (by dsimp [k]; omega)).hom.app T
  let a := shift.map (DerivedCategory.Q.map (α ≫ β.hom))
  let σ := inv b ≫ inv a ≫ shift.map (DerivedCategory.Q.map q) ≫ t'
  have hσ : IsKoszulTopEvaluation A r T t σ := by
    refine ⟨q, ?_, hi, ?_⟩
    · change (γ.inv ≫ q.f k ≫ (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) k T).hom) (exteriorPower.ιMulti A c (fun j => Pi.single j 1)) = t
      unfold q
      rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Iso.inv_hom_id_assoc]
      exact eval
    · change a ≫ b ≫ σ = _
      unfold σ
      rw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  exact ⟨σ, hσ, fun _ h => IsKoszulTopEvaluation.unique h hσ⟩

end HodgeAtoms
