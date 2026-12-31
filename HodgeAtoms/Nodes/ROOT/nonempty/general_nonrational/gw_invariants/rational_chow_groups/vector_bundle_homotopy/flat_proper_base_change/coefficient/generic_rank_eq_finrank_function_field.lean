module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_tower

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The generic rank of a dominant morphism of integral schemes is the
function-field finrank: apply the tower identity `genericFibreCoarseTower`
to the identity of `H` followed by `sU`, using that the generic rank of the
identity is `1`. Step of `atlasChartDegreeRank`. -/
@[blueprint "generic_rank_eq_finrank_function_field"]
theorem genericRank_eq_finrank_functionField {H A : Scheme.{u}} (sU : H ⟶ A)
    [AlgebraicGeometry.IsIntegral H] [AlgebraicGeometry.IsIntegral A] [IsDominant sU]
    (hfin : (letI : Algebra A.functionField H.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
      Module.Finite A.functionField H.functionField)) :
    (letI : Algebra A.functionField
        ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso A.functionField).inv ≫
          (Limits.pullback.snd sU (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
      Module.finrank A.functionField
        ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) =
    (letI : Algebra A.functionField H.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
      Module.finrank A.functionField H.functionField) := by
  classical
  have ht := genericFibreCoarseTower H H A (𝟙 H) sU inferInstance inferInstance
    (by infer_instance) inferInstance hfin
  have h1 :
      (letI : Algebra H.functionField
          ((Limits.pullback (𝟙 H) (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso H.functionField).inv ≫
            (Limits.pullback.snd (𝟙 H) (H.fromSpecStalk (genericPoint H))).appTop).hom.toAlgebra;
        Module.finrank H.functionField
          ((Limits.pullback (𝟙 H) (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤))) = 1 := by
    set φ : Spec H.functionField ⟶ H := H.fromSpecStalk (genericPoint H) with hφ
    have hpb : IsPullback φ (𝟙 (Spec H.functionField)) (𝟙 H) φ :=
      IsPullback.of_id_snd
    set e := hpb.isoPullback with he
    have hesnd : e.hom ≫ Limits.pullback.snd (𝟙 H) φ = 𝟙 (Spec H.functionField) :=
      hpb.isoPullback_hom_snd
    have hsnd : Limits.pullback.snd (𝟙 H) φ = e.inv := by
      rw [← CategoryTheory.cancel_epi e.hom, hesnd, e.hom_inv_id]
    haveI : IsIso (Limits.pullback.snd (𝟙 H) φ) := by
      rw [hsnd]
      infer_instance
    haveI : IsIso e.inv.appTop :=
      ⟨⟨e.hom.appTop, by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp,
        by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp⟩⟩
    haveI : IsIso (Limits.pullback.snd (𝟙 H) φ).appTop := by
      rw [hsnd]
      infer_instance
    letI : Algebra H.functionField
        ((Limits.pullback (𝟙 H) φ).presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso H.functionField).inv ≫
        (Limits.pullback.snd (𝟙 H) φ).appTop).hom.toAlgebra
    have hbij : Function.Bijective
        (algebraMap H.functionField ((Limits.pullback (𝟙 H) φ).presheaf.obj (op ⊤))) := by
      have h : algebraMap H.functionField ((Limits.pullback (𝟙 H) φ).presheaf.obj (op ⊤)) =
          ((Scheme.ΓSpecIso H.functionField).inv ≫
            (Limits.pullback.snd (𝟙 H) φ).appTop).hom := rfl
      rw [h]
      exact ConcreteCategory.bijective_of_isIso
        ((Scheme.ΓSpecIso H.functionField).inv ≫
          (Limits.pullback.snd (𝟙 H) φ).appTop)
    let ealg : H.functionField ≃ₐ[H.functionField]
        ((Limits.pullback (𝟙 H) φ).presheaf.obj (op ⊤)) :=
      AlgEquiv.ofCommutes (RingEquiv.ofBijective _ hbij) (fun x => rfl)
    have hfin := LinearEquiv.finrank_eq ealg.toLinearEquiv.symm
    rw [Module.finrank_self] at hfin
    exact hfin
  rw [h1, CategoryTheory.Category.id_comp sU] at ht
  simpa only [one_mul] using ht

end HodgeAtoms.Stack
