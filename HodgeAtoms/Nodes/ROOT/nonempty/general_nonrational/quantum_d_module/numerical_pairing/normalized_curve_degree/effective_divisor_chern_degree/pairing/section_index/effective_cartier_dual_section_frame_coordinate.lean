module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.GroupWithZero.Action.Regular

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The dual section coming from the inclusion of an ideal sheaf has frame coordinate a unit
times any regular local generator, read on the whole scheme intersect the frame open and then
restricted to the generator's affine. -/
@[blueprint "effective_cartier_dual_section_frame_coordinate"]
theorem effectiveCartierDualSectionFrameCoordinate
    {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.affineOpens} {g : Γ(X, U)}
    (hg : IsSMulRegular Γ(X, U) g)
    (hIg : I.ideal U = Ideal.span {g})
    {V : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit.{u + 1} ≅
      I.sheaf.dual.over V) :
    let σ : Γ(I.sheaf.dual, ⊤) :=
      (I.sheaf.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) ⊤).symm
        (SheafOfModules.Hom.over I.sheafι ⊤)
    let W : X.Opens := (U : X.Opens) ⊓ V
    ∃ u : Γ(X, W), IsUnit u ∧
      X.presheaf.map
          (homOfLE (le_inf (le_top : W ≤ ⊤) (inf_le_right : W ≤ V))).op
          (Scheme.Modules.trivializationCoordinate I.sheaf.dual e
            (infLERight ⊤ V)
            ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V).op σ)) =
        u * X.presheaf.map (homOfLE (inf_le_left : W ≤ (U : X.Opens))).op g := by
  intro σ W
  let E := I.unitOverIsoOfIdealEqSpan hg hIg
  let iWU : W ⟶ (U : X.Opens) := homOfLE (inf_le_left : W ≤ (U : X.Opens))
  let iWV : W ⟶ V := homOfLE (inf_le_right : W ≤ V)
  let iWT : W ⟶ ⊤ := homOfLE (le_top : W ≤ ⊤)
  let j : W ⟶ ⊤ ⊓ V :=
    homOfLE (le_inf (le_top : W ≤ ⊤) (inf_le_right : W ≤ V))
  let φOver : I.sheaf.over (U : X.Opens) ⟶
      (SheafOfModules.unit X.ringCatSheaf).over (U : X.Opens) :=
    E.inv
  let φ : Γ(I.sheaf.dual, (U : X.Opens)) :=
    (I.sheaf.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)).symm φOver
  let σW : Γ(I.sheaf.dual, W) :=
    (Scheme.Modules.presheaf I.sheaf.dual).map iWT.op σ
  let φW : Γ(I.sheaf.dual, W) :=
    (Scheme.Modules.presheaf I.sheaf.dual).map iWU.op φ
  let a : Γ(X, W) :=
    Scheme.Modules.trivializationCoordinate I.sheaf.dual e iWV σW
  let u : Γ(X, W) :=
    Scheme.Modules.trivializationCoordinate I.sheaf.dual e iWV φW
  have hji : j ≫ infLERight ⊤ V = iWV := Subsingleton.elim _ _
  have hσmap : (Scheme.Modules.presheaf I.sheaf.dual).map j.op
      ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V).op σ) = σW := by
    rw [← Functor.map_comp_apply, ← op_comp]
    have hjT : j ≫ infLELeft ⊤ V = iWT := Subsingleton.elim _ _
    rw [hjT]
  have ha_eq : X.presheaf.map j.op
      (Scheme.Modules.trivializationCoordinate I.sheaf.dual e (infLERight ⊤ V)
        ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V).op σ)) = a := by
    have hmap := Scheme.Modules.trivializationCoordinate_map I.sheaf.dual e
      (infLERight ⊤ V) j
      ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V).op σ)
    rw [hji, hσmap] at hmap
    exact hmap.symm
  let instW : Module Γ(X, W) Γ(I.sheaf.dual, W) :=
    (I.sheaf.dual.val.obj (op W)).isModule
  let := instW
  let genW : Γ(I.sheaf.dual, W) :=
    (Scheme.Modules.presheaf I.sheaf.dual).map iWV.op
      (Scheme.Modules.trivializationGenerator I.sheaf.dual e)
  have hσgen : σW = a • genW :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      I.sheaf.dual e iWV σW
  have hφgen : φW = u • genW :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      I.sheaf.dual e iWV φW
  let gW : Γ(X, W) := X.presheaf.map iWU.op g
  let gI : Γ(I.sheaf, W) :=
    E.hom.val.app (op (Over.mk iWU)) (1 : Γ(X, W))
  let N : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let evalAt (s : Γ(I.sheaf.dual, W)) (m : Γ(I.sheaf, W)) : Γ(X, W) :=
    (I.sheaf.ihomObjEquiv N W s).val.app (op (Over.mk (𝟙 W))) m
  have hι : Scheme.Modules.Hom.app I.sheafι W gI = gW := by
    have hmul := I.sheafι_app_unitOverIsoOfIdealEqSpan_hom hg hIg
      (inf_le_left : W ≤ (U : X.Opens)) (1 : Γ(X, W))
    have hhom : homOfLE (inf_le_left : W ≤ (U : X.Opens)) = iWU := Subsingleton.elim _ _
    rw [hhom, mul_one] at hmul
    exact hmul
  have hσapp : evalAt σW gI = gW := by
    have happ := I.sheaf.ihomObjEquiv_map_app N σ iWT (𝟙 W) gI
    have hsec : I.sheaf.ihomObjEquiv N ⊤ σ = SheafOfModules.Hom.over I.sheafι ⊤ :=
      (I.sheaf.ihomObjEquiv N ⊤).apply_symm_apply _
    have hraw : evalAt σW gI = Scheme.Modules.Hom.app I.sheafι W gI := by
      refine Eq.trans ?_ (Eq.trans happ ?_)
      · rfl
      · rw [hsec]
        rfl
    exact hraw.trans hι
  have hφapp : evalAt φW gI = 1 := by
    have happ := I.sheaf.ihomObjEquiv_map_app N φ iWU (𝟙 W) gI
    have hsec : I.sheaf.ihomObjEquiv N (U : X.Opens) φ = φOver :=
      (I.sheaf.ihomObjEquiv N (U : X.Opens)).apply_symm_apply _
    have hraw : evalAt φW gI =
        (φOver.val.app (op (Over.mk iWU)) gI : Γ(X, W)) := by
      refine Eq.trans ?_ (Eq.trans happ ?_)
      · rfl
      · rw [hsec, Category.id_comp]
    refine hraw.trans ?_
    exact congrArg
      (fun f : SheafOfModules.unit (X.ringCatSheaf.over (U : X.Opens)) ⟶
          SheafOfModules.unit (X.ringCatSheaf.over (U : X.Opens)) =>
        f.val.app (op (Over.mk iWU)) (1 : Γ(X, W))) E.hom_inv_id
  have hmul_eval (r : Γ(X, W)) (s : Γ(I.sheaf.dual, W)) :
      evalAt (r • s) gI = r * evalAt s gI := by
    have hs := I.sheaf.ihomObjEquiv_smul_app N W r s (𝟙 W) gI
    have hid : X.sheaf.obj.map (𝟙 W).op r = r := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hid] at hs
    exact hs.trans (smul_eq_mul r (evalAt s gI))
  let b : Γ(X, W) := evalAt genW gI
  have hab : a * b = gW := by
    rw [← hσapp, hσgen, hmul_eval]
  have hub : u * b = 1 := by
    rw [← hφapp, hφgen, hmul_eval]
  refine ⟨u, IsUnit.of_mul_eq_one b hub, ?_⟩
  rw [ha_eq]
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (u * b) := by rw [hub]
    _ = u * (a * b) := by rw [mul_left_comm]
    _ = u * gW := by rw [hab]

end HodgeAtoms
