module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_mul
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.AlgebraicGeometry.Chow.Basic

/-! Rational section divisors of isomorphic invertible sheaves differ by a principal divisor. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- Two isomorphic invertible sheaves on an integral locally Noetherian scheme `W` have
`rationalSectionDivisor`s differing by a principal divisor `AlgebraicCycle.div g`. -/
@[blueprint "chow.rational_section_divisor_iso_diff"]
lemma rationalSectionDivisor_iso_diff
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (M N : W.Modules) [SheafOfModules.isInvertible W M] [SheafOfModules.isInvertible W N]
    (e : M ≅ N)
    {UM UN : W.Opens}
    (sM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over UM) PUnit ≅ M.over UM)
    (hUM : Dense (UM : Set W))
    (sN : _root_.SheafOfModules.free (R := W.ringCatSheaf.over UN) PUnit ≅ N.over UN)
    (hUN : Dense (UN : Set W)) :
    ∃ g : W.functionFieldˣ,
      HodgeAtoms.Chow.rationalSectionDivisor M sM hUM -
        HodgeAtoms.Chow.rationalSectionDivisor N sN hUN =
        AlgebraicCycle.div g := by
  classical
  let U : W.Opens := UM ⊓ UN
  have hU_dense : Dense (U : Set W) := hUM.inter_of_isOpen_right hUN UN.isOpen
  have : Nonempty U := hU_dense.nonempty.to_subtype
  let iM : U ⟶ UM := homOfLE inf_le_left
  let iN : U ⟶ UN := homOfLE inf_le_right
  let sM_U : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U :=
    (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) iM).symm ≪≫
      (_root_.SheafOfModules.overMap W.ringCatSheaf iM).mapIso sM ≪≫
      (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf iM).app M
  let sN_U : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ N.over U :=
    (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) iN).symm ≪≫
      (_root_.SheafOfModules.overMap W.ringCatSheaf iN).mapIso sN ≪≫
      (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf iN).app N
  have hIsoGen : ∀ (O : W.Opens)
      (tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M.over O)
      (tN : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ N.over O),
      ∃ a : Γ(W, O)ˣ,
        e.hom.app O (Scheme.Modules.trivializationGenerator M tM) =
          (a : Γ(W, O)) • Scheme.Modules.trivializationGenerator N tN := by
    intro O tM tN
    let a := Scheme.Modules.trivializationCoordinate N tN (𝟙 O)
      (e.hom.app O (Scheme.Modules.trivializationGenerator M tM))
    let b := Scheme.Modules.trivializationCoordinate M tM (𝟙 O)
      (e.inv.app O (Scheme.Modules.trivializationGenerator N tN))
    have ha : e.hom.app O (Scheme.Modules.trivializationGenerator M tM) =
        a • Scheme.Modules.trivializationGenerator N tN := by
      have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        N tN (𝟙 O) (e.hom.app O (Scheme.Modules.trivializationGenerator M tM))
      simpa [a] using h
    have hb : e.inv.app O (Scheme.Modules.trivializationGenerator N tN) =
        b • Scheme.Modules.trivializationGenerator M tM := by
      have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M tM (𝟙 O) (e.inv.app O (Scheme.Modules.trivializationGenerator N tN))
      simpa [b] using h
    have hba : b * a = 1 := by
      have h1 : e.hom.app O (e.inv.app O (Scheme.Modules.trivializationGenerator N tN)) =
          Scheme.Modules.trivializationGenerator N tN := by
        have hc := congrArg (fun φ => Scheme.Modules.Hom.app φ O
          (Scheme.Modules.trivializationGenerator N tN)) e.inv_hom_id
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
        exact hc
      rw [hb, Scheme.Modules.Hom.app_smul, ha, smul_smul] at h1
      have h2 := congrArg (Scheme.Modules.trivializationCoordinate N tN (𝟙 O)) h1
      rw [map_smul, Scheme.Modules.trivializationCoordinate_trivializationGenerator,
        smul_eq_mul, mul_one] at h2
      exact h2
    exact ⟨⟨a, b, mul_comm b a ▸ hba, hba⟩, ha⟩
  obtain ⟨aU, haU⟩ := hIsoGen U sM_U sN_U
  let fA : W.functionFieldˣ := (aU.isUnit.map (W.germToFunctionField U).hom).unit
  let cM : W.functionFieldˣ :=
    Scheme.Modules.trivializationGeneratorRationalUnit M sM_U hU_dense sM_U
  let cN : W.functionFieldˣ :=
    Scheme.Modules.trivializationGeneratorRationalUnit N sN_U hU_dense sN_U
  have hDivU : HodgeAtoms.Chow.rationalSectionDivisor M sM_U hU_dense -
      HodgeAtoms.Chow.rationalSectionDivisor N sN_U hU_dense =
      AlgebraicCycle.div (fA * cN * cM⁻¹) := by
    ext w
    obtain ⟨VM, tM0, hwM⟩ := Scheme.Modules.exists_mem_trivialization M w
    obtain ⟨VN, tN0, hwN⟩ := Scheme.Modules.exists_mem_trivialization N w
    let V : W.Opens := VM ⊓ VN
    have hwV : w ∈ V := ⟨hwM, hwN⟩
    have : Nonempty V := ⟨⟨w, hwV⟩⟩
    let jM : V ⟶ VM := homOfLE inf_le_left
    let jN : V ⟶ VN := homOfLE inf_le_right
    let tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V :=
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) jM).symm ≪≫
        (_root_.SheafOfModules.overMap W.ringCatSheaf jM).mapIso tM0 ≪≫
        (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf jM).app M
    let tN : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ N.over V :=
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) jN).symm ≪≫
        (_root_.SheafOfModules.overMap W.ringCatSheaf jN).mapIso tN0 ≪≫
        (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf jN).app N
    rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, AlgebraicCycle.div_apply,
      HodgeAtoms.Chow.rationalSectionDivisor_apply M sM_U hU_dense tM hwV,
      HodgeAtoms.Chow.rationalSectionDivisor_apply N sN_U hU_dense tN hwV]
    have : Nonempty (V ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
      (hU_dense.inter_open_nonempty V V.isOpen ⟨w, hwV⟩)
    obtain ⟨u, hu, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      M tM sM_U (homOfLE inf_le_left) (homOfLE inf_le_right)
    obtain ⟨aV, haV⟩ := hIsoGen V tM tN
    have hM : (Scheme.Modules.trivializationGeneratorRationalUnit M sM_U hU_dense tM :
          W.functionField) = W.germToFunctionField (V ⊓ U) u * (cM : W.functionField) := by
      have h1 := congrArg (Scheme.Modules.rationalFunction M sM_U hU_dense (V ⊓ U)) hu
      rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
        Scheme.Modules.rationalFunction_map,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h1
      exact h1
    have huN : W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op (aV : Γ(W, V)) •
          N.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
            (Scheme.Modules.trivializationGenerator N tN) =
        ((u : Γ(W, V ⊓ U)) * W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (aU : Γ(W, U))) •
          N.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op
            (Scheme.Modules.trivializationGenerator N sN_U) := by
      have hnat1 := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        e.hom).naturality_apply (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
        (Scheme.Modules.trivializationGenerator M tM)
      have hnat2 := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        e.hom).naturality_apply (homOfLE (inf_le_right : V ⊓ U ≤ U)).op
        (Scheme.Modules.trivializationGenerator M sM_U)
      change e.hom.app (V ⊓ U) (M.presheaf.map (homOfLE inf_le_left).op
          (Scheme.Modules.trivializationGenerator M tM)) =
        N.presheaf.map (homOfLE inf_le_left).op
          (e.hom.app V (Scheme.Modules.trivializationGenerator M tM)) at hnat1
      change e.hom.app (V ⊓ U) (M.presheaf.map (homOfLE inf_le_right).op
          (Scheme.Modules.trivializationGenerator M sM_U)) =
        N.presheaf.map (homOfLE inf_le_right).op
          (e.hom.app U (Scheme.Modules.trivializationGenerator M sM_U)) at hnat2
      calc
        _ = N.presheaf.map (homOfLE inf_le_left).op
              (e.hom.app V (Scheme.Modules.trivializationGenerator M tM)) := by
          rw [haV, N.map_smul]
        _ = e.hom.app (V ⊓ U) (M.presheaf.map (homOfLE inf_le_left).op
              (Scheme.Modules.trivializationGenerator M tM)) := hnat1.symm
        _ = (u : Γ(W, V ⊓ U)) • N.presheaf.map (homOfLE inf_le_right).op
              (e.hom.app U (Scheme.Modules.trivializationGenerator M sM_U)) := by
          rw [hu, Scheme.Modules.Hom.app_smul, hnat2]
        _ = _ := by
          rw [haU, N.map_smul, smul_smul]
    have hN : W.germToFunctionField V (aV : Γ(W, V)) *
          (Scheme.Modules.trivializationGeneratorRationalUnit N sN_U hU_dense tN :
            W.functionField) =
        (W.germToFunctionField (V ⊓ U) u * (fA : W.functionField)) * (cN : W.functionField) := by
      have h1 := congrArg (Scheme.Modules.rationalFunction N sN_U hU_dense (V ⊓ U)) huN
      rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_smul,
        Scheme.Modules.rationalFunction_map, Scheme.Modules.rationalFunction_map,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit, map_mul] at h1
      have hgV : W.germToFunctionField (V ⊓ U)
          (W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op (aV : Γ(W, V))) =
          W.germToFunctionField V (aV : Γ(W, V)) :=
        W.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint W) _ _
      have hgU : W.germToFunctionField (V ⊓ U)
          (W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (aU : Γ(W, U))) =
          (fA : W.functionField) :=
        W.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint W) _ _
      rwa [hgV, hgU] at h1
    have haV_ne : W.germToFunctionField V (aV : Γ(W, V)) ≠ 0 :=
      (aV.isUnit.map (W.germToFunctionField V).hom).ne_zero
    have hu_ne : W.germToFunctionField (V ⊓ U) u ≠ 0 :=
      (u.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
    have hOrdV : W.ord (W.germToFunctionField V (aV : Γ(W, V))) w = 0 :=
      Scheme.ord_of_isUnit aV.isUnit hwV
    have hOrdM := congrArg (fun q => W.ord q w) hM
    have hOrdN := congrArg (fun q => W.ord q w) hN
    rw [Scheme.ord_mul hu_ne (Units.ne_zero cM)] at hOrdM
    rw [Scheme.ord_mul haV_ne (Units.ne_zero _),
      Scheme.ord_mul (mul_ne_zero hu_ne (Units.ne_zero fA)) (Units.ne_zero cN),
      Scheme.ord_mul hu_ne (Units.ne_zero fA), hOrdV, zero_add] at hOrdN
    rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv,
      Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      Scheme.ord_mul (mul_ne_zero (Units.ne_zero fA) (Units.ne_zero cN))
        (inv_ne_zero (Units.ne_zero cM)),
      Scheme.ord_mul (Units.ne_zero fA) (Units.ne_zero cN), Scheme.ord_inv]
    linarith
  obtain ⟨fM, hfM⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div M sM_U hU_dense sM hUM
  obtain ⟨fN, hfN⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div N sN_U hU_dense sN hUN
  refine ⟨fA * cN * cM⁻¹ * fM * fN⁻¹, ?_⟩
  rw [hfM, hfN]
  ext z
  have hDiffZ := congrArg (fun γ : AlgebraicCycle W ℤ => γ z) hDivU
  have h1 : ((fA * cN * cM⁻¹ : W.functionFieldˣ) : W.functionField) ≠ 0 := Units.ne_zero _
  simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
    Pi.sub_apply, Pi.add_apply, AlgebraicCycle.div_apply] at hDiffZ ⊢
  rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    Scheme.ord_mul (mul_ne_zero h1 (Units.ne_zero fM)) (inv_ne_zero (Units.ne_zero fN)),
    Scheme.ord_mul h1 (Units.ne_zero fM), Scheme.ord_inv]
  linarith

end HodgeAtoms.Chow
