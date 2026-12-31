module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.compare
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_mul
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! The first Chern cap operator of the dual invertible sheaf is the negative. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- The first Chern cap operator of the dual `L^∨` of an invertible sheaf is minus that of `L`. -/
@[blueprint "first_chern_cap_operator.dual"]
lemma ChowGroup.chernCap_dual (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M : InvertibleSheaf X) {n : ℤ} (β : ChowGroup X (n + 1)) :
    haveI := M.dual.property
    haveI := M.property
    HodgeAtoms.Chow.ChowGroup.chernCap k M.dual.obj (n := n) β =
      - HodgeAtoms.Chow.ChowGroup.chernCap k M.obj (n := n) β := by
  classical
  have : SheafOfModules.isInvertible X M.obj := M.property
  have : SheafOfModules.isInvertible X M.dual.obj := M.dual.property
  have h := ChowGroup.chernCap_compare k M.dual.obj M.obj (-1) (n := n) (fun x hx => ?_) β
  · simpa only [neg_one_zsmul] using h
  · let W := cycleComponent X x
    let ι := cycleComponentι X x
    let MW : InvertibleSheaf W := (InvertibleSheaf.pullback ι).obj M
    let M' : W.Modules := (Scheme.Modules.pullback ι).obj M.obj
    let D' : W.Modules := (Scheme.Modules.pullback ι).obj M.dual.obj
    let eD : D' ≅ M'.dual :=
      (Scheme.Modules.pullback ι).mapIso (eqToIso (InvertibleSheaf.dual_obj M)) ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ι
        ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree W).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso ι
          ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
      eqToIso (congrArg (fun Q : W.Modules => Q.dual)
        (FiniteLocallyFreeSheaf.pullback_obj_obj ι ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))
    have hMW : MW.obj = M' := InvertibleSheaf.pullback_obj_obj ι M
    let evIso : M' ⊗ D' ≅ (𝟙_ W.Modules) :=
      tensorIso (eqToIso hMW.symm)
        (eD ≪≫ eqToIso (congrArg (fun Q : W.Modules => Q.dual) hMW.symm)) ≪≫
      InvertibleSheaf.evaluationDualIsoSheaf MW
    let pair : ∀ (O : W.Opens), Γ(M', O) → Γ(D', O) → Γ(W, O) := fun O a b =>
      (evIso.hom.app O) (Scheme.Modules.tmulRight M' b a)
    have hpair_smul_left : ∀ (O : W.Opens) (r : Γ(W, O)) (a : Γ(M', O)) (b : Γ(D', O)),
        pair O (r • a) b = r * pair O a b := by
      intro O r a b
      dsimp only [pair]
      rw [map_smul, Scheme.Modules.Hom.app_smul]
      rfl
    have hpair_smul_right : ∀ (O : W.Opens) (r : Γ(W, O)) (a : Γ(M', O)) (b : Γ(D', O)),
        pair O a (r • b) = r * pair O a b := by
      intro O r a b
      dsimp only [pair]
      rw [Scheme.Modules.tmulRight_smul, Scheme.Modules.Hom.app_smul]
      rfl
    have hpair_res : ∀ {O₁ O₂ : W.Opens} (j : O₁ ⟶ O₂) (a : Γ(M', O₂)) (b : Γ(D', O₂)),
        pair O₁ (M'.presheaf.map j.op a) (D'.presheaf.map j.op b) =
          W.presheaf.map j.op (pair O₂ a b) := by
      intro O₁ O₂ j a b
      dsimp only [pair]
      rw [← Scheme.Modules.map_tmulRight (F := M') j b a]
      exact ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        evIso.hom).naturality_apply j.op (Scheme.Modules.tmulRight M' b a)
    have hpair_isUnit : ∀ (O : W.Opens)
        (tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M'.over O)
        (tD : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ D'.over O),
        IsUnit (pair O (Scheme.Modules.trivializationGenerator M' tM)
          (Scheme.Modules.trivializationGenerator D' tD)) := by
      intro O tM tD
      have hD_basis : ∀ (V : W.Opens) (i : V ⟶ O),
          Function.Bijective fun r : Γ(W, V) =>
            r • D'.presheaf.map i.op (Scheme.Modules.trivializationGenerator D' tD) := by
        intro V i
        have hfun : (fun r : Γ(W, V) =>
            r • D'.presheaf.map i.op (Scheme.Modules.trivializationGenerator D' tD)) =
            (Scheme.Modules.trivializationCoordinate D' tD i).symm := by
          funext r
          apply (Scheme.Modules.trivializationCoordinate D' tD i).injective
          rw [map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
            smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
        rw [hfun]
        exact (Scheme.Modules.trivializationCoordinate D' tD i).symm.bijective
      have hM_bij : Function.Bijective fun r : Γ(W, O) =>
          r • Scheme.Modules.trivializationGenerator M' tM := by
        have hfun : (fun r : Γ(W, O) =>
            r • Scheme.Modules.trivializationGenerator M' tM) =
            (Scheme.Modules.trivializationCoordinate M' tM (𝟙 O)).symm := by
          funext r
          apply (Scheme.Modules.trivializationCoordinate M' tM (𝟙 O)).injective
          rw [map_smul, Scheme.Modules.trivializationCoordinate_trivializationGenerator,
            smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
        rw [hfun]
        exact (Scheme.Modules.trivializationCoordinate M' tM (𝟙 O)).symm.bijective
      have hTmul_bij : Function.Bijective
          (Scheme.Modules.tmulRight M' (Scheme.Modules.trivializationGenerator D' tD)) :=
        Scheme.Modules.bijective_tmulRight M' (Scheme.Modules.trivializationGenerator D' tD) hD_basis
      have hEv_bij : Function.Bijective (evIso.hom.app O) := by
        have : IsIso ((Scheme.Modules.sectionsFunctor O).map evIso.hom) :=
          ((Scheme.Modules.sectionsFunctor O).mapIso evIso).isIso_hom
        exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor O).map evIso.hom)
      have hComp_bij : Function.Bijective fun r : Γ(W, O) =>
          r * pair O (Scheme.Modules.trivializationGenerator M' tM)
            (Scheme.Modules.trivializationGenerator D' tD) := by
        have hfun : (fun r : Γ(W, O) =>
            r * pair O (Scheme.Modules.trivializationGenerator M' tM)
              (Scheme.Modules.trivializationGenerator D' tD)) =
            (evIso.hom.app O) ∘
              (Scheme.Modules.tmulRight M' (Scheme.Modules.trivializationGenerator D' tD)) ∘
              (fun r : Γ(W, O) => r • Scheme.Modules.trivializationGenerator M' tM) := by
          funext r
          exact (hpair_smul_left O r _ _).symm
        rw [hfun]
        exact hEv_bij.comp (hTmul_bij.comp hM_bij)
      obtain ⟨r, hr⟩ := hComp_bij.surjective (1 : Γ(W, O))
      exact ⟨⟨pair O (Scheme.Modules.trivializationGenerator M' tM)
        (Scheme.Modules.trivializationGenerator D' tD), r, mul_comm r _ ▸ hr, hr⟩, rfl⟩
    have hExM := TauCeti.SheafOfModules.exists_dense_open_trivialization M'
    have hExD := TauCeti.SheafOfModules.exists_dense_open_trivialization D'
    let UM := hExM.choose
    let hUM : Dense (UM : Set W) := hExM.choose_spec.2.1
    let sM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over UM) PUnit ≅ M'.over UM :=
      hExM.choose_spec.2.2.some
    let UD := hExD.choose
    let hUD : Dense (UD : Set W) := hExD.choose_spec.2.1
    let sD : _root_.SheafOfModules.free (R := W.ringCatSheaf.over UD) PUnit ≅ D'.over UD :=
      hExD.choose_spec.2.2.some
    let U : W.Opens := UM ⊓ UD
    have hU_nonempty : Nonempty U := Opens.nonempty_coeSort.mpr
      (hUD.inter_open_nonempty UM UM.isOpen hUM.nonempty)
    have hU_dense : Dense (U : Set W) := hUM.inter_of_isOpen_right hUD UD.isOpen
    let iM : U ⟶ UM := homOfLE inf_le_left
    let iD : U ⟶ UD := homOfLE inf_le_right
    let sM_U : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M'.over U :=
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) iM).symm ≪≫
        (_root_.SheafOfModules.overMap W.ringCatSheaf iM).mapIso sM ≪≫
        (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf iM).app M'
    let sD_U : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ D'.over U :=
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) iD).symm ≪≫
        (_root_.SheafOfModules.overMap W.ringCatSheaf iD).mapIso sD ≪≫
        (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf iD).app D'
    let cU : Γ(W, U) := pair U (Scheme.Modules.trivializationGenerator M' sM_U)
      (Scheme.Modules.trivializationGenerator D' sD_U)
    have hcU_unit : IsUnit cU := hpair_isUnit U sM_U sD_U
    let fU : W.functionFieldˣ := (hcU_unit.map (W.germToFunctionField U).hom).unit
    let cM_U : W.functionFieldˣ :=
      Scheme.Modules.trivializationGeneratorRationalUnit M' sM_U hU_dense sM_U
    let cD_U : W.functionFieldˣ :=
      Scheme.Modules.trivializationGeneratorRationalUnit D' sD_U hU_dense sD_U
    have hDivSum : HodgeAtoms.Chow.rationalSectionDivisor D' sD_U hU_dense +
        HodgeAtoms.Chow.rationalSectionDivisor M' sM_U hU_dense =
        AlgebraicCycle.div (fU * cM_U⁻¹ * cD_U⁻¹) := by
      ext w
      obtain ⟨VM, tM0, hwM⟩ := Scheme.Modules.exists_mem_trivialization M' w
      obtain ⟨VD, tD0, hwD⟩ := Scheme.Modules.exists_mem_trivialization D' w
      let V : W.Opens := VM ⊓ VD
      have hwV : w ∈ V := ⟨hwM, hwD⟩
      have : Nonempty V := ⟨⟨w, hwV⟩⟩
      have : Nonempty (V ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
        (hU_dense.inter_open_nonempty V V.isOpen ⟨w, hwV⟩)
      let jM : V ⟶ VM := homOfLE inf_le_left
      let jD : V ⟶ VD := homOfLE inf_le_right
      let tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M'.over V :=
        (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) jM).symm ≪≫
          (_root_.SheafOfModules.overMap W.ringCatSheaf jM).mapIso tM0 ≪≫
          (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf jM).app M'
      let tD : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ D'.over V :=
        (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) jD).symm ≪≫
          (_root_.SheafOfModules.overMap W.ringCatSheaf jD).mapIso tD0 ≪≫
          (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf jD).app D'
      rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply,
        HodgeAtoms.Chow.rationalSectionDivisor_apply D' sD_U hU_dense tD hwV,
        HodgeAtoms.Chow.rationalSectionDivisor_apply M' sM_U hU_dense tM hwV]
      obtain ⟨u, hu, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
        M' tM sM_U (homOfLE inf_le_left) (homOfLE inf_le_right)
      obtain ⟨v, hv, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
        D' tD sD_U (homOfLE inf_le_left) (homOfLE inf_le_right)
      have hM : (Scheme.Modules.trivializationGeneratorRationalUnit M' sM_U hU_dense tM :
            W.functionField) = W.germToFunctionField (V ⊓ U) u * (cM_U : W.functionField) := by
        have h1 := congrArg (Scheme.Modules.rationalFunction M' sM_U hU_dense (V ⊓ U)) hu
        rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
          Scheme.Modules.rationalFunction_map,
          ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
          ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h1
        exact h1
      have hD : (Scheme.Modules.trivializationGeneratorRationalUnit D' sD_U hU_dense tD :
            W.functionField) = W.germToFunctionField (V ⊓ U) v * (cD_U : W.functionField) := by
        have h1 := congrArg (Scheme.Modules.rationalFunction D' sD_U hU_dense (V ⊓ U)) hv
        rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
          Scheme.Modules.rationalFunction_map,
          ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
          ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h1
        exact h1
      let cV : Γ(W, V) := pair V (Scheme.Modules.trivializationGenerator M' tM)
        (Scheme.Modules.trivializationGenerator D' tD)
      have hcV_unit : IsUnit cV := hpair_isUnit V tM tD
      have hRel : W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV =
          u * (v * W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU) := by
        rw [← hpair_res, hu, hv, hpair_smul_left, hpair_smul_right, hpair_res]
      have hGermRel : W.germToFunctionField V cV =
          W.germToFunctionField (V ⊓ U) u *
          (W.germToFunctionField (V ⊓ U) v * (fU : W.functionField)) := by
        have h1 := congrArg (W.germToFunctionField (V ⊓ U)) hRel
        rw [map_mul, map_mul] at h1
        have hgV : W.germToFunctionField (V ⊓ U)
            (W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV) =
            W.germToFunctionField V cV :=
          W.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint W) _ cV
        have hgU : W.germToFunctionField (V ⊓ U)
            (W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU) =
            (fU : W.functionField) :=
          W.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint W) _ cU
        rw [hgV, hgU] at h1
        exact h1
      have hOrd0 : W.ord (W.germToFunctionField V cV) w = 0 :=
        Scheme.ord_of_isUnit hcV_unit hwV
      have hu_ne : W.germToFunctionField (V ⊓ U) u ≠ 0 :=
        (u.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
      have hv_ne : W.germToFunctionField (V ⊓ U) v ≠ 0 :=
        (v.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
      have hOrdM := congrArg (fun q => W.ord q w) hM
      have hOrdD := congrArg (fun q => W.ord q w) hD
      rw [Scheme.ord_mul hu_ne (Units.ne_zero _)] at hOrdM
      rw [Scheme.ord_mul hv_ne (Units.ne_zero _)] at hOrdD
      rw [hGermRel, Scheme.ord_mul hu_ne (mul_ne_zero hv_ne (Units.ne_zero _)),
        Scheme.ord_mul hv_ne (Units.ne_zero _)] at hOrd0
      rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv,
        Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        Scheme.ord_mul (mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)))
          (inv_ne_zero (Units.ne_zero _)),
        Scheme.ord_mul (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)),
        Scheme.ord_inv, Scheme.ord_inv]
      linarith
    obtain ⟨fM, hfM⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div M' sM_U hU_dense sM hUM
    obtain ⟨fD, hfD⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div D' sD_U hU_dense sD hUD
    refine mem_ratEquiv_of_coe_eq_map_div (𝟙 W)
      (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)
      (fU * cM_U⁻¹ * cD_U⁻¹ * fD * fM) ?_
    rw [AddSubgroup.coe_sub, neg_one_zsmul, AddSubgroup.coe_neg, sub_neg_eq_add]
    change HodgeAtoms.Chow.rationalSectionDivisor D' sD hUD +
        HodgeAtoms.Chow.rationalSectionDivisor M' sM hUM =
      AlgebraicCycle.map (𝟙 W) height height (AlgebraicCycle.div (fU * cM_U⁻¹ * cD_U⁻¹ * fD * fM))
    rw [AlgebraicCycle.map_id, hfD, hfM]
    ext z
    have hSumZ := congrArg (fun γ : AlgebraicCycle W ℤ => γ z) hDivSum
    have h1 : ((fU * cM_U⁻¹ * cD_U⁻¹ : W.functionFieldˣ) : W.functionField) ≠ 0 := Units.ne_zero _
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      AlgebraicCycle.div_apply] at hSumZ ⊢
    rw [Units.val_mul, Units.val_mul,
      Scheme.ord_mul (mul_ne_zero h1 (Units.ne_zero fD)) (Units.ne_zero fM),
      Scheme.ord_mul h1 (Units.ne_zero fD)]
    linarith

end HodgeAtoms.Chow
