module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_mul
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! The first Chern cap operator is additive under tensor product of invertible sheaves. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- For invertible-module trivializations `tM, tN, tP` of `M, N, P` over an open `O` and an
isomorphism `M ⊗ N ≅ P`, the image of the product of the two generators is a unit multiple of the
generator of `P`. -/
@[blueprint "HodgeAtoms.Chow.tmulRight_trivializationGenerator_isUnit"]
lemma tmulRight_trivializationGenerator_isUnit {W : Scheme.{u}} (M' N' P' : W.Modules)
    (eP : M' ⊗ N' ≅ P') (O : W.Opens)
    (tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M'.over O)
    (tN : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ N'.over O)
    (tP : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ P'.over O) :
    ∃ c : Γ(W, O), IsUnit c ∧
      eP.hom.app O (Scheme.Modules.tmulRight M' (Scheme.Modules.trivializationGenerator N' tN)
        (Scheme.Modules.trivializationGenerator M' tM)) =
        c • Scheme.Modules.trivializationGenerator P' tP := by
  let pair : ∀ (O : W.Opens), Γ(M', O) → Γ(N', O) → Γ(P', O) := fun O a b =>
    (eP.hom.app O) (Scheme.Modules.tmulRight M' b a)
  have hpair_smul_left : ∀ (O : W.Opens) (r : Γ(W, O)) (a : Γ(M', O)) (b : Γ(N', O)),
      pair O (r • a) b = r • pair O a b := fun O r a b => by
    dsimp only [pair]; rw [map_smul, Scheme.Modules.Hom.app_smul]
  show ∃ c : Γ(W, O), IsUnit c ∧
      pair O (Scheme.Modules.trivializationGenerator M' tM)
        (Scheme.Modules.trivializationGenerator N' tN) =
        c • Scheme.Modules.trivializationGenerator P' tP
  have hN_basis : ∀ (V : W.Opens) (i : V ⟶ O),
      Function.Bijective fun r : Γ(W, V) =>
        r • N'.presheaf.map i.op (Scheme.Modules.trivializationGenerator N' tN) := by
    intro V i
    have hfun : (fun r : Γ(W, V) =>
        r • N'.presheaf.map i.op (Scheme.Modules.trivializationGenerator N' tN)) =
        (Scheme.Modules.trivializationCoordinate N' tN i).symm := by
      funext r
      apply (Scheme.Modules.trivializationCoordinate N' tN i).injective
      rw [map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    rw [hfun]
    exact (Scheme.Modules.trivializationCoordinate N' tN i).symm.bijective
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
      (Scheme.Modules.tmulRight M' (Scheme.Modules.trivializationGenerator N' tN)) :=
    Scheme.Modules.bijective_tmulRight M' (Scheme.Modules.trivializationGenerator N' tN) hN_basis
  have hEP_bij : Function.Bijective (eP.hom.app O) := by
    have : IsIso ((Scheme.Modules.sectionsFunctor O).map eP.hom) :=
      ((Scheme.Modules.sectionsFunctor O).mapIso eP).isIso_hom
    exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor O).map eP.hom)
  let c : Γ(W, O) := Scheme.Modules.trivializationCoordinate P' tP (𝟙 O)
    (pair O (Scheme.Modules.trivializationGenerator M' tM)
      (Scheme.Modules.trivializationGenerator N' tN))
  have hc_eq : pair O (Scheme.Modules.trivializationGenerator M' tM)
      (Scheme.Modules.trivializationGenerator N' tN) =
      c • Scheme.Modules.trivializationGenerator P' tP := by
    have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      P' tP (𝟙 O) (pair O (Scheme.Modules.trivializationGenerator M' tM)
        (Scheme.Modules.trivializationGenerator N' tN))
    simpa [c] using h
  have hComp_bij : Function.Bijective fun r : Γ(W, O) => r * c := by
    have hfun : (fun r : Γ(W, O) => r * c) =
        (Scheme.Modules.trivializationCoordinate P' tP (𝟙 O)) ∘
          (eP.hom.app O) ∘
          (Scheme.Modules.tmulRight M' (Scheme.Modules.trivializationGenerator N' tN)) ∘
          (fun r : Γ(W, O) => r • Scheme.Modules.trivializationGenerator M' tM) := by
      funext r
      dsimp only [Function.comp_apply]
      change r * c = Scheme.Modules.trivializationCoordinate P' tP (𝟙 O)
        (pair O (r • Scheme.Modules.trivializationGenerator M' tM)
          (Scheme.Modules.trivializationGenerator N' tN))
      rw [hpair_smul_left, map_smul, smul_eq_mul]
    rw [hfun]
    exact (Scheme.Modules.trivializationCoordinate P' tP (𝟙 O)).bijective.comp
      (hEP_bij.comp (hTmul_bij.comp hM_bij))
  obtain ⟨r, hr⟩ := hComp_bij.surjective (1 : Γ(W, O))
  exact ⟨c, ⟨⟨c, r, (mul_comm c r).trans hr, hr⟩, rfl⟩, hc_eq⟩

/-- At a point `x` of dimension `n + 1`, the difference of the components of the cap products
with `c₁(M ⊗ N)`, `c₁(M)` and `c₁(N)` is the pushforward of a principal cycle on the reduced
closure `W_x` of `x`. -/
private lemma exists_map_div_eq_chernCapComponent_sub
    (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M N : InvertibleSheaf X) {n : ℤ} {x : X} (hx : x ∈ pointsOfDimension X (n + 1)) :
    ∃ g : (cycleComponent X x).functionFieldˣ,
      (chernCapComponent (InvertibleSheaf.tensorProduct M N).obj x -
        chernCapComponent M.obj x - chernCapComponent N.obj x : AlgebraicCycle X ℤ) =
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div g) := by
  classical
  haveI := (InvertibleSheaf.tensorProduct M N).property
  haveI := M.property
  haveI := N.property
  let W := cycleComponent X x
  let ι := cycleComponentι X x
  let MW : InvertibleSheaf W := (InvertibleSheaf.pullback ι).obj M
  let NW : InvertibleSheaf W := (InvertibleSheaf.pullback ι).obj N
  let M' : W.Modules := (Scheme.Modules.pullback ι).obj M.obj
  let N' : W.Modules := (Scheme.Modules.pullback ι).obj N.obj
  let P' : W.Modules := (Scheme.Modules.pullback ι).obj (InvertibleSheaf.tensorProduct M N).obj
  let eP : M' ⊗ N' ≅ P' :=
    (InvertibleSheaf.tensorProductObjIso MW NW).symm ≪≫
      (SheafOfModules.isInvertible W).ι.mapIso (InvertibleSheaf.pullbackTensorProductIso ι M N).symm
  let pair : ∀ (O : W.Opens), Γ(M', O) → Γ(N', O) → Γ(P', O) := fun O a b =>
    (eP.hom.app O) (Scheme.Modules.tmulRight M' b a)
  have hpair_smul_left : ∀ (O : W.Opens) (r : Γ(W, O)) (a : Γ(M', O)) (b : Γ(N', O)),
      pair O (r • a) b = r • pair O a b := fun O r a b => by
    dsimp only [pair]; rw [map_smul, Scheme.Modules.Hom.app_smul]
  have hpair_smul_right : ∀ (O : W.Opens) (r : Γ(W, O)) (a : Γ(M', O)) (b : Γ(N', O)),
      pair O a (r • b) = r • pair O a b := fun O r a b => by
    dsimp only [pair]; rw [Scheme.Modules.tmulRight_smul, Scheme.Modules.Hom.app_smul]
  have hpair_res : ∀ {O₁ O₂ : W.Opens} (j : O₁ ⟶ O₂) (a : Γ(M', O₂)) (b : Γ(N', O₂)),
      pair O₁ (M'.presheaf.map j.op a) (N'.presheaf.map j.op b) =
        P'.presheaf.map j.op (pair O₂ a b) := fun j a b => by
    dsimp only [pair]
    rw [← Scheme.Modules.map_tmulRight (F := M') j b a]
    exact ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
      eP.hom).naturality_apply j.op (Scheme.Modules.tmulRight M' b a)
  have hpair_unit : ∀ (O : W.Opens)
      (tM : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M'.over O)
      (tN : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ N'.over O)
      (tP : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ P'.over O),
      ∃ c : Γ(W, O), IsUnit c ∧
        pair O (Scheme.Modules.trivializationGenerator M' tM)
          (Scheme.Modules.trivializationGenerator N' tN) =
          c • Scheme.Modules.trivializationGenerator P' tP :=
    fun O tM tN tP => tmulRight_trivializationGenerator_isUnit M' N' P' eP O tM tN tP
  -- Restrict dense opens `UM, UN, UP` to `U = UM ⊓ UN ⊓ UP`.
  have hExM := TauCeti.SheafOfModules.exists_dense_open_trivialization M'
  have hExN := TauCeti.SheafOfModules.exists_dense_open_trivialization N'
  have hExP := TauCeti.SheafOfModules.exists_dense_open_trivialization P'
  let UM := hExM.choose; let hUM := hExM.choose_spec.2.1; let sM0 := hExM.choose_spec.2.2.some
  let UN := hExN.choose; let hUN := hExN.choose_spec.2.1; let sN0 := hExN.choose_spec.2.2.some
  let UP := hExP.choose; let hUP := hExP.choose_spec.2.1; let sP0 := hExP.choose_spec.2.2.some
  let U : W.Opens := UM ⊓ UN ⊓ UP
  have hUMN : Dense ((UM ⊓ UN : W.Opens) : Set W) := hUM.inter_of_isOpen_right hUN UN.isOpen
  have hU_dense : Dense (U : Set W) := hUMN.inter_of_isOpen_right hUP UP.isOpen
  have hU_nonempty : Nonempty U := hU_dense.nonempty.to_subtype
  let restr : ∀ {Q : W.Modules} {O₁ O₂ : W.Opens} (j : O₁ ⟶ O₂),
      (_root_.SheafOfModules.free (R := W.ringCatSheaf.over O₂) PUnit ≅ Q.over O₂) →
      (_root_.SheafOfModules.free (R := W.ringCatSheaf.over O₁) PUnit ≅ Q.over O₁) :=
    fun {Q} {_ _} j t =>
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := W.ringCatSheaf) j).symm ≪≫
        (_root_.SheafOfModules.overMap W.ringCatSheaf j).mapIso t ≪≫
        (_root_.SheafOfModules.overFunctorMap W.ringCatSheaf j).app Q
  let sM := restr (homOfLE (inf_le_left.trans inf_le_left) : U ⟶ UM) sM0
  let sN := restr (homOfLE (inf_le_left.trans inf_le_right) : U ⟶ UN) sN0
  let sP := restr (homOfLE inf_le_right : U ⟶ UP) sP0
  obtain ⟨cU, hcU_unit, hcU_eq⟩ := hpair_unit U sM sN sP
  let fU : W.functionFieldˣ := (hcU_unit.map (W.germToFunctionField U).hom).unit
  let cM : W.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit M' sM hU_dense sM
  let cN : W.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit N' sN hU_dense sN
  let cP : W.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit P' sP hU_dense sP
  have hDivRel : HodgeAtoms.Chow.rationalSectionDivisor P' sP hU_dense -
      (HodgeAtoms.Chow.rationalSectionDivisor M' sM hU_dense +
        HodgeAtoms.Chow.rationalSectionDivisor N' sN hU_dense) =
      AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹) := by
    ext w
    obtain ⟨VM, tM0, hwM⟩ := Scheme.Modules.exists_mem_trivialization M' w
    obtain ⟨VN, tN0, hwN⟩ := Scheme.Modules.exists_mem_trivialization N' w
    obtain ⟨VP, tP0, hwP⟩ := Scheme.Modules.exists_mem_trivialization P' w
    let V : W.Opens := VM ⊓ VN ⊓ VP
    have hwV : w ∈ V := ⟨⟨hwM, hwN⟩, hwP⟩
    have : Nonempty V := ⟨⟨w, hwV⟩⟩
    have : Nonempty (V ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
      (hU_dense.inter_open_nonempty V V.isOpen ⟨w, hwV⟩)
    let tM := restr (homOfLE (inf_le_left.trans inf_le_left) : V ⟶ VM) tM0
    let tN := restr (homOfLE (inf_le_left.trans inf_le_right) : V ⟶ VN) tN0
    let tP := restr (homOfLE inf_le_right : V ⟶ VP) tP0
    rw [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
      Pi.sub_apply, Pi.add_apply, AlgebraicCycle.div_apply,
      HodgeAtoms.Chow.rationalSectionDivisor_apply P' sP hU_dense tP hwV,
      HodgeAtoms.Chow.rationalSectionDivisor_apply M' sM hU_dense tM hwV,
      HodgeAtoms.Chow.rationalSectionDivisor_apply N' sN hU_dense tN hwV]
    obtain ⟨u, hu, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      M' tM sM (homOfLE inf_le_left) (homOfLE inf_le_right)
    obtain ⟨v, hv, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      N' tN sN (homOfLE inf_le_left) (homOfLE inf_le_right)
    obtain ⟨p, hp, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      P' tP sP (homOfLE inf_le_left) (homOfLE inf_le_right)
    have hRat : ∀ (Q : W.Modules) [SheafOfModules.isInvertible W Q]
        (sQ : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ Q.over U)
        (tQ : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ Q.over V)
        (r : Γ(W, V ⊓ U)),
        Q.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op (Scheme.Modules.trivializationGenerator Q tQ) =
          r • Q.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (Scheme.Modules.trivializationGenerator Q sQ) →
        (Scheme.Modules.trivializationGeneratorRationalUnit Q sQ hU_dense tQ : W.functionField) =
          W.germToFunctionField (V ⊓ U) r *
            (Scheme.Modules.trivializationGeneratorRationalUnit Q sQ hU_dense sQ : W.functionField) := by
      intro Q _ sQ tQ r hr
      have h1 := congrArg (Scheme.Modules.rationalFunction Q sQ hU_dense (V ⊓ U)) hr
      rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
        Scheme.Modules.rationalFunction_map,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h1
      exact h1
    have hM := hRat M' sM tM u hu
    have hN := hRat N' sN tN v hv
    have hP := hRat P' sP tP p hp
    obtain ⟨cV, hcV_unit, hcV_eq⟩ := hpair_unit V tM tN tP
    have hRelSec :
        (W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV * p) •
          P'.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (Scheme.Modules.trivializationGenerator P' sP) =
        (u * v * W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU) •
          P'.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (Scheme.Modules.trivializationGenerator P' sP) := by
      have hL : P'.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
            (pair V (Scheme.Modules.trivializationGenerator M' tM)
              (Scheme.Modules.trivializationGenerator N' tN)) =
          (W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV * p) •
            P'.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (Scheme.Modules.trivializationGenerator P' sP) := by
        rw [hcV_eq, P'.map_smul, hp, smul_smul]
      have hR : P'.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
            (pair V (Scheme.Modules.trivializationGenerator M' tM)
              (Scheme.Modules.trivializationGenerator N' tN)) =
          (u * v * W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU) •
            P'.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (Scheme.Modules.trivializationGenerator P' sP) := by
        rw [← hpair_res, hu, hv, hpair_smul_left, hpair_smul_right, hpair_res, hcU_eq,
          P'.map_smul, smul_smul, smul_smul, mul_assoc]
      exact hL.symm.trans hR
    have hRel : W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV * p =
        u * v * W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU := by
      have h1 := congrArg (Scheme.Modules.trivializationCoordinate P' sP (homOfLE inf_le_right)) hRelSec
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, mul_one, mul_one] at h1
      exact h1
    have hGermRel : W.germToFunctionField V cV * W.germToFunctionField (V ⊓ U) p =
        W.germToFunctionField (V ⊓ U) u * W.germToFunctionField (V ⊓ U) v * (fU : W.functionField) := by
      have h1 := congrArg (W.germToFunctionField (V ⊓ U)) hRel
      rw [map_mul, map_mul, map_mul] at h1
      have hgV : W.germToFunctionField (V ⊓ U)
          (W.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op cV) = W.germToFunctionField V cV :=
        W.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint W) _ cV
      have hgU : W.germToFunctionField (V ⊓ U)
          (W.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op cU) = (fU : W.functionField) :=
        W.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint W) _ cU
      rw [hgV, hgU] at h1; exact h1
    have hOrd0 : W.ord (W.germToFunctionField V cV) w = 0 := Scheme.ord_of_isUnit hcV_unit hwV
    have hcV_ne : W.germToFunctionField V cV ≠ 0 := (hcV_unit.map (W.germToFunctionField V).hom).ne_zero
    have hu_ne : W.germToFunctionField (V ⊓ U) u ≠ 0 :=
      (u.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
    have hv_ne : W.germToFunctionField (V ⊓ U) v ≠ 0 :=
      (v.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
    have hp_ne : W.germToFunctionField (V ⊓ U) p ≠ 0 :=
      (p.isUnit.map (W.germToFunctionField (V ⊓ U)).hom).ne_zero
    have hOrdM := congrArg (fun z => W.ord z w) hM
    have hOrdN := congrArg (fun z => W.ord z w) hN
    have hOrdP := congrArg (fun z => W.ord z w) hP
    have hOrdEq := congrArg (fun z => W.ord z w) hGermRel
    rw [Scheme.ord_mul hu_ne (Units.ne_zero cM)] at hOrdM
    rw [Scheme.ord_mul hv_ne (Units.ne_zero cN)] at hOrdN
    rw [Scheme.ord_mul hp_ne (Units.ne_zero cP)] at hOrdP
    rw [Scheme.ord_mul hcV_ne hp_ne, hOrd0, zero_add,
      Scheme.ord_mul (mul_ne_zero hu_ne hv_ne) (Units.ne_zero fU),
      Scheme.ord_mul hu_ne hv_ne] at hOrdEq
    have h1 : ((fU⁻¹ * cM : W.functionFieldˣ) : W.functionField) ≠ 0 := Units.ne_zero _
    have h2 : ((fU⁻¹ * cM * cN : W.functionFieldˣ) : W.functionField) ≠ 0 := Units.ne_zero _
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      Units.val_mul, Scheme.ord_mul h2 (Units.ne_zero cP⁻¹),
      Units.val_mul, Scheme.ord_mul h1 (Units.ne_zero cN),
      Units.val_mul, Scheme.ord_mul (Units.ne_zero fU⁻¹) (Units.ne_zero cM),
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      Scheme.ord_inv, Scheme.ord_inv, Scheme.ord_inv, Scheme.ord_inv, Scheme.ord_inv]
    linarith
  -- The pushforward of the divisor difference is a principal cycle.
  have hMapRel : AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor P' sP hU_dense) -
      (AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor M' sM hU_dense) +
        AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor N' sN hU_dense)) =
      AlgebraicCycle.map ι height height (AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹)) := by
    ext y
    rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hy
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion, ← hDivRel]
      rfl
    · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy, add_zero, sub_self]
  -- The components are the pushforwards of the divisors of the sections chosen in their
  -- definition.
  have hCC : ∀ {L : X.Modules} [SheafOfModules.isInvertible X L],
      chernCapComponent L x = AlgebraicCycle.map (cycleComponentι X x) height height
        (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)
          (TauCeti.SheafOfModules.exists_dense_open_trivialization
            ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.2.some
          (TauCeti.SheafOfModules.exists_dense_open_trivialization
            ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.1) :=
    fun {_} {_} ↦ rfl
  -- Each chosen section differs from `sM`, `sN`, `sP` by a principal divisor.
  obtain ⟨uM, huM⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div
    ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj) sM hU_dense
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj)).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj)).choose_spec.2.1
  obtain ⟨uN, huN⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div
    ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj) sN hU_dense
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj)).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj)).choose_spec.2.1
  obtain ⟨uP, huP⟩ := HodgeAtoms.Chow.rationalSectionDivisor_eq_add_div
    ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj) sP hU_dense
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj)).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj)).choose_spec.2.1
  -- The same identity in the unabbreviated modules.
  have hMapRel' : AlgebraicCycle.map (cycleComponentι X x) height height
        (HodgeAtoms.Chow.rationalSectionDivisor
          ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj) sP hU_dense) -
      (AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj) sM hU_dense) +
        AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj) sN hU_dense)) =
      AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹)) :=
    hMapRel
  have h1 : AlgebraicCycle.map (cycleComponentι X x) height height
        (HodgeAtoms.Chow.rationalSectionDivisor
          ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj) sP hU_dense) =
      AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹)) +
        (AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj) sM hU_dense) +
        AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj) sN hU_dense)) :=
    sub_eq_iff_eq_add.mp hMapRel'
  have hmapdivinv : ∀ (v : (cycleComponent X x).functionFieldˣ),
      AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div (v⁻¹)) =
        -(AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div v)) := by
    intro v
    ext y
    rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply]
    by_cases hy : y ∈ Set.range (cycleComponentι X x)
    · obtain ⟨w, rfl⟩ := hy
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.div_apply, AlgebraicCycle.div_apply, Units.val_inv_eq_inv_val, Scheme.ord_inv]
    · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy, neg_zero]
  refine ⟨fU⁻¹ * cM * cN * cP⁻¹ * uP * (uM⁻¹ * uN⁻¹), ?_⟩
  have eP := hCC (L := (InvertibleSheaf.tensorProduct M N).obj)
  have eM := hCC (L := M.obj)
  have eN := hCC (L := N.obj)
  have iP : chernCapComponent (InvertibleSheaf.tensorProduct M N).obj x =
      AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor
            ((Scheme.Modules.pullback (cycleComponentι X x)).obj (InvertibleSheaf.tensorProduct M N).obj) sP hU_dense) +
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uP) := by
    rw [eP, huP, AlgebraicCycle.map_add]
  have iM : chernCapComponent M.obj x =
      AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj M.obj) sM hU_dense) +
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uM) := by
    rw [eM, huM, AlgebraicCycle.map_add]
  have iN : chernCapComponent N.obj x =
      AlgebraicCycle.map (cycleComponentι X x) height height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback (cycleComponentι X x)).obj N.obj) sN hU_dense) +
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uN) := by
    rw [eN, huN, AlgebraicCycle.map_add]
  have hrhs : AlgebraicCycle.map (cycleComponentι X x) height height
        (AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹ * uP * (uM⁻¹ * uN⁻¹))) =
      AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div (fU⁻¹ * cM * cN * cP⁻¹)) +
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uP) -
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uM) -
        AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div uN) := by
    simp only [AlgebraicCycle.div_mul, AlgebraicCycle.map_add]
    rw [hmapdivinv uM, hmapdivinv uN]
    abel
  rw [iP, iM, iN, h1, hrhs]
  abel

/-- `ChowGroup.chernCap` is additive under tensor product of invertible sheaves on a locally
Noetherian scheme of finite type over `k`. -/
@[blueprint "first_chern_cap_operator.tensor_product"]
lemma ChowGroup.chernCap_tensorProduct (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M N : InvertibleSheaf X) {n : ℤ} (β : ChowGroup X (n + 1)) :
    haveI := (InvertibleSheaf.tensorProduct M N).property
    haveI := M.property
    haveI := N.property
    HodgeAtoms.Chow.ChowGroup.chernCap k (InvertibleSheaf.tensorProduct M N).obj (n := n) β =
      HodgeAtoms.Chow.ChowGroup.chernCap k M.obj (n := n) β +
        HodgeAtoms.Chow.ChowGroup.chernCap k N.obj (n := n) β := by
  classical
  haveI := (InvertibleSheaf.tensorProduct M N).property
  haveI := M.property
  haveI := N.property
  obtain ⟨γ, rfl⟩ := cycleClass_surjective β
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
    HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  simp only [HodgeAtoms.Chow.cyclesChernCap, AddMonoidHom.comp_apply]
  rw [← map_add, cycleClass_eq_cycleClass_iff]
  -- The difference of the cap products is the cycle of the locally finite family of principal
  -- cycles assembled from the per-component identities.
  have hpt : ∀ j : ↥γ.val.support,
      ∃ g : (cycleComponent X j.1).functionFieldˣ,
        (chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 -
          chernCapComponent M.obj j.1 - chernCapComponent N.obj j.1 : AlgebraicCycle X ℤ) =
          AlgebraicCycle.map (cycleComponentι X j.1) height height (AlgebraicCycle.div g) :=
    fun j => exists_map_div_eq_chernCapComponent_sub k M N
      ((mem_cyclesOfDimension_iff.mp γ.2) (Function.mem_support.mpr j.2))
  choose g hg using hpt
  let F : RatEquivFamily X n := {
    ι := ↥γ.val.support
    W := fun j => cycleComponent X j.1
    i := fun j => cycleComponentι X j.1
    genericPoint_mem := fun j =>
      genericPoint_cycleComponent_mem_pointsOfDimension ((mem_cyclesOfDimension_iff.mp γ.2)
        (Function.mem_support.mpr j.2))
    r := fun j => (g j) ^ (γ.val j.1)
    locallyFinite := by
      intro z
      obtain ⟨t, ht, hfin⟩ :=
        γ.val.supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
      refine ⟨O, hO.mem_nhds hzO, ?_⟩
      have hsub : {j : ↥γ.val.support | (Set.range (cycleComponentι X j.1) ∩ O).Nonempty} ⊆
          Subtype.val ⁻¹' (t ∩ γ.val.support) := by
        intro j hj
        obtain ⟨y, hyRange, hyO⟩ := hj
        rw [AlgebraicGeometry.range_cycleComponentι] at hyRange
        have hspec : j.1 ⤳ y := specializes_iff_mem_closure.mpr hyRange
        exact ⟨hOt (hspec.mem_open hO hyO), j.2⟩
      exact (Set.Finite.preimage_embedding
        (Function.Embedding.subtype (fun x ↦ x ∈ γ.val.support)) hfin).subset hsub }
  refine mem_ratEquiv_iff.mpr ⟨F, ?_⟩
  rw [AddSubgroup.coe_sub, AddSubgroup.coe_add]
  have hcoeP : ((cyclesChernCapCycle k (InvertibleSheaf.tensorProduct M N).obj γ :
      cyclesOfDimension X n) : AlgebraicCycle X ℤ) =
      chernCapCycle (InvertibleSheaf.tensorProduct M N).obj γ.val := rfl
  have hcoeM : ((cyclesChernCapCycle k M.obj γ :
      cyclesOfDimension X n) : AlgebraicCycle X ℤ) =
      chernCapCycle M.obj γ.val := rfl
  have hcoeN : ((cyclesChernCapCycle k N.obj γ :
      cyclesOfDimension X n) : AlgebraicCycle X ℤ) =
      chernCapCycle N.obj γ.val := rfl
  rw [hcoeP, hcoeM, hcoeN]
  ext y
  have hfin : ∀ L : X.Modules, [SheafOfModules.isInvertible X L] →
      Function.HasFiniteSupport (fun x ↦ γ.val x * chernCapComponent L x y) := by
    intro L _
    have h1 : (Function.support fun x ↦ γ.val x • chernCapComponent L x y).Finite :=
      Set.finite_coe_iff.mpr (Function.locallyFinsupp.finite_support_apply
        (fun x ↦ γ.val x • chernCapComponent L x)
        (locallyFinite_support_smul_chernCapComponent L γ.val) y)
    have h2 : Function.support (fun x ↦ γ.val x • chernCapComponent L x y) =
        Function.support (fun x ↦ γ.val x * chernCapComponent L x y) := by
      ext x
      simpa [Function.mem_support, Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
        zsmul_eq_mul]
    show (Function.support fun x ↦ γ.val x * chernCapComponent L x y).Finite
    rw [← h2]
    exact h1
  have hsupM : (Function.support fun x ↦ γ.val x * chernCapComponent M.obj x y).Finite :=
    hfin M.obj
  have hsupN : (Function.support fun x ↦ γ.val x * chernCapComponent N.obj x y).Finite :=
    hfin N.obj
  have hfinMN : Function.HasFiniteSupport
      (fun x ↦ γ.val x * chernCapComponent M.obj x y + γ.val x * chernCapComponent N.obj x y) := by
    show (Function.support fun x ↦ γ.val x * chernCapComponent M.obj x y +
      γ.val x * chernCapComponent N.obj x y).Finite
    refine ((hsupM.union hsupN).subset fun x hx ↦ ?_)
    rw [Function.mem_support] at hx
    rw [Set.mem_union, Function.mem_support, Function.mem_support]
    by_contra h
    push_neg at h
    exact hx (by rw [h.1, h.2, add_zero])
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    chernCapCycle_apply, chernCapCycle_apply, chernCapCycle_apply,
    ← finsum_add_distrib (hfin M.obj) (hfin N.obj),
    ← finsum_sub_distrib (hfin (InvertibleSheaf.tensorProduct M N).obj) hfinMN]
  rw [RatEquivFamily.cycle_apply]
  rw [← finsum_mem_univ (fun x ↦ γ.val x * chernCapComponent (InvertibleSheaf.tensorProduct M N).obj x y -
    (γ.val x * chernCapComponent M.obj x y + γ.val x * chernCapComponent N.obj x y))]
  have hS := finsum_mem_inter_support_eq'
    (fun x ↦ γ.val x * chernCapComponent (InvertibleSheaf.tensorProduct M N).obj x y -
      (γ.val x * chernCapComponent M.obj x y + γ.val x * chernCapComponent N.obj x y))
    Set.univ γ.val.support (fun x hx => by
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      by_contra h
      have h0 : γ.val x = 0 := by simpa using h
      exact hx (by simp [h0]))
  rw [hS, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun j => ?_
  have hco : (chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 -
      chernCapComponent M.obj j.1 - chernCapComponent N.obj j.1 : AlgebraicCycle X ℤ) y =
      (AlgebraicCycle.map (cycleComponentι X j.1) height height (AlgebraicCycle.div (g j))) y :=
    congrArg (fun C : AlgebraicCycle X ℤ ↦ C y) (hg j)
  rw [RatEquivFamily.component_def]
  show (AlgebraicCycle.map (cycleComponentι X j.1) height height
      (AlgebraicCycle.div ((g j) ^ (γ.val j.1)))) y =
    γ.val j.1 * chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 y -
      (γ.val j.1 * chernCapComponent M.obj j.1 y + γ.val j.1 * chernCapComponent N.obj j.1 y)
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply] at hco
  by_cases hy : y ∈ Set.range (cycleComponentι X j.1)
  · obtain ⟨w, rfl⟩ := hy
    have hrw : γ.val j.1 * chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 (cycleComponentι X j.1 w) -
        (γ.val j.1 * chernCapComponent M.obj j.1 (cycleComponentι X j.1 w) +
          γ.val j.1 * chernCapComponent N.obj j.1 (cycleComponentι X j.1 w)) =
        γ.val j.1 * (chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 (cycleComponentι X j.1 w) -
          chernCapComponent M.obj j.1 (cycleComponentι X j.1 w) -
          chernCapComponent N.obj j.1 (cycleComponentι X j.1 w)) := by ring
    rw [hrw, hco, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.div_apply, AlgebraicCycle.div_apply, Units.val_zpow_eq_zpow_val, Scheme.ord_zpow]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy]
    have hrw : γ.val j.1 * chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 y -
        (γ.val j.1 * chernCapComponent M.obj j.1 y + γ.val j.1 * chernCapComponent N.obj j.1 y) =
        γ.val j.1 * (chernCapComponent (InvertibleSheaf.tensorProduct M N).obj j.1 y -
          chernCapComponent M.obj j.1 y - chernCapComponent N.obj j.1 y) := by ring
    rw [hrw, hco, AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy, mul_zero]

end HodgeAtoms.Chow
