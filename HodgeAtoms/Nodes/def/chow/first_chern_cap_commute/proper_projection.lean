module

import HodgeAtoms.Nodes.def.chow.first_chern_cap_commute.normal_case
public import TauCeti.AlgebraicGeometry.Chow.Pushforward

import HodgeAtoms.Nodes.def.chow.pushforward_div_dimension_drop
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.fibre
import HodgeAtoms.Nodes.def.chow.rational_section_divisor_mul
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.LocallyFinite.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Proper pushforward projection formula and reduction to normal schemes

We prove the projection formula for `c₁(N) ∩ -` along a proper morphism `p : Z ⟶ X` over a field
`k`, the pushforward formula for pulled-back rational sections along a proper dominant morphism of
the same dimension (modulo principal divisors), and combine these with the normal case
(`cyclesChernCap_rationalSectionDivisor_comm_of_isNormal` and
`cyclesChernCap_div_eq_zero_of_isNormal`) via normalization to deduce commutativity of first Chern
classes on divisors on any integral scheme locally of finite type over `k`.
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Chow.FirstChernCapCommute

/-- Transporting a rational section across an isomorphism of invertible sheaves `M₁ ≅ M₂` changes
its `rationalSectionDivisor` by a principal divisor (zero when `rationalFunction` is normalized). -/
private lemma exists_rationalSectionDivisor_comp_iso_eq_add_div {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W]
    [IsLocallyNoetherian W] {M₁ M₂ : W.Modules} [SheafOfModules.isInvertible W M₁]
    [SheafOfModules.isInvertible W M₂] (φ : M₁ ≅ M₂) {U : W.Opens}
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M₁.over U)
    (hU : Dense (U : Set W)) :
    ∃ c : W.functionFieldˣ,
      rationalSectionDivisor M₂ (e ≪≫ (SheafOfModules.overFunctor W.ringCatSheaf U).mapIso φ) hU =
        rationalSectionDivisor M₁ e hU + AlgebraicCycle.div c := by
  have : Nonempty U := hU.nonempty.to_subtype
  let e' : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M₂.over U :=
    e ≪≫ (SheafOfModules.overFunctor W.ringCatSheaf U).mapIso φ
  -- For any local trivialization `a` of `M₁` on `O` and `a'` of `M₂` on `O`, `φ.hom.app O (gen a)`
  -- is a unit multiple of `gen a'`.
  have hgen_unit : ∀ {O : W.Opens}
      (a : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M₁.over O)
      (a' : _root_.SheafOfModules.free (R := W.ringCatSheaf.over O) PUnit ≅ M₂.over O),
      ∃ r : Γ(W, O)ˣ, φ.hom.app O (trivializationGenerator M₁ a) =
        (r : Γ(W, O)) • trivializationGenerator M₂ a' := by
    intro O a a'
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M₂ a' (𝟙 O)
      (φ.hom.app O (trivializationGenerator M₁ a))
    rw [op_id, M₂.presheaf.map_id, ConcreteCategory.id_apply] at hr
    obtain ⟨s, hs, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M₁ a (𝟙 O)
      (φ.inv.app O (trivializationGenerator M₂ a'))
    rw [op_id, M₁.presheaf.map_id, ConcreteCategory.id_apply] at hs
    have hmul : (r * s) • trivializationGenerator M₁ a = (1 : Γ(W, O)) • trivializationGenerator M₁ a := by
      have hid : φ.inv.app O (φ.hom.app O (trivializationGenerator M₁ a)) = trivializationGenerator M₁ a := by
        have h1 := congrArg (fun ψ => ψ.app O (trivializationGenerator M₁ a)) φ.hom_inv_id
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h1
        exact h1
      rw [mul_smul, ← hs, ← φ.inv.app_smul, ← hr, hid, one_smul]
    obtain ⟨_, -, huniq⟩ := existsUnique_eq_smul_map_trivializationGenerator M₁ a (𝟙 O)
      (trivializationGenerator M₁ a)
    rw [op_id, M₁.presheaf.map_id, ConcreteCategory.id_apply] at huniq
    have hrs : r * s = 1 := (huniq (r * s) (by dsimp only; rw [hmul, one_smul])).trans
      (huniq 1 (one_smul _ _).symm).symm
    exact ⟨Units.mkOfMulEqOne r s hrs, hr⟩
  obtain ⟨rU, hrU⟩ := hgen_unit e e'
  let c₁ : W.functionFieldˣ := trivializationGeneratorRationalUnit M₁ e hU e
  let c₂ : W.functionFieldˣ :=
    Units.map (W.germToFunctionField U).hom.toMonoidHom rU *
      trivializationGeneratorRationalUnit M₂ e' hU e'
  refine ⟨c₁ * c₂⁻¹, ?_⟩
  ext x
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M₁ x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let t' : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M₂.over V :=
    t ≪≫ (SheafOfModules.overFunctor W.ringCatSheaf V).mapIso φ
  obtain ⟨rV, hrV⟩ := hgen_unit t t'
  have hVU : Nonempty (V ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp ‹_›))
  obtain ⟨u, hu, -⟩ := existsUnique_map_trivializationGenerator_eq_smul M₁ t e
    (homOfLE inf_le_left) (homOfLE inf_le_right)
  have hu' : M₂.presheaf.map (homOfLE inf_le_left).op ((rV : Γ(W, V)) • trivializationGenerator M₂ t') =
      (u : Γ(W, V ⊓ U)) •
        M₂.presheaf.map (homOfLE inf_le_right).op ((rU : Γ(W, U)) • trivializationGenerator M₂ e') := by
    rw [← hrV, ← hrU]
    have hnat₁ : M₂.presheaf.map (homOfLE inf_le_left).op (φ.hom.app V (trivializationGenerator M₁ t)) =
        φ.hom.app (V ⊓ U) (M₁.presheaf.map (homOfLE inf_le_left).op (trivializationGenerator M₁ t)) :=
      (φ.hom.mapPresheaf.naturality_apply (homOfLE inf_le_left).op _).symm
    have hnat₂ : M₂.presheaf.map (homOfLE inf_le_right).op (φ.hom.app U (trivializationGenerator M₁ e)) =
        φ.hom.app (V ⊓ U) (M₁.presheaf.map (homOfLE inf_le_right).op (trivializationGenerator M₁ e)) :=
      (φ.hom.mapPresheaf.naturality_apply (homOfLE inf_le_right).op _).symm
    rw [hnat₁, hnat₂, hu, φ.hom.app_smul]
  have hrat₁ := congrArg (rationalFunction M₁ e hU (V ⊓ U)) hu
  rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
    ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hrat₁
  have hrat₂ := congrArg (rationalFunction M₂ e' hU (V ⊓ U)) hu'
  rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
    rationalFunction_smul, rationalFunction_smul,
    ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hrat₂
  let uW : W.functionFieldˣ := Units.map (W.germToFunctionField (V ⊓ U)).hom.toMonoidHom u
  let rVW : W.functionFieldˣ := Units.map (W.germToFunctionField V).hom.toMonoidHom rV
  have h1 : trivializationGeneratorRationalUnit M₁ e hU t = uW * c₁ := Units.ext hrat₁
  have h2 : rVW * trivializationGeneratorRationalUnit M₂ e' hU t' = uW * c₂ := by
    apply Units.ext
    simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      rVW, uW, c₂] using hrat₂
  have h2' : (trivializationGeneratorRationalUnit M₂ e' hU t')⁻¹ =
      rVW * ((uW * c₁)⁻¹ * (c₁ * c₂⁻¹)) := by
    have hmul : (trivializationGeneratorRationalUnit M₂ e' hU t')⁻¹ = rVW * (uW * c₂)⁻¹ := by
      rw [← h2, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    rw [hmul]
    congr 1
    rw [mul_inv_rev uW c₂, mul_inv_rev uW c₁, mul_comm c₁⁻¹ uW⁻¹, mul_assoc,
      ← mul_assoc c₁⁻¹, inv_mul_cancel, one_mul, mul_comm]
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply,
    rationalSectionDivisor_apply M₂ e' hU t' hxV, rationalSectionDivisor_apply M₁ e hU t hxV,
    h2', h1, Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
    Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]
  have hrV_ord : W.ord (rVW : W.functionField) x = 0 := Scheme.ord_of_isUnit rV.isUnit hxV
  rw [hrV_ord, zero_add]

/-- **Pushforward of a pulled-back rational section divisor (modulo a principal divisor):**
for a proper dominant morphism `π : W ⟶ T` over `k` of integral schemes locally of finite type
over `k` of the same dimension, an invertible sheaf `M` on `T`, and a rational section `e` of `M`
on a dense open `U`, pushing forward `div_{π^* M}` of the pullback of `e` (`unitIsoRestrictPullback`)
along `π` gives `[K(W) : K(T)] • div_M(e) + div(f_err)` for an explicit unit `f_err ∈ K(T)ˣ`. -/
theorem map_rationalSectionDivisor_pullbackTriv_eq_add_div (k : Type u) [Field k]
    {W T : Scheme.{u}} [W.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (T ↘ Spec (.of k))]
    [AlgebraicGeometry.IsIntegral W] [AlgebraicGeometry.IsIntegral T]
    (π : W ⟶ T) [π.IsOver (Spec (.of k))] [IsProper π] [IsDominant π]
    (hdim : topologicalKrullDim W = topologicalKrullDim T)
    (M : T.Modules) [SheafOfModules.isInvertible T M]
    {U : T.Opens}
    (e : _root_.SheafOfModules.free (R := T.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set T)) :
    letI : Algebra T.functionField W.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of k))
    have hU' : Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) :=
      (π ⁻¹ᵁ U).isOpen.dense ⟨genericPoint W, by
        change π (genericPoint W) ∈ U
        rw [π.genericPoint_eq_of_isDominant]
        have : Nonempty U := hU.nonempty.to_subtype
        exact Scheme.genericPoint_mem U⟩
    ∃ f_err : T.functionFieldˣ,
      AlgebraicCycle.map π height height
          (rationalSectionDivisor ((Scheme.Modules.pullback π).obj M) (
              (overIsoFreeOfRestrictIsoFree _ _
                ((unitIsoRestrictPullback π le_rfl
                    (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
                  (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU') =
        (Module.finrank T.functionField W.functionField : ℤ) • rationalSectionDivisor M e hU +
          AlgebraicCycle.div f_err := by
  let : Algebra T.functionField W.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of k))
  have hU_ne : Nonempty U := hU.nonempty.to_subtype
  have hgenU : genericPoint W ∈ π ⁻¹ᵁ U := by
    change π (genericPoint W) ∈ U
    rw [π.genericPoint_eq_of_isDominant]
    exact Scheme.genericPoint_mem U
  have hU' : Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) := (π ⁻¹ᵁ U).isOpen.dense ⟨genericPoint W, hgenU⟩
  have hU'_ne : Nonempty (π ⁻¹ᵁ U : W.Opens) := ⟨⟨genericPoint W, hgenU⟩⟩
  let d : ℕ := Module.finrank T.functionField W.functionField
  let cT : T.functionFieldˣ := trivializationGeneratorRationalUnit M e hU e
  let cW : W.functionFieldˣ :=
    pullbackUnitSectionRationalUnit π M ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback π le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' e
  let nm : W.functionFieldˣ →* T.functionFieldˣ :=
    Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField)
  refine ⟨cT ^ d * (nm cW)⁻¹, ?_⟩
  ext x
  obtain ⟨O, t, hxO⟩ := exists_mem_trivialization M x
  have hO_ne : Nonempty O := ⟨⟨x, hxO⟩⟩
  let O' : T.Opens := O ⊓ U
  have hO'_ne : Nonempty O' := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty O O.isOpen (Opens.nonempty_coeSort.mp hO_ne))
  have hgenO' : genericPoint W ∈ π ⁻¹ᵁ O' := by
    change π (genericPoint W) ∈ O'
    rw [π.genericPoint_eq_of_isDominant]
    exact Scheme.genericPoint_mem O'
  have hπO'_ne : Nonempty (π ⁻¹ᵁ O' : W.Opens) := ⟨⟨genericPoint W, hgenO'⟩⟩
  have hπO_ne : Nonempty (π ⁻¹ᵁ O : W.Opens) := ⟨⟨genericPoint W, hgenO'.1⟩⟩
  obtain ⟨u, hu, -⟩ := existsUnique_map_trivializationGenerator_eq_smul M t e
    (homOfLE inf_le_left) (homOfLE inf_le_right)
  let uT : T.functionFieldˣ := Units.map (T.germToFunctionField O').hom.toMonoidHom u
  have hT_unit : trivializationGeneratorRationalUnit M e hU t = uT * cT := by
    have hrat := congrArg (rationalFunction M e hU O') hu
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hrat
    exact Units.ext hrat
  have hW_unit : pullbackUnitSectionRationalUnit π M ((overIsoFreeOfRestrictIsoFree _ _
    ((unitIsoRestrictPullback π le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' t =
      Units.map (Scheme.Hom.functionFieldMap π).hom.toMonoidHom uT * cW := by
    have hpb := pullbackUnitSection_transition_unit π M (homOfLE inf_le_left) (homOfLE inf_le_right)
      (trivializationGenerator M t) (trivializationGenerator M e) u.val hu
    have hrat := congrArg (rationalFunction ((Scheme.Modules.pullback π).obj M)
      ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback π le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' (π ⁻¹ᵁ O')) hpb
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_pullbackUnitSectionRationalUnit, ← coe_pullbackUnitSectionRationalUnit] at hrat
    apply Units.ext
    rw [hrat]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, uT, cW]
    congr 1
    exact (congrArg (fun f => f.hom u.val) (Scheme.Hom.germToFunctionField_functionFieldMap π O')).symm
  -- Compare fiber values over `x ∈ O`!
  let rW : W.functionFieldˣ := (Units.map (Scheme.Hom.functionFieldMap π).hom.toMonoidHom uT * cW)⁻¹
  have hfib : ∀ w ∈ π ⁻¹' {x},
      rationalSectionDivisor ((Scheme.Modules.pullback π).obj M) ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback π le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' w =
        AlgebraicCycle.div rW w := by
    intro w hw
    have hwO : w ∈ π ⁻¹ᵁ O := by
      change π w ∈ O
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
      rwa [hw]
    rw [rationalSectionDivisor_apply _ ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback π le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback π le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hwO,
      ← ord_inv_pullbackUnitSectionRationalUnit_eq π M ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback π le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU' t hwO,
      hW_unit, AlgebraicCycle.div_apply]
  have hmap_eq : AlgebraicCycle.map π height height
        (rationalSectionDivisor ((Scheme.Modules.pullback π).obj M) (
            (overIsoFreeOfRestrictIsoFree _ _
              ((unitIsoRestrictPullback π le_rfl
                  (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
                (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hU') x =
      AlgebraicCycle.map π height height (AlgebraicCycle.div rW) x := by
    rw [AlgebraicCycle.map_height_apply k, AlgebraicCycle.map_height_apply k]
    exact finsum_mem_congr rfl fun w hw => by rw [hfib w hw]
  rw [hmap_eq, HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm k π hdim rW]
  -- Compute `nm rW = (uT⁻¹) ^ d * (nm cW)⁻¹`!
  have hnm : nm rW = (uT⁻¹) ^ d * (nm cW)⁻¹ := by
    dsimp only [rW, nm]
    rw [mul_inv_rev, map_mul, map_inv, map_inv, mul_comm]
    congr 1
    have halg : (Algebra.norm T.functionField) ((Scheme.Hom.functionFieldMap π).hom uT.val) = uT.val ^ d := by
      change Algebra.norm T.functionField (algebraMap T.functionField W.functionField uT.val) = _
      exact Algebra.norm_algebraMap uT.val
    apply Units.ext
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, inv_pow, halg]
  change AlgebraicCycle.div (nm rW) x = _
  rw [hnm, Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_zsmul,
    Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
    rationalSectionDivisor_apply M e hU t hxO, hT_unit,
    AlgebraicCycle.div_apply, AlgebraicCycle.div_apply,
    Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
    Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
    mul_inv_rev, Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]
  simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Scheme.ord_pow, Scheme.ord_inv,
    Int.cast_id]
  dsimp only [d]
  ring

/-- For a proper morphism `p : Z ⟶ X` over `k` and a point `y : Z` with `height (p y) = height y`,
the canonical lift `π : cycleComponent Z y ⟶ cycleComponent X (p y)` has function-field degree
`Module.finrank (cycleComponent X (p y)).functionField (cycleComponent Z y).functionField = p.residueDegree y`. -/
private lemma finrank_cycleComponent_eq_residueDegree {Z X : Scheme.{u}}
    (p : Z ⟶ X) (y : Z) (π : cycleComponent Z y ⟶ cycleComponent X (p y))
    (hπ : π ≫ cycleComponentι X (p y) = cycleComponentι Z y ≫ p) [IsDominant π] :
    letI : Algebra (cycleComponent X (p y)).functionField (cycleComponent Z y).functionField :=
      (Scheme.Hom.functionFieldMap π).hom.toAlgebra
    Module.finrank (cycleComponent X (p y)).functionField (cycleComponent Z y).functionField =
      p.residueDegree y := by
  let W := cycleComponent Z y
  let T := cycleComponent X (p y)
  let iW := cycleComponentι Z y
  let iT := cycleComponentι X (p y)
  let ξW := genericPoint W
  let ξT := genericPoint T
  have hiW : iW ξW = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have hiT : iT ξT = p y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (p y)
  have hπξ : π ξW = ξT := π.genericPoint_eq_of_isDominant
  let : Algebra T.functionField W.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
  -- Compare `π.functionFieldMap` with `p.residueFieldMap y` via the residue/function-field isos!
  have hW_iso : IsIso (W.residue ξW) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(W.residue ξW).hom.injective, W.residue_surjective ξW⟩
  have hT_iso : IsIso (T.residue ξT) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(T.residue ξT).hom.injective, T.residue_surjective ξT⟩
  have : IsIso (iT.residueFieldMap ξT) :=
    Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks iT ξT
  have : IsIso (iW.residueFieldMap ξW) :=
    Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks iW ξW
  let eT : X.residueField (p y) ≃+* T.functionField :=
    ((X.residueFieldCongr hiT).symm ≪≫ asIso (iT.residueFieldMap ξT) ≪≫
      (asIso (T.residue ξT)).symm).commRingCatIsoToRingEquiv
  let eW : Z.residueField y ≃+* W.functionField :=
    ((Z.residueFieldCongr hiW).symm ≪≫ asIso (iW.residueFieldMap ξW) ≪≫
      (asIso (W.residue ξW)).symm).commRingCatIsoToRingEquiv
  -- Commutative square: `eW ∘ p.residueFieldMap y = π.functionFieldMap ∘ eT`.
  have hcomm : ∀ x : X.residueField (p y),
      eW ((p.residueFieldMap y).hom x) = (Scheme.Hom.functionFieldMap π).hom (eT x) := by
    -- Residue field square:
    have hres_sq : (X.residueFieldCongr hiT).inv ≫ iT.residueFieldMap ξT ≫
          (T.residueFieldCongr hπξ).inv ≫ π.residueFieldMap ξW =
        p.residueFieldMap y ≫ (Z.residueFieldCongr hiW).inv ≫ iW.residueFieldMap ξW := by
      have haux : ∀ (f g : W ⟶ X) (hfg : f = g) (hf : f ξW = p y),
          (X.residueFieldCongr (show g ξW = p y from hfg ▸ hf)).inv ≫ g.residueFieldMap ξW =
          (X.residueFieldCongr hf).inv ≫ f.residueFieldMap ξW := by
        rintro f _ rfl _; rfl
      have h1 : (π ≫ iT) ξW = p y := by change iT (π ξW) = p y; rw [hπξ, hiT]
      have h2 : (X.residueFieldCongr h1).inv ≫ (π ≫ iT).residueFieldMap ξW =
          (X.residueFieldCongr hiT).inv ≫ iT.residueFieldMap ξT ≫
            (T.residueFieldCongr hπξ).inv ≫ π.residueFieldMap ξW := by
        have haux2 : ∀ {t : T} (ht : π ξW = t) (hjt : iT t = p y),
            (X.residueFieldCongr (show (π ≫ iT) ξW = p y from by change iT (π ξW) = _; rw [ht, hjt])).inv ≫
              (π ≫ iT).residueFieldMap ξW =
            (X.residueFieldCongr hjt).inv ≫ iT.residueFieldMap t ≫
              (T.residueFieldCongr ht).inv ≫ π.residueFieldMap ξW := by
          rintro _ rfl hjt
          simp only [Scheme.residueFieldMap_comp, Scheme.residueFieldCongr_refl, Iso.refl_inv]
          rfl
        exact haux2 hπξ hiT
      have h3 : (X.residueFieldCongr (show (iW ≫ p) ξW = p y from congrArg p hiW)).inv ≫
            (iW ≫ p).residueFieldMap ξW =
          p.residueFieldMap y ≫ (Z.residueFieldCongr hiW).inv ≫ iW.residueFieldMap ξW := by
        have haux3 : ∀ {u : Z} (hu : iW ξW = u),
            (X.residueFieldCongr (show (iW ≫ p) ξW = p u from congrArg p hu)).inv ≫
              (iW ≫ p).residueFieldMap ξW =
            p.residueFieldMap u ≫ (Z.residueFieldCongr hu).inv ≫ iW.residueFieldMap ξW := by
          rintro _ rfl
          simp only [Scheme.residueFieldMap_comp, Scheme.residueFieldCongr_refl, Iso.refl_inv,
            Category.id_comp]
          rfl
        exact haux3 hiW
      rw [← h2, ← haux (π ≫ iT) (iW ≫ p) hπ h1, h3]
    -- Function-field / residue-field square for `π`:
    have hsq_ff : T.residue ξT ≫ (T.residueFieldCongr hπξ).inv ≫ π.residueFieldMap ξW =
        (Scheme.Hom.functionFieldMap π) ≫ W.residue ξW := by
      have h1 : (T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom ≫ π.stalkMap ξW =
          (Scheme.Hom.functionFieldMap π) := by
        apply CommRingCat.hom_ext
        ext a
        have ha := Scheme.Hom.functionFieldMap_algebraMap_stalk π ξW
          ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom a)
        have halg_W : ∀ b : W.presheaf.stalk ξW,
            (W.presheaf.stalkSpecializes (genericPoint_specializes ξW)).hom b = b := fun b =>
          congrArg (fun (f : W.presheaf.stalk ξW ⟶ W.presheaf.stalk ξW) => f.hom b)
            (TopCat.Presheaf.stalkSpecializes_refl W.presheaf ξW)
        have halg_T : algebraMap (T.presheaf.stalk (π ξW)) T.functionField
            ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom a) = a := by
          rw [RingHom.algebraMap_toAlgebra]
          have haux_T : ∀ {t : T} (ht : π ξW = t) (y : T.presheaf.stalk t) (hsp : t ⤳ π ξW),
              (T.presheaf.stalkSpecializes hsp).hom ((T.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom y) = y := by
            rintro _ rfl y hsp; simp
          exact haux_T hπξ a (genericPoint_specializes (π ξW))
        rw [halg_T] at ha
        change (Scheme.Hom.functionFieldMap π).hom a =
          (W.presheaf.stalkSpecializes (genericPoint_specializes ξW)).hom
            ((π.stalkMap ξW).hom ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom a)) at ha
        rw [halg_W] at ha
        exact ha.symm
      rw [← h1, Category.assoc, ← Scheme.residue_residueFieldMap]
      have haux4 : ∀ {t : T} (ht : π ξW = t),
          T.residue t ≫ (T.residueFieldCongr ht).inv =
            (T.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom ≫ T.residue (π ξW) := by
        rintro _ rfl; simp
      rw [reassoc_of% haux4 hπξ]
    intro x
    apply (W.residue ξW).hom.injective
    have heW_res : ∀ z : Z.residueField y, (W.residue ξW).hom (eW z) =
        ((Z.residueFieldCongr hiW).inv ≫ iW.residueFieldMap ξW).hom z := fun z => by
      change ((asIso (W.residue ξW)).inv ≫ (asIso (W.residue ξW)).hom)
        (((Z.residueFieldCongr hiW).inv ≫ iW.residueFieldMap ξW).hom z) = _
      rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
    have heT_res : ∀ z : X.residueField (p y), (T.residue ξT).hom (eT z) =
        ((X.residueFieldCongr hiT).inv ≫ iT.residueFieldMap ξT).hom z := fun z => by
      change ((asIso (T.residue ξT)).inv ≫ (asIso (T.residue ξT)).hom)
        (((X.residueFieldCongr hiT).inv ≫ iT.residueFieldMap ξT).hom z) = _
      rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
    rw [heW_res]
    have hRHS : (W.residue ξW).hom ((Scheme.Hom.functionFieldMap π).hom (eT x)) =
        ((T.residueFieldCongr hπξ).inv ≫ π.residueFieldMap ξW).hom ((T.residue ξT).hom (eT x)) :=
      (congrArg (fun f => f.hom (eT x)) hsq_ff).symm
    rw [hRHS, heT_res]
    exact (congrArg (fun f => f.hom x) hres_sq).symm
  -- Semilinear equivalence over `eT : X.residueField (p y) ≃+* T.functionField` preserves `finrank`!
  let : Algebra (X.residueField (p y)) (Z.residueField y) := (p.residueFieldMap y).hom.toAlgebra
  change Module.finrank T.functionField W.functionField =
    Module.finrank (X.residueField (p y)) (Z.residueField y)
  exact (Algebra.finrank_eq_of_equiv_equiv eT eW (RingHom.ext fun x => (hcomm x).symm)).symm

/-- Single-component comparison for the projection formula: for a proper morphism `p : Z ⟶ X`
over `k` and a point `y : Z` of dimension `n + 1`, either both `p_* (c₁(p^* N) ∩ [y])` and
`p.residueDegree y` vanish, or `p y` has dimension `n + 1` and
`p_* (c₁(p^* N) ∩ [y]) - deg(κ(y)/κ(p y)) • (c₁(N) ∩ [p y])` is pushed forward from a principal
divisor on `cycleComponent X (p y)`. -/
private lemma chernCapComponent_pullback_map_sub (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Z.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (p : Z ⟶ X) [p.IsOver (Spec (.of k))] [IsProper p]
    (N : X.Modules) [SheafOfModules.isInvertible X N]
    {n : ℤ} :
    ∀ y : Z, y ∈ pointsOfDimension Z (n + 1) →
      (Order.height (p y) = Order.height y →
        ∃ rT : (cycleComponent X (p y)).functionFieldˣ,
          haveI : IsLocallyNoetherian (cycleComponent X (p y)) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X (p y))
          p y ∈ pointsOfDimension X (n + 1) ∧
          AlgebraicCycle.map p height height
              (chernCapComponent ((Scheme.Modules.pullback p).obj N) y) -
            (p.residueDegree y : ℤ) • chernCapComponent N (p y) =
            AlgebraicCycle.map (cycleComponentι X (p y)) height height (AlgebraicCycle.div rT)) ∧
      (Order.height (p y) ≠ Order.height y →
        AlgebraicCycle.map p height height
            (chernCapComponent ((Scheme.Modules.pullback p).obj N) y) = 0 ∧
          p.residueDegree y = 0) := by
    classical
    intro y hy
    let W := cycleComponent Z y
    let iW : W ⟶ Z := cycleComponentι Z y
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian iW
    let : W.Over (Spec (.of k)) := ⟨iW ≫ Z ↘ Spec (.of k)⟩
    have : iW.IsOver (Spec (.of k)) := ⟨rfl⟩
    have : LocallyOfFiniteType (W ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (iW ≫ Z ↘ Spec (.of k)))
    let q : W ⟶ X := iW ≫ p
    have : q.IsOver (Spec (.of k)) := ⟨by
      change iW ≫ p ≫ X ↘ Spec (.of k) = iW ≫ Z ↘ Spec (.of k)
      rw [comp_over]⟩
    have hiW_gen : iW (genericPoint W) = y :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
    refine ⟨fun hdim => ?_, fun hdim => ?_⟩
    · -- Case B: same dimension! Lift `iW ≫ p` to `π : W ⟶ T := cycleComponent X (p y)`.
      let T := cycleComponent X (p y)
      let iT : T ⟶ X := cycleComponentι X (p y)
      have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian iT
      have hrange : Set.range q ⊆ (⟨closure {p y}, isClosed_closure⟩ : Closeds X) := by
        rintro _ ⟨w, rfl⟩
        have h1 := (genericPoint_specializes w).map q.continuous
        have hqgen : q (genericPoint W) = p y := congrArg p hiW_gen
        rw [hqgen] at h1
        exact specializes_iff_mem_closure.mp h1
      have hker : Scheme.IdealSheafData.vanishingIdeal ⟨closure {p y}, isClosed_closure⟩ ≤ q.ker :=
        Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset q hrange
      let π : W ⟶ T := IsClosedImmersion.lift iT q (by
        change (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p y}, isClosed_closure⟩).subschemeι.ker ≤ q.ker
        rwa [Scheme.IdealSheafData.ker_subschemeι])
      have hπ : π ≫ iT = q := IsClosedImmersion.lift_fac _ _ _
      let : T.Over (Spec (.of k)) := ⟨iT ≫ X ↘ Spec (.of k)⟩
      have : iT.IsOver (Spec (.of k)) := ⟨rfl⟩
      have : π.IsOver (Spec (.of k)) := ⟨by
        change π ≫ iT ≫ X ↘ Spec (.of k) = iW ≫ Z ↘ Spec (.of k)
        rw [reassoc_of% hπ]
        exact comp_over q (Spec (.of k))⟩
      have : LocallyOfFiniteType (T ↘ Spec (.of k)) :=
        inferInstanceAs (LocallyOfFiniteType (iT ≫ X ↘ Spec (.of k)))
      have : IsProper q := inferInstanceAs (IsProper (iW ≫ p))
      have : IsProper (π ≫ iT) := by rw [hπ]; infer_instance
      have : IsProper π := IsProper.of_comp π iT
      have hiT_gen : iT (genericPoint T) = p y :=
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (p y)
      have hπ_gen : π (genericPoint W) = genericPoint T := by
        apply iT.isClosedEmbedding.injective
        change (π ≫ iT) (genericPoint W) = iT (genericPoint T)
        rw [hπ, hiT_gen]
        exact congrArg p hiW_gen
      have : IsDominant π := ⟨by
        have hcl : closure (Set.range π) = Set.univ := by
          rw [Set.eq_univ_iff_forall]
          intro t
          have h1 : genericPoint T ∈ Set.range π := ⟨genericPoint W, hπ_gen⟩
          exact (specializes_iff_mem_closure.mp (genericPoint_specializes t))
            |> fun ht => closure_mono (Set.singleton_subset_iff.mpr h1) ht
        exact dense_iff_closure_eq.mpr hcl⟩
      have hdim_WT : topologicalKrullDim W = topologicalKrullDim T := by
        have hW0 : Order.coheight (genericPoint W) = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
        have hT0 : Order.coheight (genericPoint T) = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
        have hhtW : Order.height (genericPoint W) = Order.height y := by
          rw [← Scheme.Hom.height_apply_eq_height iW, hiW_gen]
        have hhtT : Order.height (genericPoint T) = Order.height (p y) := by
          rw [← Scheme.Hom.height_apply_eq_height iT, hiT_gen]
        rw [← coheight_add_height_eq_topologicalKrullDim k (genericPoint W),
          ← coheight_add_height_eq_topologicalKrullDim k (genericPoint T), hW0, hT0, hhtW, hhtT, hdim]
      -- Pull back the chosen rational section of `iT^* N` along `π`!
      let eT := (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback iT).obj N)).choose_spec.2.2.some
      let hUT := (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback iT).obj N)).choose_spec.2.1
      let UT := (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback iT).obj N)).choose
      have hUT' : Dense ((π ⁻¹ᵁ UT : W.Opens) : Set W) :=
        (π ⁻¹ᵁ UT).isOpen.dense ⟨genericPoint W, by
          change π (genericPoint W) ∈ UT
          rw [hπ_gen]
          have : Nonempty UT := hUT.nonempty.to_subtype
          exact Scheme.genericPoint_mem UT⟩
      let eW := (overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback π le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eT)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
      -- Isomorphism `φ : π^* (iT^* N) ≅ iW^* (p^* N)`.
      let φ : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback iT).obj N) ≅
          (Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N) :=
        (Scheme.Modules.pullbackComp π iT).app N ≪≫
          (Scheme.Modules.pullbackCongr hπ).app N ≪≫
          ((Scheme.Modules.pullbackComp iW p).app N).symm
      let eW' := eW ≪≫ (SheafOfModules.overFunctor W.ringCatSheaf (π ⁻¹ᵁ UT)).mapIso φ
      -- Compare the chosen section of `chernCapComponent (p^* N) y` with `eW'`!
      obtain ⟨rW₀, hrW₀⟩ := rationalSectionDivisor_eq_add_div
        ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N)) eW' hUT'
        (TauCeti.SheafOfModules.exists_dense_open_trivialization
          ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.2.some
        (TauCeti.SheafOfModules.exists_dense_open_trivialization
          ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.1
      obtain ⟨c_iso, hc_iso⟩ := exists_rationalSectionDivisor_comp_iso_eq_add_div φ eW hUT'
      let rW : W.functionFieldˣ := c_iso * rW₀
      have hrW : rationalSectionDivisor
            ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))
            (TauCeti.SheafOfModules.exists_dense_open_trivialization
              ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.2.some
            (TauCeti.SheafOfModules.exists_dense_open_trivialization
              ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.1 =
          rationalSectionDivisor ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback iT).obj N)) eW hUT' +
            AlgebraicCycle.div rW := by
        rw [hrW₀, hc_iso, add_assoc]
        congr 1
        ext w
        rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          AlgebraicCycle.div_apply, AlgebraicCycle.div_apply, AlgebraicCycle.div_apply]
        dsimp only [rW]
        rw [Units.val_mul, Scheme.ord_mul c_iso.ne_zero rW₀.ne_zero]
      -- Apply Piece 1 (`map_rationalSectionDivisor_pullbackTriv_eq_add_div`)!
      let : Algebra T.functionField W.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
      obtain ⟨f_err, hf_err⟩ := map_rationalSectionDivisor_pullbackTriv_eq_add_div k π hdim_WT
        ((Scheme.Modules.pullback iT).obj N) eT hUT
      have hdeg_eq : Module.finrank T.functionField W.functionField = p.residueDegree y :=
        finrank_cycleComponent_eq_residueDegree p y π hπ
      rw [hdeg_eq] at hf_err
      refine ⟨f_err * Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField) rW, ?_, ?_⟩
      · rw [mem_pointsOfDimension] at hy ⊢; rwa [hdim]
      · -- Push `hrW` forward along `iW ≫ p = π ≫ iT`!
        have hcomp_eq : ∀ c : AlgebraicCycle W ℤ,
            AlgebraicCycle.map p height height (AlgebraicCycle.map iW height height c) =
              AlgebraicCycle.map iT height height (AlgebraicCycle.map π height height c) := fun c => by
          rw [← AlgebraicCycle.map_height_comp k iW p, ← AlgebraicCycle.map_height_comp k π iT]
          have haux : ∀ (f g : W ⟶ X) [QuasiCompact f] [QuasiCompact g], f = g →
              AlgebraicCycle.map f height height c = AlgebraicCycle.map g height height c := by
            rintro f _ _ _ rfl; rfl
          exact haux _ _ hπ.symm
        unfold chernCapComponent
        rw [hrW, hcomp_eq, AlgebraicCycle.map_add, hf_err,
          HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm k π hdim_WT rW,
          AlgebraicCycle.map_add, AlgebraicCycle.map_add]
        -- Combine `div f_err + div (Nm rW) = div (f_err * Nm rW)` and cancel `d • chernCapComponent N (p y)`!
        ext x
        simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
          Function.locallyFinsuppWithin.coe_zsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simp only [zsmul_eq_mul, Int.cast_id]
        have hsmul_iT : AlgebraicCycle.map iT height height
            ((p.residueDegree y : ℤ) • rationalSectionDivisor ((Scheme.Modules.pullback iT).obj N) eT hUT) x =
            (p.residueDegree y : ℤ) * AlgebraicCycle.map iT height height
              (rationalSectionDivisor ((Scheme.Modules.pullback iT).obj N) eT hUT) x := by
          by_cases hx : x ∈ Set.range iT
          · obtain ⟨t, rfl⟩ := hx
            simp [AlgebraicCycle.map_height_apply_of_isClosedImmersion]
          · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]
        have hdiv_mul : AlgebraicCycle.map iT height height (AlgebraicCycle.div f_err) x +
            AlgebraicCycle.map iT height height
              (AlgebraicCycle.div (Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField) rW)) x =
            AlgebraicCycle.map iT height height
              (AlgebraicCycle.div (f_err * Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField) rW)) x := by
          by_cases hx : x ∈ Set.range iT
          · obtain ⟨t, rfl⟩ := hx
            simp only [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
              AlgebraicCycle.div_apply, Units.val_mul,
              Scheme.ord_mul f_err.ne_zero (Units.ne_zero _)]
          · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]
        rw [hsmul_iT, add_assoc, hdiv_mul]
        dsimp only [iT, eT, hUT]
        ring
    · -- Case A: dimension drops (`height (p y) ≠ height y`)!
      have hdeg0 : p.residueDegree y = 0 := by
        by_contra hne
        exact hdim (height_apply_eq_height_of_residueDegree_ne_zero k p hne)
      refine ⟨?_, hdeg0⟩
      -- Pick a local trivialization `eN` of `N` on `O ∋ p y`, pull back along `q = iW ≫ p`.
      obtain ⟨O, eN, hpyO⟩ := exists_mem_trivialization N (p y)
      have hgenO : genericPoint W ∈ q ⁻¹ᵁ O := by
        change p (iW (genericPoint W)) ∈ O; rwa [hiW_gen]
      have hqO : Dense ((q ⁻¹ᵁ O : W.Opens) : Set W) := (q ⁻¹ᵁ O).isOpen.dense ⟨genericPoint W, hgenO⟩
      have hqO_ne : Nonempty (q ⁻¹ᵁ O : W.Opens) := ⟨⟨genericPoint W, hgenO⟩⟩
      let eW := (overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback q le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eN)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
      let φ : (Scheme.Modules.pullback q).obj N ≅
          (Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N) :=
        ((Scheme.Modules.pullbackComp iW p).app N).symm
      let eW' := eW ≪≫ (SheafOfModules.overFunctor W.ringCatSheaf (q ⁻¹ᵁ O)).mapIso φ
      obtain ⟨rW₀, hrW₀⟩ := rationalSectionDivisor_eq_add_div
        ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N)) eW' hqO
        (TauCeti.SheafOfModules.exists_dense_open_trivialization
          ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.2.some
        (TauCeti.SheafOfModules.exists_dense_open_trivialization
          ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.1
      obtain ⟨c_iso, hc_iso⟩ := exists_rationalSectionDivisor_comp_iso_eq_add_div φ eW hqO
      let rW : W.functionFieldˣ := c_iso * rW₀
      have hrW : rationalSectionDivisor
            ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))
            (TauCeti.SheafOfModules.exists_dense_open_trivialization
              ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.2.some
            (TauCeti.SheafOfModules.exists_dense_open_trivialization
              ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N))).choose_spec.2.1 =
          rationalSectionDivisor ((Scheme.Modules.pullback q).obj N) eW hqO +
            AlgebraicCycle.div rW := by
        rw [hrW₀, hc_iso, add_assoc]
        congr 1
        ext w
        rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          AlgebraicCycle.div_apply, AlgebraicCycle.div_apply, AlgebraicCycle.div_apply]
        dsimp only [rW]
        rw [Units.val_mul, Scheme.ord_mul c_iso.ne_zero rW₀.ne_zero]
      have hdim_W : Order.height (p (iW (genericPoint W))) ≠ Order.height (genericPoint W) := by
        rw [← Scheme.Hom.height_apply_eq_height iW, hiW_gen]
        exact hdim
      have hdiv0 := HodgeAtoms.AlgebraicCycle.map_height_div_eq_zero_of_dim_ne k p iW hdim_W rW
      unfold chernCapComponent
      rw [hrW, AlgebraicCycle.map_add, AlgebraicCycle.map_add, hdiv0, add_zero]
      -- Show `p_* (iW_* (rationalSectionDivisor (q^* N) eW hqO)) = 0`!
      ext x
      rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
      by_cases hx : x = p y
      · -- At `x = p y`, every point in the fiber `q ⁻¹' {p y}` lies in `q ⁻¹ᵁ O`,
        -- where `rationalSectionDivisor (q^* N) eW hqO` agrees with `div cW⁻¹`!
        subst hx
        let cW : W.functionFieldˣ :=
          trivializationGeneratorRationalUnit ((Scheme.Modules.pullback q).obj N) eW hqO eW
        have hfib_eq : ∀ w ∈ q ⁻¹' {p y},
            rationalSectionDivisor ((Scheme.Modules.pullback q).obj N) eW hqO w =
              AlgebraicCycle.div cW⁻¹ w := by
          intro w hw
          have hwO : w ∈ q ⁻¹ᵁ O := by
            change q w ∈ O
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
            rwa [hw]
          rw [rationalSectionDivisor_apply _ eW hqO eW hwO, AlgebraicCycle.div_apply]
        rw [← AlgebraicCycle.map_height_comp k iW p, AlgebraicCycle.map_height_apply k]
        have hsum_eq : (∑ᶠ w ∈ q ⁻¹' {p y},
            rationalSectionDivisor ((Scheme.Modules.pullback q).obj N) eW hqO w *
              (q.residueDegree w : ℤ)) =
            ∑ᶠ w ∈ q ⁻¹' {p y}, AlgebraicCycle.div cW⁻¹ w * (q.residueDegree w : ℤ) :=
          finsum_mem_congr rfl fun w hw => by rw [hfib_eq w hw]
        rw [hsum_eq, ← AlgebraicCycle.map_height_apply k,
          AlgebraicCycle.map_height_comp k iW p,
          HodgeAtoms.AlgebraicCycle.map_height_div_eq_zero_of_dim_ne k p iW hdim_W cW⁻¹]
        rfl
      · -- For `x ≠ p y`, either `x ∉ closure {p y}` or `height x < height (p y) < n + 1`, so `x ∉ pointsOfDimension X n`!
        by_contra hne
        have hmem_n : x ∈ pointsOfDimension X n := by
          have hmemW := map_rationalSectionDivisor_mem_cyclesOfDimension k
            ((Scheme.Modules.pullback p).obj N) hy eW' hqO
          have hdiv_c := HodgeAtoms.AlgebraicCycle.map_height_div_eq_zero_of_dim_ne k p iW hdim_W c_iso
          have hmemW' : AlgebraicCycle.map p height height
              (AlgebraicCycle.map iW height height
                (rationalSectionDivisor ((Scheme.Modules.pullback q).obj N) eW hqO)) =
              AlgebraicCycle.map p height height
                (AlgebraicCycle.map iW height height
                  (rationalSectionDivisor ((Scheme.Modules.pullback iW).obj ((Scheme.Modules.pullback p).obj N)) eW' hqO)) := by
            rw [hc_iso, AlgebraicCycle.map_add, AlgebraicCycle.map_add, hdiv_c, add_zero]
          rw [hmemW'] at hne
          exact mem_cyclesOfDimension_iff.mp (map_height_mem_cyclesOfDimension k p hmemW) hne
        -- Also `x ∈ Set.range q ⊆ closure {p y}`, so `p y ⤳ x`.
        have hx_range : x ∈ Set.range q := by
          rw [← AlgebraicCycle.map_height_comp k iW p] at hne
          exact AlgebraicCycle.support_map_subset_range _ _ _ _ hne
        obtain ⟨w, rfl⟩ := hx_range
        have hsp : p y ⤳ q w := by
          have h1 := (genericPoint_specializes w).map q.continuous
          have hqgen : q (genericPoint W) = p y := congrArg p hiW_gen
          rwa [hqgen] at h1
        have hlt_x : Order.height (q w) < Order.height (p y) := by
          have hlt' : q w < p y := lt_of_le_not_ge hsp fun hba => hx (Specializes.antisymm hba hsp).eq
          have hfin_qw : Order.height (q w) ≠ ⊤ := by
            rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
          exact Order.height_strictMono hlt' (lt_top_iff_ne_top.mpr hfin_qw)
        have hle_py : Order.height (p y) ≤ Order.height y :=
          HodgeAtoms.AlgebraicCycle.NormPushforward.height_apply_le_height k p y
        have hlt_py : Order.height (p y) < Order.height y := lt_of_le_of_ne hle_py hdim
        -- So `height (q w) < height (p y) < height y`, contradicting `height (q w) = n` and `height y = n + 1`!
        rw [mem_pointsOfDimension] at hy hmem_n
        have hfin_y : Order.height y ≠ ⊤ := by
          rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
        obtain ⟨my, hmy⟩ := ENat.ne_top_iff_exists.mp hfin_y
        have hfin_py : Order.height (p y) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt_py le_top)
        obtain ⟨mpy, hmpy⟩ := ENat.ne_top_iff_exists.mp hfin_py
        have hfin_qw : Order.height (q w) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt_x le_top)
        obtain ⟨mqw, hmqw⟩ := ENat.ne_top_iff_exists.mp hfin_qw
        rw [← hmy] at hy hlt_py
        rw [← hmpy] at hlt_py hlt_x
        rw [← hmqw] at hmem_n hlt_x
        have h1 : mqw < mpy := by exact_mod_cast hlt_x
        have h2 : mpy < my := by exact_mod_cast hlt_py
        obtain ⟨mqw', hmqw', h3'⟩ := hmem_n
        have hmqw_eq : mqw = mqw' := by exact_mod_cast hmqw'
        have h3 : (mqw : ℤ) = n := by rw [hmqw_eq]; exact h3'
        obtain ⟨my', hmy', h4'⟩ := hy
        have hmy_eq : my = my' := by exact_mod_cast hmy'
        have h4 : (my : ℤ) = n + 1 := by rw [hmy_eq]; exact h4'
        omega

/-- Evaluating `p_* (chernCapCycle M α)` at `x` as a finite sum over any `Finset Z`
containing all `y` whose term meets `p ⁻¹' {x}`. -/
private lemma map_chernCapCycle_apply_eq_sum (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Z.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (p : Z ⟶ X) [p.IsOver (Spec (.of k))] [IsProper p]
    (M : Z.Modules) [SheafOfModules.isInvertible Z M]
    (α : AlgebraicCycle Z ℤ) (x : X) (J : Finset Z)
    (hnotJ_1 : ∀ y ∉ J, ∀ z ∈ p ⁻¹' {x}, α y * chernCapComponent M y z = 0) :
    AlgebraicCycle.map p height height (chernCapCycle M α) x =
      ∑ y ∈ J, α y * AlgebraicCycle.map p height height (chernCapComponent M y) x := by
  classical
  set K : Set Z := p ⁻¹' {x}
  have hK : IsCompact K := p.isProperMap.isCompact_preimage isCompact_singleton
  have hpush : ∀ d : AlgebraicCycle Z ℤ,
      AlgebraicCycle.map p height height d x = ∑ᶠ z : K, d z * (p.residueDegree z.1 : ℤ) := fun d => by
    rw [AlgebraicCycle.map_height_apply k, ← finsum_set_coe_eq_finsum_mem]
  rw [hpush]
  have hct : ∀ z : K, chernCapCycle M α z.1 =
      ∑ y ∈ J, α y * chernCapComponent M y z.1 := fun z => by
    rw [chernCapCycle_apply]
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    by_contra hnot
    exact hy (hnotJ_1 y hnot z.1 z.2)
  have hsupp_z : ∀ y : Z, Function.HasFiniteSupport fun z : K =>
      α y * chernCapComponent M y z.1 * (p.residueDegree z.1 : ℤ) := fun y => by
    refine (((chernCapComponent M y).locallyFiniteSupport.finite_inter_support_of_isCompact
      hK).preimage Subtype.coe_injective.injOn).subset fun z hz => ?_
    exact ⟨z.2, right_ne_zero_of_mul (left_ne_zero_of_mul hz)⟩
  calc (∑ᶠ z : K, chernCapCycle M α z.1 * (p.residueDegree z.1 : ℤ))
      = ∑ᶠ z : K, ∑ y ∈ J, α y * chernCapComponent M y z.1 * (p.residueDegree z.1 : ℤ) :=
        finsum_congr fun z => by rw [hct z, Finset.sum_mul]
    _ = ∑ y ∈ J, ∑ᶠ z : K, α y * chernCapComponent M y z.1 * (p.residueDegree z.1 : ℤ) :=
        finsum_sum_comm J _ fun y _ => hsupp_z y
    _ = ∑ y ∈ J, α y * AlgebraicCycle.map p height height (chernCapComponent M y) x := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hpush, ← smul_eq_mul, smul_finsum]
        refine finsum_congr fun z => by simp [mul_assoc]

/-- Evaluating `chernCapCycle N (p_* α)` at `x` as a finite sum over any `Finset Z` containing all
`y` whose pushed-forward term is nonzero at `x`. -/
private lemma chernCapCycle_map_apply_eq_sum (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Z.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (p : Z ⟶ X) [p.IsOver (Spec (.of k))] [IsProper p]
    (N : X.Modules) [SheafOfModules.isInvertible X N]
    (α : AlgebraicCycle Z ℤ) (x : X) (J : Finset Z)
    (hnotJ_2 : ∀ y ∉ J, α y * (p.residueDegree y : ℤ) * chernCapComponent N (p y) x = 0) :
    chernCapCycle N (AlgebraicCycle.map p height height α) x =
      ∑ y ∈ J, α y * (p.residueDegree y : ℤ) * chernCapComponent N (p y) x := by
  classical
  rw [chernCapCycle_apply]
  let imgJ : Finset X := J.image p
  have hsub_t : (Function.support fun t : X =>
      AlgebraicCycle.map p height height α t * chernCapComponent N t x) ⊆ (imgJ : Set X) := by
    intro t ht
    rw [Function.mem_support] at ht
    have ht1 : AlgebraicCycle.map p height height α t ≠ 0 := left_ne_zero_of_mul ht
    have ht2 : chernCapComponent N t x ≠ 0 := right_ne_zero_of_mul ht
    rw [AlgebraicCycle.map_height_apply k] at ht1
    obtain ⟨y, hy_fib, hy_ne⟩ := exists_ne_zero_of_finsum_mem_ne_zero ht1
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy_fib
    have hyJ : y ∈ J := by
      by_contra hnot
      exact absurd (hnotJ_2 y hnot) (mul_ne_zero hy_ne (hy_fib ▸ ht2))
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hyJ, hy_fib⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub_t]
  have hfib_sum : ∀ t ∈ imgJ, AlgebraicCycle.map p height height α t * chernCapComponent N t x =
      ∑ y ∈ J.filter (fun y => p y = t),
        α y * (p.residueDegree y : ℤ) * chernCapComponent N (p y) x := by
    intro t _
    rw [AlgebraicCycle.map_height_apply k]
    by_cases hch0 : chernCapComponent N t x = 0
    · rw [hch0, mul_zero]
      exact (Finset.sum_eq_zero fun y hy => by
        rw [(Finset.mem_filter.mp hy).2, hch0, mul_zero]).symm
    · have hsub_y : (Function.support fun y : Z =>
          if y ∈ p ⁻¹' {t} then α y * (p.residueDegree y : ℤ) else 0) ⊆
          ((J.filter fun y => p y = t : Finset Z) : Set Z) := by
        intro y hy
        rw [Function.mem_support] at hy
        split_ifs at hy with hpy
        · rw [Set.mem_preimage, Set.mem_singleton_iff] at hpy
          have hyJ : y ∈ J := by
            by_contra hnot
            exact absurd (hnotJ_2 y hnot) (mul_ne_zero hy (hpy ▸ hch0))
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hyJ, hpy⟩)
        · exact absurd rfl hy
      rw [finsum_mem_def]
      simp_rw [Set.indicator_apply]
      rw [finsum_eq_sum_of_support_subset _ hsub_y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hpy : p y = t := (Finset.mem_filter.mp hy).2
      simp [hpy]
  rw [Finset.sum_congr rfl hfib_sum, ← Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem p hy)]

/-- The underlying algebraic cycle of `cyclesChernCapCycle k L α` is `chernCapCycle L α`. -/
private lemma coe_cyclesChernCapCycle (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X]
    (L : X.Modules) [SheafOfModules.isInvertible X L] {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    (cyclesChernCapCycle k L α : AlgebraicCycle X ℤ) = chernCapCycle L α := rfl

/-- Evaluating `(RatEquivFamily.mk ...).cycle x` as a finite sum over any `Finset` containing all
indices whose closed subscheme image contains `x`. -/
private lemma ratEquivFamily_cycle_apply_of_support {X : Scheme.{u}} [IsLocallyNoetherian X]
    {n : ℤ} (F : RatEquivFamily X n) (x : X) (S : Finset F.ι)
    (hS : ∀ j : F.ι, x ∈ Set.range (F.i j) → j ∈ S) :
    F.cycle x = ∑ j ∈ S, F.component j x := by
  rw [RatEquivFamily.cycle_apply]
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Function.mem_support] at hj
  refine Finset.mem_coe.mpr (hS j ?_)
  by_contra hnot
  exact hj (F.component_apply_eq_zero_of_notMem_range j hnot)

/-- Pushing forward `div (r ^ a)` along a closed immersion multiplies coefficients by `a`. -/
lemma map_div_zpow_apply {W X : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    [IsLocallyNoetherian X] (i : W ⟶ X) [IsClosedImmersion i]
    (r : W.functionFieldˣ) (a : ℤ) (x : X) :
    AlgebraicCycle.map i height height (AlgebraicCycle.div (r ^ a)) x =
      a * AlgebraicCycle.map i height height (AlgebraicCycle.div r) x := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨t, rfl⟩ := hx
    simp only [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
      Units.val_zpow_eq_zpow_val, Scheme.ord_zpow]
  · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]

/-- Abstract assembly for the projection formula: given invertible sheaves `M` on `Z` and `N` on `X`
satisfying the single-component comparison `hcomp`, `p_* (c₁(M) ∩ α) = c₁(N) ∩ (p_* α)` in `CH_n(X)`. -/
private lemma properChowPushforward_cyclesChernCap_of_component (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Z.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (p : Z ⟶ X) [p.IsOver (Spec (.of k))] [IsProper p]
    (M : Z.Modules) [SheafOfModules.isInvertible Z M]
    (N : X.Modules) [SheafOfModules.isInvertible X N]
    {n : ℤ} (α : cyclesOfDimension Z (n + 1))
    (hcomp : ∀ y : Z, y ∈ pointsOfDimension Z (n + 1) →
      (Order.height (p y) = Order.height y →
        ∃ rT : (cycleComponent X (p y)).functionFieldˣ,
          haveI : IsLocallyNoetherian (cycleComponent X (p y)) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X (p y))
          p y ∈ pointsOfDimension X (n + 1) ∧
          AlgebraicCycle.map p height height (chernCapComponent M y) -
            (p.residueDegree y : ℤ) • chernCapComponent N (p y) =
            AlgebraicCycle.map (cycleComponentι X (p y)) height height (AlgebraicCycle.div rT)) ∧
      (Order.height (p y) ≠ Order.height y →
        AlgebraicCycle.map p height height (chernCapComponent M y) = 0 ∧
          p.residueDegree y = 0)) :
    HodgeAtoms.Chow.ChowGroup.map k p (cyclesChernCap k M α) =
      cyclesChernCap k N (cyclesMap k p α) := by
  classical
  let P : Z → Prop := fun y => (α : AlgebraicCycle Z ℤ) y ≠ 0 ∧ Order.height (p y) = Order.height y
  have hzero : ∀ y : Z, ¬ P y →
      (α : AlgebraicCycle Z ℤ) y •
        (AlgebraicCycle.map p height height (chernCapComponent M y) -
          (p.residueDegree y : ℤ) • chernCapComponent N (p y)) = 0 := by
    intro y hyP
    by_cases hαy : (α : AlgebraicCycle Z ℤ) y = 0
    · ext x; simp [hαy]
    · have hdim_ne : Order.height (p y) ≠ Order.height y := fun h => hyP ⟨hαy, h⟩
      have hcaseA := (hcomp y (mem_cyclesOfDimension_iff.mp α.2 hαy)).2 hdim_ne
      ext x
      simp [hcaseA.1, hcaseA.2]
  choose rT hpy_dim hrT_eq using fun y : {y : Z // P y} =>
    (hcomp y.1 (mem_cyclesOfDimension_iff.mp α.2 y.2.1)).1 y.2.2
  have hfib_compact : ∀ x : X, IsCompact (p ⁻¹' {x}) := fun x =>
    p.isProperMap.isCompact_preimage isCompact_singleton
  have hloc_α : LocallyFinite fun y : {y : Z // P y} => Set.range (cycleComponentι Z y.1) := by
    intro z
    obtain ⟨t, ht, hfin⟩ := (α : AlgebraicCycle Z ℤ).supportLocallyFiniteWithinDomain z trivial
    obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
    refine ⟨O, hO.mem_nhds hzO, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro y ⟨w, hw_range, hwO⟩
    have hyw : y.1 ⤳ w := specializes_iff_mem_closure.mpr (AlgebraicGeometry.range_cycleComponentι Z y.1 ▸ hw_range)
    exact ⟨hOt (hyw.mem_open hO hwO), y.2.1⟩
  have hrange_sub : ∀ y : {y : Z // P y},
      Set.range (cycleComponentι X (p y.1)) ⊆ p '' Set.range (cycleComponentι Z y.1) := fun y => by
    rw [AlgebraicGeometry.range_cycleComponentι, AlgebraicGeometry.range_cycleComponentι]
    exact (p.isClosedMap _ isClosed_closure).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨y.1, subset_closure rfl, rfl⟩)
  let G : RatEquivFamily X n :=
    { ι := {y : Z // P y}
      W := fun y => cycleComponent X (p y.1)
      i := fun y => cycleComponentι X (p y.1)
      genericPoint_mem := fun y => genericPoint_cycleComponent_mem_pointsOfDimension (hpy_dim y)
      r := fun y => (rT y) ^ ((α : AlgebraicCycle Z ℤ) y.1)
      locallyFinite := (hloc_α.image_of_isClosedMap p.isClosedMap hfib_compact).subset hrange_sub }
  rw [cyclesChernCap, cyclesChernCap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    HodgeAtoms.Chow.ChowGroup.map_cycleClass, cycleClass_eq_cycleClass_iff]
  refine mem_ratEquiv_iff.mpr ⟨G, Function.locallyFinsuppWithin.ext fun x => ?_⟩
  rw [AddSubgroup.coe_sub, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, coe_cyclesMap,
    coe_cyclesChernCapCycle, coe_cyclesChernCapCycle, coe_cyclesMap]
  set K : Set Z := p ⁻¹' {x} with hKdef
  have hK : IsCompact K := hfib_compact x
  have hloc_supp : LocallyFinite fun y : Z =>
      ((α : AlgebraicCycle Z ℤ) y • chernCapComponent M y).support :=
    locallyFinite_support_smul_chernCapComponent M α
  have hJ1 : {y : Z | (((α : AlgebraicCycle Z ℤ) y • chernCapComponent M y).support ∩ K).Nonempty}.Finite :=
    hloc_supp.finite_nonempty_inter_compact hK
  have hloc_cl : LocallyFinite fun y : {y : Z // (α : AlgebraicCycle Z ℤ) y ≠ 0} => closure {y.1} := by
    intro z
    obtain ⟨t, ht, hfin⟩ := (α : AlgebraicCycle Z ℤ).supportLocallyFiniteWithinDomain z trivial
    obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
    refine ⟨O, hO.mem_nhds hzO, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro y ⟨w, hw_cl, hwO⟩
    exact ⟨hOt ((specializes_iff_mem_closure.mpr hw_cl).mem_open hO hwO), y.2⟩
  have hJ2_sub : {y : {y : Z // (α : AlgebraicCycle Z ℤ) y ≠ 0} | (closure {y.1} ∩ K).Nonempty}.Finite :=
    hloc_cl.finite_nonempty_inter_compact hK
  let J : Finset Z := hJ1.toFinset ∪ hJ2_sub.toFinset.image Subtype.val
  have hnotJ_1 : ∀ y ∉ J, ∀ z ∈ K, (α : AlgebraicCycle Z ℤ) y * chernCapComponent M y z = 0 := by
    intro y hy z hzK
    by_contra hne
    apply hy
    exact Finset.mem_union_left _ (hJ1.mem_toFinset.mpr ⟨z, by simpa using hne, hzK⟩)
  have hnotJ_2 : ∀ y ∉ J,
      (α : AlgebraicCycle Z ℤ) y * (p.residueDegree y : ℤ) * chernCapComponent N (p y) x = 0 := by
    intro y hy
    by_contra hne
    apply hy
    have hαy : (α : AlgebraicCycle Z ℤ) y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hch : chernCapComponent N (p y) x ≠ 0 := right_ne_zero_of_mul hne
    have hx_cl : x ∈ closure {p y} :=
      ((AlgebraicCycle.support_map_subset_range _ _ _ _).trans
        (AlgebraicGeometry.range_cycleComponentι X (p y)).le) hch
    have hx_im : x ∈ p '' closure {y} :=
      ((p.isClosedMap _ isClosed_closure).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨y, subset_closure rfl, rfl⟩)) hx_cl
    obtain ⟨w, hw_cl, hpw⟩ := hx_im
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨y, hαy⟩, hJ2_sub.mem_toFinset.mpr ⟨w, hw_cl, hpw⟩, rfl⟩)
  have hterm1 : AlgebraicCycle.map p height height (chernCapCycle M α) x =
      ∑ y ∈ J, (α : AlgebraicCycle Z ℤ) y *
        AlgebraicCycle.map p height height (chernCapComponent M y) x :=
    map_chernCapCycle_apply_eq_sum k p M α x J hnotJ_1
  have hterm2 : chernCapCycle N (AlgebraicCycle.map p height height α) x =
      ∑ y ∈ J, (α : AlgebraicCycle Z ℤ) y * (p.residueDegree y : ℤ) *
        chernCapComponent N (p y) x :=
    chernCapCycle_map_apply_eq_sum k p N α x J hnotJ_2
  have hG_sum : G.cycle x =
      ∑ y ∈ J, (α : AlgebraicCycle Z ℤ) y *
        (AlgebraicCycle.map p height height (chernCapComponent M y) x -
          (p.residueDegree y : ℤ) * chernCapComponent N (p y) x) := by
    let JP : Finset {y : Z // P y} := (J.filter P).attach.image
      fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
    have hS : ∀ y : G.ι, x ∈ Set.range (G.i y) → y ∈ JP := by
      intro y hx_range
      have hx_im : x ∈ p '' closure {y.1} := by
        rw [← AlgebraicGeometry.range_cycleComponentι Z y.1]; exact hrange_sub y hx_range
      obtain ⟨w, hw_cl, hpw⟩ := hx_im
      have hyJ : y.1 ∈ J := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨y.1, y.2.1⟩, hJ2_sub.mem_toFinset.mpr ⟨w, hw_cl, hpw⟩, rfl⟩)
      exact Finset.mem_image.mpr
        ⟨⟨y.1, Finset.mem_filter.mpr ⟨hyJ, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    rw [ratEquivFamily_cycle_apply_of_support G x JP hS, Finset.sum_image (by
      intro y₁ _ y₂ _ heq; exact Subtype.ext (congrArg (fun a : {y : Z // P y} => a.1) heq))]
    have hGy : ∀ y : {y : Z // P y}, G.component y x =
        (α : AlgebraicCycle Z ℤ) y.1 *
          (AlgebraicCycle.map p height height (chernCapComponent M y.1) x -
            (p.residueDegree y.1 : ℤ) * chernCapComponent N (p y.1) x) := fun y => by
      have : IsLocallyNoetherian (cycleComponent X (p y.1)) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X (p y.1))
      rw [RatEquivFamily.component_def]
      change AlgebraicCycle.map (cycleComponentι X (p y.1)) height height
        (AlgebraicCycle.div ((rT y) ^ ((α : AlgebraicCycle Z ℤ) y.1))) x = _
      rw [map_div_zpow_apply]
      have heq_x := congrArg (fun c : AlgebraicCycle X ℤ => c x) (hrT_eq y)
      simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_zsmul,
        Pi.sub_apply, Pi.smul_apply] at heq_x
      simp only [zsmul_eq_mul, Int.cast_id] at heq_x
      rw [heq_x]
    have hsum1 : (∑ y ∈ (J.filter P).attach,
        G.component ⟨y.1, (Finset.mem_filter.mp y.2).2⟩ x) =
        ∑ y ∈ J.filter P, (α : AlgebraicCycle Z ℤ) y *
          (AlgebraicCycle.map p height height (chernCapComponent M y) x -
            (p.residueDegree y : ℤ) * chernCapComponent N (p y) x) := by
      rw [← Finset.sum_attach (J.filter P)]
      exact Finset.sum_congr rfl fun y _ => hGy ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
    rw [hsum1]
    refine Finset.sum_subset (Finset.filter_subset P J) fun y hyJ hnot => ?_
    have hnotP : ¬ P y := fun hP => hnot (Finset.mem_filter.mpr ⟨hyJ, hP⟩)
    have h0 := congrArg (fun c : AlgebraicCycle X ℤ => c x) (hzero y hnotP)
    simp only [Function.locallyFinsuppWithin.coe_zsmul, Function.locallyFinsuppWithin.coe_sub,
      Function.locallyFinsuppWithin.coe_zero, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at h0
    simp only [zsmul_eq_mul, Int.cast_id] at h0
    exact h0
  rw [hG_sum, hterm1, hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Projection formula for `c₁(N) ∩ -` along a proper morphism `p : Z ⟶ X`:**
`p_* (c₁(p^* N) ∩ α) = c₁(N) ∩ (p_* α)` in `CH_n(X)`. -/
theorem properChowPushforward_cyclesChernCap_pullback (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Z.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (p : Z ⟶ X) [p.IsOver (Spec (.of k))] [IsProper p]
    (N : X.Modules) [SheafOfModules.isInvertible X N]
    {n : ℤ} (α : cyclesOfDimension Z (n + 1)) :
    HodgeAtoms.Chow.ChowGroup.map k p (cyclesChernCap k ((Scheme.Modules.pullback p).obj N) α) =
      cyclesChernCap k N (cyclesMap k p α) :=
  properChowPushforward_cyclesChernCap_of_component k p ((Scheme.Modules.pullback p).obj N) N α
    (chernCapComponent_pullback_map_sub k p N)


end HodgeAtoms.Chow.FirstChernCapCommute
