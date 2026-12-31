module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.rational_section_divisor_dimension
import HodgeAtoms.Nodes.def.chow.first_chern_cap_commute.proper_projection
import HodgeAtoms.Nodes.def.chow.first_chern_cap_commute.tame_symbol_vanishing
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm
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
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Commutativity of first Chern classes on divisors (statement)

[Stacks, Tag 02TH](https://stacks.math.columbia.edu/tag/02TH): on an integral
scheme `X` of dimension `n + 2`, locally of finite type over a field, with invertible modules `L`,
`N` and nonzero rational sections `s` of `L` and `t` of `N`,

  `c₁(N) ∩ div_L(s) = c₁(L) ∩ div_N(t)`  in  `CH_n(X)`.

Stated here on TauCeti's Chow groups over a field; the proof (by the key formula, Stacks 0AYC) is
the job of a later line and is left open.

Statement after `Stacks.Chow.firstChernClassCapOfInvertible_divisorOfMeromorphicSection_comm` in
AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/ChernCapCommutativity.lean, Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology Opposite
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Chow.FirstChernCapCommute

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (L N : X.Modules) [SheafOfModules.isInvertible X L] [SheafOfModules.isInvertible X N]

/-- **Commutativity of first Chern classes on divisors** (Stacks 02TH). Let `X` be an integral
scheme locally of finite type over a field `k` whose generic point has dimension `n + 2`, `L` and
`N` invertible `𝒪_X`-modules, and `s`, `t` nonzero rational sections of `L` and `N` (rank-one
trivializations on dense opens). Then `c₁(N) ∩ div_L(s) = c₁(L) ∩ div_N(t)` in `CH_n(X)`. -/
@[blueprint "def.chow.first_chern_cap_commute"]
theorem cyclesChernCap_rationalSectionDivisor_comm {n : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (n + 1 + 1))
    {U V : X.Opens}
    (s : _root_.SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.over U)
    (hU : Dense (U : Set X))
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ N.over V)
    (hV : Dense (V : Set X)) :
    cyclesChernCap k N ⟨rationalSectionDivisor L s hU,
        rationalSectionDivisor_mem_cyclesOfDimension k L s hU hX⟩ =
      cyclesChernCap k L ⟨rationalSectionDivisor N t hV,
        rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX⟩ := by
  -- Construct the normalization `ν : Xn ⟶ X` of `X`.
  have : IsAffineHom (X.fromSpecStalk (genericPoint X)) :=
    isAffineHom_fromSpecStalk_genericPoint X
  have : IsLocallyNoetherian (Spec (X.presheaf.stalk (genericPoint X))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (X.presheaf.stalk (genericPoint X)))))
  have : IsNormalScheme (Spec (X.presheaf.stalk (genericPoint X))) :=
    isNormalScheme_Spec (.of (X.presheaf.stalk (genericPoint X)))
  let Xn : Scheme.{u} := (X.fromSpecStalk (genericPoint X)).normalization
  let ν : Xn ⟶ X := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : AlgebraicGeometry.IsIntegral Xn := inferInstance
  have : IsNormalScheme Xn :=
    Scheme.Hom.isNormalScheme_normalization (X.fromSpecStalk (genericPoint X))
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have : IsProper ν := inferInstance
  have : IsModification ν := inferInstance
  let : Xn.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Xn ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ X ↘ Spec (.of k)))
  have : IsLocallyNoetherian Xn := LocallyOfFiniteType.isLocallyNoetherian (Xn ↘ Spec (.of k))
  have : IsDominant ν := inferInstance
  -- `ν.functionFieldMap` is an isomorphism (since `ν` is a modification).
  obtain ⟨Umod, hUmod_dense, -, hUmod_iso⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  have : Nonempty Umod := hUmod_dense.nonempty.to_subtype
  have : IsIso (Scheme.Hom.functionFieldMap ν) :=
    Scheme.Hom.isIso_functionFieldMap_of_isOpenImmersion_morphismRestrict ν Umod
  -- `genericPoint Xn` has dimension `n + 2`, and `topologicalKrullDim Xn = topologicalKrullDim X`.
  have hν_gen : ν (genericPoint Xn) = genericPoint X := ν.genericPoint_eq_of_isDominant
  have hres_iso_ν : IsIso (ν.residueFieldMap (genericPoint Xn)) := by
    have hX_iso : IsIso (X.residue (genericPoint X)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective (genericPoint X)⟩
    have hXn_iso : IsIso (Xn.residue (genericPoint Xn)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨(Xn.residue (genericPoint Xn)).hom.injective, Xn.residue_surjective (genericPoint Xn)⟩
    have hsq : X.residue (genericPoint X) ≫ (X.residueFieldCongr hν_gen).inv ≫
          ν.residueFieldMap (genericPoint Xn) =
        (Scheme.Hom.functionFieldMap ν) ≫ Xn.residue (genericPoint Xn) := by
      have h1 : (X.presheaf.stalkCongr (Inseparable.of_eq hν_gen.symm)).hom ≫
            ν.stalkMap (genericPoint Xn) = (Scheme.Hom.functionFieldMap ν) := by
        apply CommRingCat.hom_ext
        ext a
        have ha := Scheme.Hom.functionFieldMap_algebraMap_stalk ν (genericPoint Xn)
          ((X.presheaf.stalkCongr (Inseparable.of_eq hν_gen.symm)).hom a)
        have halg_Xn : ∀ b : Xn.presheaf.stalk (genericPoint Xn),
            (Xn.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint Xn))).hom b = b := fun b =>
          congrArg (fun (f : Xn.presheaf.stalk (genericPoint Xn) ⟶ Xn.presheaf.stalk (genericPoint Xn)) => f.hom b)
            (TopCat.Presheaf.stalkSpecializes_refl Xn.presheaf (genericPoint Xn))
        have halg_X : algebraMap (X.presheaf.stalk (ν (genericPoint Xn))) X.functionField
            ((X.presheaf.stalkCongr (Inseparable.of_eq hν_gen.symm)).hom a) = a := by
          rw [RingHom.algebraMap_toAlgebra]
          have haux : ∀ {t : X} (ht : ν (genericPoint Xn) = t) (y : X.presheaf.stalk t)
              (hsp : t ⤳ ν (genericPoint Xn)),
              (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom y) = y := by
            rintro _ rfl y hsp; simp
          exact haux hν_gen a (genericPoint_specializes (ν (genericPoint Xn)))
        rw [halg_X] at ha
        change (Scheme.Hom.functionFieldMap ν).hom a =
          (Xn.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint Xn))).hom
            ((ν.stalkMap (genericPoint Xn)).hom
              ((X.presheaf.stalkCongr (Inseparable.of_eq hν_gen.symm)).hom a)) at ha
        rw [halg_Xn] at ha
        exact ha.symm
      rw [← h1, Category.assoc, ← Scheme.residue_residueFieldMap]
      have haux4 : ∀ {t : X} (ht : ν (genericPoint Xn) = t),
          X.residue t ≫ (X.residueFieldCongr ht).inv =
            (X.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom ≫ X.residue (ν (genericPoint Xn)) := by
        rintro _ rfl; simp
      rw [reassoc_of% haux4 hν_gen]
    have hR : IsIso (X.residue (genericPoint X) ≫ (X.residueFieldCongr hν_gen).inv ≫
        ν.residueFieldMap (genericPoint Xn)) := by
      rw [hsq]; infer_instance
    have hR1 : IsIso ((X.residueFieldCongr hν_gen).inv ≫ ν.residueFieldMap (genericPoint Xn)) :=
      IsIso.of_isIso_comp_left (X.residue (genericPoint X)) _
    exact IsIso.of_isIso_comp_left (X.residueFieldCongr hν_gen).inv _
  have hdeg_gen : ν.residueDegree (genericPoint Xn) = 1 := by
    let : Algebra (X.residueField (ν (genericPoint Xn))) (Xn.residueField (genericPoint Xn)) :=
      (ν.residueFieldMap (genericPoint Xn)).hom.toAlgebra
    let e := (asIso (ν.residueFieldMap (genericPoint Xn))).commRingCatIsoToRingEquiv
    let eL : X.residueField (ν (genericPoint Xn)) ≃ₗ[X.residueField (ν (genericPoint Xn))]
        Xn.residueField (genericPoint Xn) :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun c y => by
          change e (c * y) = e c * e y; exact map_mul e c y }
    change Module.finrank _ _ = 1
    rw [← LinearEquiv.finrank_eq eL, Module.finrank_self]
  have hht_gen : Order.height (genericPoint Xn) = Order.height (genericPoint X) := by
    rw [← hν_gen]
    exact (height_apply_eq_height_of_residueDegree_ne_zero k ν (by rw [hdeg_gen]; decide)).symm
  have hXn : genericPoint Xn ∈ pointsOfDimension Xn (n + 1 + 1) := by
    rw [mem_pointsOfDimension] at hX ⊢
    rwa [hht_gen]
  have hdim_eq : topologicalKrullDim Xn = topologicalKrullDim X := by
    have h0Xn : Order.coheight (genericPoint Xn) = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
    have h0X : Order.coheight (genericPoint X) = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
    rw [← coheight_add_height_eq_topologicalKrullDim k (genericPoint Xn),
      ← coheight_add_height_eq_topologicalKrullDim k (genericPoint X), h0Xn, h0X, hht_gen]
  -- Function-field degree of `ν` is 1!
  let : Algebra X.functionField Xn.functionField := (Scheme.Hom.functionFieldMap ν).hom.toAlgebra
  have hff_bij : Function.Bijective (algebraMap X.functionField Xn.functionField) :=
    (ConcreteCategory.isIso_iff_bijective (Scheme.Hom.functionFieldMap ν)).mp inferInstance
  have hfinrank1 : Module.finrank X.functionField Xn.functionField = 1 := by
    let e := RingEquiv.ofBijective (algebraMap X.functionField Xn.functionField) hff_bij
    let eL : X.functionField ≃ₗ[X.functionField] Xn.functionField :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun c y => by
          change algebraMap X.functionField Xn.functionField (c * y) =
            c • algebraMap X.functionField Xn.functionField y
          rw [map_mul, Algebra.smul_def] }
    rw [← LinearEquiv.finrank_eq eL, Module.finrank_self]
  -- Helper: `cyclesChernCap k M ⟨div f, _⟩ = 0` on `X` for any invertible `M` and `f ∈ K(X)ˣ`!
  have hcap_div_zero : ∀ (M : X.Modules) [SheafOfModules.isInvertible X M] (f : X.functionFieldˣ)
      (hf_dim : AlgebraicCycle.div f ∈ cyclesOfDimension X (n + 1)),
      cyclesChernCap k M ⟨AlgebraicCycle.div f, hf_dim⟩ = 0 := by
    intro M _ f hf_dim
    let fXn : Xn.functionFieldˣ := Units.map (Scheme.Hom.functionFieldMap ν).hom.toMonoidHom f
    have hfXn_dim : AlgebraicCycle.div fXn ∈ cyclesOfDimension Xn (n + 1) := by
      rw [mem_cyclesOfDimension_iff]
      intro y hy
      rw [Function.mem_support, AlgebraicCycle.div_apply] at hy
      have hy1 : Order.coheight y = 1 := by
        by_contra h; exact hy (Xn.ord_eq_zero_of_coheight_neq_one h _)
      have hdim_y := coheight_add_height_eq_topologicalKrullDim k y
      have hdim_gen := coheight_add_height_eq_topologicalKrullDim k (genericPoint Xn)
      have h0 : Order.coheight (genericPoint Xn) = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
      simp only [h0, WithBot.coe_zero, zero_add] at hdim_gen
      rw [hy1, ← hdim_gen] at hdim_y
      rw [mem_pointsOfDimension] at hXn ⊢
      have hfin_g : Order.height (genericPoint Xn) ≠ ⊤ := by
        rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
      have hfin_y : Order.height y ≠ ⊤ := by
        rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
      obtain ⟨mg, hmg⟩ := ENat.ne_top_iff_exists.mp hfin_g
      obtain ⟨my, hmy⟩ := ENat.ne_top_iff_exists.mp hfin_y
      rw [← hmg] at hXn hdim_y
      rw [← hmy] at hdim_y ⊢
      have hsum : 1 + my = mg := by
        have : ((1 + my : ℕ) : WithBot ℕ∞) = (mg : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using hdim_y
        exact_mod_cast this
      obtain ⟨mg', hmg', hng'⟩ := hXn
      have hmg_eq : mg = mg' := by exact_mod_cast hmg'
      have hng : (mg : ℤ) = n + 1 + 1 := by rw [hmg_eq]; exact hng'
      have hny : (my : ℤ) = n + 1 := by omega
      exact ⟨my, rfl, hny⟩
    have hpush_div : cyclesMap k ν ⟨AlgebraicCycle.div fXn, hfXn_dim⟩ =
        ⟨AlgebraicCycle.div f, hf_dim⟩ := by
      apply Subtype.ext
      rw [coe_cyclesMap, HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm k ν hdim_eq fXn]
      congr 1
      apply Units.ext
      change Algebra.norm X.functionField (algebraMap X.functionField Xn.functionField f.val) = f.val
      rw [Algebra.norm_algebraMap, hfinrank1, pow_one]
    rw [← hpush_div, ← properChowPushforward_cyclesChernCap_pullback k ν M,
      cyclesChernCap_div_eq_zero_of_isNormal k ((Scheme.Modules.pullback ν).obj M) hXn fXn hfXn_dim,
      map_zero]
  -- Pull back `s`, `t` to `Xn`, apply `cyclesChernCap_rationalSectionDivisor_comm_of_isNormal`, and push forward!
  have hU' : Dense ((ν ⁻¹ᵁ U : Xn.Opens) : Set Xn) :=
    (ν ⁻¹ᵁ U).isOpen.dense ⟨genericPoint Xn, by
      change ν (genericPoint Xn) ∈ U
      rw [hν_gen]
      have : Nonempty U := hU.nonempty.to_subtype
      exact Scheme.genericPoint_mem U⟩
  have hV' : Dense ((ν ⁻¹ᵁ V : Xn.Opens) : Set Xn) :=
    (ν ⁻¹ᵁ V).isOpen.dense ⟨genericPoint Xn, by
      change ν (genericPoint Xn) ∈ V
      rw [hν_gen]
      have : Nonempty V := hV.nonempty.to_subtype
      exact Scheme.genericPoint_mem V⟩
  have hcomm_Xn := cyclesChernCap_rationalSectionDivisor_comm_of_isNormal k
    ((Scheme.Modules.pullback ν).obj L) ((Scheme.Modules.pullback ν).obj N) hXn
    (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict s)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hU' (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hV'
  have hpush_comm := congrArg (HodgeAtoms.Chow.ChowGroup.map k ν) hcomm_Xn
  rw [properChowPushforward_cyclesChernCap_pullback k ν N,
    properChowPushforward_cyclesChernCap_pullback k ν L] at hpush_comm
  obtain ⟨fL, hfL⟩ := map_rationalSectionDivisor_pullbackTriv_eq_add_div k ν hdim_eq L s hU
  obtain ⟨fN, hfN⟩ := map_rationalSectionDivisor_pullbackTriv_eq_add_div k ν hdim_eq N t hV
  rw [hfinrank1, Nat.cast_one, one_zsmul] at hfL hfN
  have hfL_dim : AlgebraicCycle.div fL ∈ cyclesOfDimension X (n + 1) := by
    have h1 := (cyclesMap k ν ⟨rationalSectionDivisor ((Scheme.Modules.pullback ν).obj L)
      (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict s)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hU',
      rationalSectionDivisor_mem_cyclesOfDimension k _ (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict s)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hU' hXn⟩).2
    rw [coe_cyclesMap, hfL] at h1
    have h2 := rationalSectionDivisor_mem_cyclesOfDimension k L s hU hX
    have := sub_mem h1 h2
    rwa [add_sub_cancel_left] at this
  have hfN_dim : AlgebraicCycle.div fN ∈ cyclesOfDimension X (n + 1) := by
    have h1 := (cyclesMap k ν ⟨rationalSectionDivisor ((Scheme.Modules.pullback ν).obj N)
      (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hV',
      rationalSectionDivisor_mem_cyclesOfDimension k _ (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hV' hXn⟩).2
    rw [coe_cyclesMap, hfN] at h1
    have h2 := rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX
    have := sub_mem h1 h2
    rwa [add_sub_cancel_left] at this
  have hL_eq : cyclesMap k ν ⟨rationalSectionDivisor ((Scheme.Modules.pullback ν).obj L)
        (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict s)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hU',
        rationalSectionDivisor_mem_cyclesOfDimension k _ (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict s)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hU' hXn⟩ =
      ⟨rationalSectionDivisor L s hU, rationalSectionDivisor_mem_cyclesOfDimension k L s hU hX⟩ +
        ⟨AlgebraicCycle.div fL, hfL_dim⟩ := Subtype.ext (by rw [coe_cyclesMap]; exact hfL)
  have hN_eq : cyclesMap k ν ⟨rationalSectionDivisor ((Scheme.Modules.pullback ν).obj N)
        (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hV',
        rationalSectionDivisor_mem_cyclesOfDimension k _ (overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback ν le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm hV' hXn⟩ =
      ⟨rationalSectionDivisor N t hV, rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX⟩ +
        ⟨AlgebraicCycle.div fN, hfN_dim⟩ := Subtype.ext (by rw [coe_cyclesMap]; exact hfN)
  rw [hL_eq, hN_eq, map_add, map_add, hcap_div_zero N fL hfL_dim, hcap_div_zero L fN hfN_dim,
    add_zero, add_zero] at hpush_comm
  exact hpush_comm

end HodgeAtoms.Chow
