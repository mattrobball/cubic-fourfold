module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
public import HodgeAtoms.Nodes.«def».chow.open_restriction
public import TauCeti.AlgebraicGeometry.Chow.Localization
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! Restriction to an open subscheme commutes with the first Chern cap operator. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

open HodgeAtoms.LineIncidence

/-- Pointwise order comparison for `restrict_chernCap_single`. -/
@[blueprint "first_chern_cap_operator.restrict_ord_eq"]
lemma restrict_chernCap_ord_eq {Wu Wx : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral Wu] [AlgebraicGeometry.IsIntegral Wx] [IsLocallyNoetherian Wu] [IsLocallyNoetherian Wx]
    (ju : Wu ⟶ Wx) [IsOpenImmersion ju] [IsDominant ju]
    (Mx : Wx.Modules) (Mu : Wu.Modules)
    [SheafOfModules.isInvertible Wx Mx] [SheafOfModules.isInvertible Wu Mu]
    (eM : (Scheme.Modules.pullback ju).obj Mx ≅ Mu)
    (Ux : Wx.Opens) (hUx : Dense (Ux : Set Wx))
    (ex : (SheafOfModules.free (R := Wx.ringCatSheaf.over Ux) PUnit.{u+1}) ≅ Mx.over Ux)
    (hUu : Dense ((ju ⁻¹ᵁ Ux : Wu.Opens) : Set Wu))
    (eu : (SheafOfModules.free (R := Wu.ringCatSheaf.over (ju ⁻¹ᵁ Ux)) PUnit.{u+1}) ≅ Mu.over (ju ⁻¹ᵁ Ux))
    (u_eu : Γ(Wu, ju ⁻¹ᵁ Ux)ˣ)
    (heu : let uJu := (Scheme.Modules.pullbackPushforwardAdjunction ju).unit.app Mx
      eM.hom.app (ju ⁻¹ᵁ Ux) (uJu.app Ux (Scheme.Modules.trivializationGenerator Mx ex)) =
        (u_eu : Γ(Wu, ju ⁻¹ᵁ Ux)) • (Scheme.Modules.trivializationGenerator Mu eu))
    (hPullTriv : ∀ (V : Wx.Opens)
      (t : (SheafOfModules.free (R := Wx.ringCatSheaf.over V) PUnit.{u+1}) ≅ Mx.over V),
      ∃ (tu : (SheafOfModules.free (R := Wu.ringCatSheaf.over (ju ⁻¹ᵁ V)) PUnit.{u+1}) ≅ Mu.over (ju ⁻¹ᵁ V))
        (u_t : Γ(Wu, ju ⁻¹ᵁ V)ˣ),
        eM.hom.app (ju ⁻¹ᵁ V)
            (((Scheme.Modules.pullbackPushforwardAdjunction ju).unit.app Mx).app V
              (Scheme.Modules.trivializationGenerator Mx t)) =
          (u_t : Γ(Wu, ju ⁻¹ᵁ V)) • (Scheme.Modules.trivializationGenerator Mu tu))
    (w : Wu) :
    haveI : Nonempty Ux := hUx.nonempty.to_subtype
    haveI : Nonempty (ju ⁻¹ᵁ Ux) := hUu.nonempty.to_subtype
    let cX : Wx.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit Mx ex hUx ex
    let cU : Wu.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit Mu eu hUu eu
    let uEuF : Wu.functionFieldˣ := Units.map (Wu.germToFunctionField (ju ⁻¹ᵁ Ux)).hom u_eu
    let cX_U : Wu.functionFieldˣ := Units.map (Scheme.Hom.functionFieldMap ju).hom cX
    HodgeAtoms.Chow.rationalSectionDivisor Mx ex hUx (ju w) -
        HodgeAtoms.Chow.rationalSectionDivisor Mu eu hUu w =
      AlgebraicCycle.div (cX_U⁻¹ * cU * uEuF) w := by
  haveI : Nonempty Ux := hUx.nonempty.to_subtype
  haveI : Nonempty (ju ⁻¹ᵁ Ux) := hUu.nonempty.to_subtype
  intro cX cU uEuF cX_U
  let uJu := (Scheme.Modules.pullbackPushforwardAdjunction ju).unit.app Mx
  obtain ⟨Vx, tx, hVx⟩ := Scheme.Modules.exists_mem_trivialization Mx (ju w)
  haveI : Nonempty Vx := ⟨⟨ju w, hVx⟩⟩
  let Vu : Wu.Opens := ju ⁻¹ᵁ Vx
  have hwVu : w ∈ Vu := hVx
  haveI : Nonempty Vu := ⟨⟨w, hwVu⟩⟩
  obtain ⟨tu, u_tu, htu⟩ := hPullTriv Vx tx
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply Mx ex hUx tx hVx,
    HodgeAtoms.Chow.rationalSectionDivisor_apply Mu eu hUu tu hwVu,
    AlgebraicCycle.div_apply]
  haveI : Nonempty (Vx ⊓ Ux : Wx.Opens) :=
    Opens.nonempty_coeSort.mpr (hUx.inter_open_nonempty Vx Vx.isOpen ⟨ju w, hVx⟩)
  let VUx : Wx.Opens := Vx ⊓ Ux
  let VUu : Wu.Opens := ju ⁻¹ᵁ VUx
  have hVUuL : VUu ≤ Vu := Set.preimage_mono inf_le_left
  have hVUuR : VUu ≤ ju ⁻¹ᵁ Ux := Set.preimage_mono inf_le_right
  haveI : Nonempty VUu :=
    Opens.nonempty_coeSort.mpr (hUu.inter_open_nonempty Vu Vu.isOpen ⟨w, hwVu⟩)
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
    Mx tx ex (homOfLE inf_le_left : VUx ⟶ Vx) (homOfLE inf_le_right : VUx ⟶ Ux)
  have hrX : (Scheme.Modules.trivializationGeneratorRationalUnit Mx ex hUx tx : Wx.functionField) =
      Wx.germToFunctionField VUx (r : Γ(Wx, VUx)) * (cX : Wx.functionField) := by
    rw [Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      ← Scheme.Modules.rationalFunction_map Mx ex hUx (homOfLE inf_le_left : VUx ⟶ Vx),
      hr, Scheme.Modules.rationalFunction_smul,
      Scheme.Modules.rationalFunction_map Mx ex hUx (homOfLE inf_le_right : VUx ⟶ Ux),
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit]
  have hru : (Wu.presheaf.map (homOfLE hVUuL : VUu ⟶ Vu).op (u_tu : Γ(Wu, Vu))) •
        Mu.presheaf.map (homOfLE hVUuL : VUu ⟶ Vu).op
          (Scheme.Modules.trivializationGenerator Mu tu) =
      (ju.app VUx (r : Γ(Wx, VUx)) *
        Wu.presheaf.map (homOfLE hVUuR : VUu ⟶ ju ⁻¹ᵁ Ux).op (u_eu : Γ(Wu, ju ⁻¹ᵁ Ux))) •
        Mu.presheaf.map (homOfLE hVUuR : VUu ⟶ ju ⁻¹ᵁ Ux).op
          (Scheme.Modules.trivializationGenerator Mu eu) := by
    rw [← Mu.map_smul, ← htu, mul_smul, ← Mu.map_smul, ← heu]
    have hNatL : Mu.presheaf.map (homOfLE hVUuL : VUu ⟶ Vu).op
          (eM.hom.app Vu (uJu.app Vx (Scheme.Modules.trivializationGenerator Mx tx))) =
        eM.hom.app VUu (uJu.app VUx
          (Mx.presheaf.map (homOfLE inf_le_left : VUx ⟶ Vx).op
            (Scheme.Modules.trivializationGenerator Mx tx))) :=
      hPullUnitNat ju Mx Mu eM (homOfLE inf_le_left : VUx ⟶ Vx)
        (Scheme.Modules.trivializationGenerator Mx tx)
    have hNatR : Mu.presheaf.map (homOfLE hVUuR : VUu ⟶ ju ⁻¹ᵁ Ux).op
          (eM.hom.app (ju ⁻¹ᵁ Ux) (uJu.app Ux (Scheme.Modules.trivializationGenerator Mx ex))) =
        eM.hom.app VUu (uJu.app VUx
          (Mx.presheaf.map (homOfLE inf_le_right : VUx ⟶ Ux).op
            (Scheme.Modules.trivializationGenerator Mx ex))) :=
      hPullUnitNat ju Mx Mu eM (homOfLE inf_le_right : VUx ⟶ Ux)
        (Scheme.Modules.trivializationGenerator Mx ex)
    rw [hNatL, hNatR, hr]
    let s0 : ((Scheme.Modules.pullback ju).obj Mx).val.obj (op VUu) :=
      uJu.app VUx (Mx.presheaf.map (homOfLE inf_le_right : VUx ⟶ Ux).op
        (Scheme.Modules.trivializationGenerator Mx ex))
    have h1 : (uJu.app VUx ((r : Γ(Wx, VUx)) •
        Mx.presheaf.map (homOfLE inf_le_right : VUx ⟶ Ux).op
          (Scheme.Modules.trivializationGenerator Mx ex)) :
        ((Scheme.Modules.pullback ju).obj Mx).val.obj (op VUu)) =
        ju.app VUx (r : Γ(Wx, VUx)) • s0 :=
      (uJu.val.app (op VUx)).hom.map_smul (r : Γ(Wx, VUx)) _
    exact (congrArg (eM.hom.app VUu) h1).trans
      ((eM.hom.val.app (op VUu)).hom.map_smul (ju.app VUx (r : Γ(Wx, VUx))) s0)
  have hRatU := congrArg (Scheme.Modules.rationalFunction Mu eu hUu VUu) hru
  rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_smul,
    Scheme.Modules.rationalFunction_map, Scheme.Modules.rationalFunction_map,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit, map_mul] at hRatU
  have hGerml : Wu.germToFunctionField VUu
      (Wu.presheaf.map (homOfLE hVUuL : VUu ⟶ Vu).op (u_tu : Γ(Wu, Vu))) =
      Wu.germToFunctionField Vu (u_tu : Γ(Wu, Vu)) :=
    Wu.presheaf.germ_res_apply (homOfLE hVUuL) (genericPoint Wu) _ _
  have hGermr : Wu.germToFunctionField VUu
      (Wu.presheaf.map (homOfLE hVUuR : VUu ⟶ ju ⁻¹ᵁ Ux).op (u_eu : Γ(Wu, ju ⁻¹ᵁ Ux))) =
      (uEuF : Wu.functionField) :=
    Wu.presheaf.germ_res_apply (homOfLE hVUuR) (genericPoint Wu) _ _
  have hGermJ : Wu.germToFunctionField VUu (ju.app VUx (r : Γ(Wx, VUx))) =
      (Scheme.Hom.functionFieldMap ju) (Wx.germToFunctionField VUx (r : Γ(Wx, VUx))) := by
    have h := congrArg (fun φ => φ (r : Γ(Wx, VUx)))
      (Scheme.Hom.germToFunctionField_functionFieldMap ju VUx)
    simp only [ConcreteCategory.comp_apply] at h
    exact h.symm
  rw [hGerml, hGermr, hGermJ] at hRatU
  have hOrdTu0 : Wu.ord (Wu.germToFunctionField Vu (u_tu : Γ(Wu, Vu))) w = 0 :=
    Scheme.ord_of_isUnit u_tu.isUnit hwVu
  have hTuNe : Wu.germToFunctionField Vu (u_tu : Γ(Wu, Vu)) ≠ 0 :=
    (u_tu.isUnit.map (Wu.germToFunctionField Vu).hom).ne_zero
  have hRNe : Wx.germToFunctionField (Vx ⊓ Ux) (r : Γ(Wx, Vx ⊓ Ux)) ≠ 0 :=
    (r.isUnit.map (Wx.germToFunctionField (Vx ⊓ Ux)).hom).ne_zero
  have hRJNe : Scheme.Hom.functionFieldMap ju (Wx.germToFunctionField (Vx ⊓ Ux) (r : Γ(Wx, Vx ⊓ Ux))) ≠ 0 :=
    ((r.isUnit.map (Wx.germToFunctionField (Vx ⊓ Ux)).hom).map (Scheme.Hom.functionFieldMap ju).hom).ne_zero
  have hOrdX := congrArg (fun z => Wx.ord z (ju w)) hrX
  rw [Scheme.ord_mul hRNe (Units.ne_zero cX)] at hOrdX
  have hOrdU := congrArg (fun z => Wu.ord z w) hRatU
  rw [Scheme.ord_mul hTuNe (Units.ne_zero _), hOrdTu0, zero_add,
    Scheme.ord_mul (mul_ne_zero hRJNe (Units.ne_zero uEuF)) (Units.ne_zero cU),
    Scheme.ord_mul hRJNe (Units.ne_zero uEuF),
    TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ju] at hOrdU
  have hOrdCX : Wu.ord (cX_U : Wu.functionField) w = Wx.ord (cX : Wx.functionField) (ju w) :=
    TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ju (cX : Wx.functionField) w
  have h1 : ((cX_U⁻¹ * cU : Wu.functionFieldˣ) : Wu.functionField) ≠ 0 := Units.ne_zero _
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    Scheme.ord_inv, Scheme.ord_inv,
    Units.val_mul, Scheme.ord_mul h1 (Units.ne_zero uEuF),
    Units.val_mul, Scheme.ord_mul (Units.ne_zero cX_U⁻¹) (Units.ne_zero cU),
    Units.val_inv_eq_inv_val, Scheme.ord_inv, hOrdCX]
  linarith

/-- For an open immersion `j : U ⟶ X` over `k`, a point `x` of dimension `n + 1` and a point `u` of `U` over it, restriction to `U` of the class of the cap product `c₁(L) ∩ [x]` equals the class of `c₁(j^* L) ∩ ([x]|_U)`. -/
@[blueprint "first_chern_cap_operator.restrict_single"]
lemma restrict_chernCap_single (k : Type u) [Field k]
    {X U : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [U.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (CommRingCat.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] {n : ℤ}
    (x : X) (hx : x ∈ pointsOfDimension X (n + 1)) (u : U) (hu : j u = x) :
    let αx : cyclesOfDimension X (n + 1) :=
      ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
    TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n)
        (cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle k L αx)) =
      cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle k ((Scheme.Modules.pullback j).obj L)
        (cyclesRestrict k j αx)) := by
  classical
  intro αx
  have hRes : ∀ {m : ℤ} (c : cyclesOfDimension X m),
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (cycleClass c) = cycleClass (cyclesRestrict k j c) :=
    fun c => TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass k j c
  have hu_dim : u ∈ pointsOfDimension U (n + 1) := by
    rw [mem_pointsOfDimension] at hx ⊢
    rwa [← TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion k j, hu]
  have hResSingle : cyclesRestrict k j αx =
      ⟨Function.locallyFinsuppWithin.single u (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hu_dim⟩ := by
    apply Subtype.ext; ext v
    rw [cyclesRestrict_apply]
    change Function.locallyFinsuppWithin.single x (1 : ℤ) (j v) =
      Function.locallyFinsuppWithin.single u (1 : ℤ) v
    rw [Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply, ← hu]
    by_cases huv : u = v
    · subst huv; simp
    · have hjuv : j u ≠ j v := fun h => huv (j.isOpenEmbedding.injective h)
      simp [Ne.symm huv, Ne.symm hjuv]
  rw [hResSingle]
  let Wx := cycleComponent X x
  let ix := cycleComponentι X x
  let Wu := cycleComponent U u
  let iu := cycleComponentι U u
  have hRange : Set.range (iu ≫ j) ⊆ closure ({x} : Set X) := by
    rintro _ ⟨w, rfl⟩
    have hw : iu w ∈ closure ({u} : Set U) := by
      have h : iu w ∈ Set.range iu := Set.mem_range_self w
      change iu w ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal
        (X := U) ⟨closure {u}, isClosed_closure⟩).subschemeι at h
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
      exact h
    rw [← hu]
    simpa [Set.image_singleton] using image_closure_subset_closure_image j.continuous ⟨iu w, hw, rfl⟩
  have hLeKer : ix.ker ≤ (iu ≫ j).ker := by
    change (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι.ker ≤ _
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (iu ≫ j) hRange
  let ju : Wu ⟶ Wx := IsClosedImmersion.lift ix (iu ≫ j) hLeKer
  have hju_fac : ju ≫ ix = iu ≫ j := IsClosedImmersion.lift_fac ix (iu ≫ j) hLeKer
  haveI : IsOpenImmersion ju := by
    have hComap : (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).comap j =
        Scheme.IdealSheafData.vanishingIdeal ⟨closure {u}, isClosed_closure⟩ := by
      rw [← hu]; exact Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply j u
    have hLift : ∀ (s : PullbackCone ix j), iu.ker ≤ s.snd.ker := fun s => by
      change (Scheme.IdealSheafData.vanishingIdeal ⟨closure {u}, isClosed_closure⟩).subschemeι.ker ≤ _
      rw [Scheme.IdealSheafData.ker_subschemeι, ← hComap,
        ← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, ← s.condition]
      have hIx : Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩ = ix.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
      rw [hIx]
      exact Scheme.Hom.le_ker_comp s.fst ix
    have hpb : IsPullback ju iu ix j := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hju_fac
        (fun s => IsClosedImmersion.lift iu s.snd (hLift s))
        (fun s => by
          apply (cancel_mono ix).mp
          rw [Category.assoc, hju_fac, ← Category.assoc,
            IsClosedImmersion.lift_fac iu s.snd (hLift s), s.condition])
        (fun s => IsClosedImmersion.lift_fac iu s.snd (hLift s))
        (fun s m _ hm2 => by
          apply (cancel_mono iu).mp
          rw [hm2, IsClosedImmersion.lift_fac iu s.snd (hLift s)]))
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  have : IsDominant ju :=
    ⟨ju.isOpenEmbedding.isOpen_range.dense ⟨ju (genericPoint Wu), Set.mem_range_self _⟩⟩
  let Mx := (Scheme.Modules.pullback ix).obj L
  let Mu := (Scheme.Modules.pullback iu).obj ((Scheme.Modules.pullback j).obj L)
  let eM : (Scheme.Modules.pullback ju).obj Mx ≅ Mu :=
    (Scheme.Modules.pullbackComp ju ix).app L ≪≫
      (Scheme.Modules.pullbackCongr hju_fac).app L ≪≫
      (Scheme.Modules.pullbackComp iu j).symm.app L
  let adjJu := Scheme.Modules.pullbackPushforwardAdjunction ju
  let uJu := adjJu.unit.app Mx
  have hPullTriv : ∀ (V : Wx.Opens)
      (t : _root_.SheafOfModules.free (R := Wx.ringCatSheaf.over V) PUnit ≅ Mx.over V),
      ∃ (t' : _root_.SheafOfModules.free (R := Wu.ringCatSheaf.over (ju ⁻¹ᵁ V)) PUnit ≅
          Mu.over (ju ⁻¹ᵁ V))
        (u' : Γ(Wu, ju ⁻¹ᵁ V)ˣ),
        eM.hom.app (ju ⁻¹ᵁ V) (uJu.app V (Scheme.Modules.trivializationGenerator Mx t)) =
          (u' : Γ(Wu, ju ⁻¹ᵁ V)) • Scheme.Modules.trivializationGenerator Mu t' := fun V t =>
    hUnitToMod_triv_unit Mu (ju ⁻¹ᵁ V)
      (eM.hom.app (ju ⁻¹ᵁ V) (uJu.app V (Scheme.Modules.trivializationGenerator Mx t)))
      (hPullUnitIso ju Mx Mu eM V (Scheme.Modules.trivializationGenerator Mx t)
        (hTrivUnitIso Mx V t))
  let hEx := TauCeti.SheafOfModules.exists_dense_open_trivialization Mx
  let Ux := hEx.choose
  let hUx := hEx.choose_spec.2.1
  let ex := hEx.choose_spec.2.2.some
  have : Nonempty Ux := hUx.nonempty.to_subtype
  let Uu : Wu.Opens := ju ⁻¹ᵁ Ux
  have hUu_ne : (Uu : Set Wu).Nonempty := by
    obtain ⟨y, ⟨w, rfl⟩, hyU⟩ := hUx.inter_open_nonempty _ ju.isOpenEmbedding.isOpen_range
      ⟨ju (genericPoint Wu), Set.mem_range_self _⟩
    exact ⟨w, hyU⟩
  have : Nonempty Uu := Opens.nonempty_coeSort.mpr hUu_ne
  have hUu : Dense (Uu : Set Wu) := Uu.isOpen.dense hUu_ne
  obtain ⟨eu, u_eu, heu⟩ := hPullTriv Ux ex
  change TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j
      (HodgeAtoms.Chow.cyclesChernCap k L ⟨Function.locallyFinsuppWithin.single x 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) =
    HodgeAtoms.Chow.cyclesChernCap k ((Scheme.Modules.pullback j).obj L)
      ⟨Function.locallyFinsuppWithin.single u 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hu_dim⟩
  rw [HodgeAtoms.Chow.cyclesChernCap_eq_of_section k L hx ex hUx,
    HodgeAtoms.Chow.cyclesChernCap_eq_of_section k ((Scheme.Modules.pullback j).obj L) hu_dim eu hUu,
    hRes, cycleClass_eq_cycleClass_iff]
  let : Wu.Over (Spec (CommRingCat.of k)) := ⟨iu ≫ (U ↘ Spec (CommRingCat.of k))⟩
  have : iu.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Wu ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (iu ≫ (U ↘ Spec (CommRingCat.of k))))
  have : IsLocallyNoetherian Wu := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent u
  let cX : Wx.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit Mx ex hUx ex
  let cU : Wu.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit Mu eu hUu eu
  let uEuF : Wu.functionFieldˣ := Units.map (Wu.germToFunctionField Uu).hom u_eu
  let cX_U : Wu.functionFieldˣ := Units.map (Scheme.Hom.functionFieldMap ju).hom cX
  refine mem_ratEquiv_of_coe_eq_map_div iu
    (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hu_dim)
    (cX_U⁻¹ * cU * uEuF) ?_
  rw [AddSubgroup.coe_sub]
  ext v
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, cyclesRestrict_apply]
  by_cases hv : v ∈ Set.range iu
  · obtain ⟨w, rfl⟩ := hv
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion]
    have hjv : j (iu w) = ix (ju w) := by
      rw [← Scheme.Hom.comp_apply, ← hju_fac, Scheme.Hom.comp_apply]
    rw [hjv, AlgebraicCycle.map_height_apply_of_isClosedImmersion]
    exact restrict_chernCap_ord_eq ju Mx Mu eM Ux hUx ex hUu eu u_eu heu hPullTriv w
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hv,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hv, sub_zero]
    apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
    rintro ⟨w, hw⟩
    apply hv
    have hcl : j v ∈ closure ({j u} : Set X) := by
      rw [hu, ← hw]
      have h : ix w ∈ Set.range ix := Set.mem_range_self w
      change ix w ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal
        (X := X) ⟨closure {x}, isClosed_closure⟩).subschemeι at h
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
      exact h
    have hv_cl : v ∈ closure ({u} : Set U) :=
      j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image {u} ▸
        (by simpa [Set.image_singleton] using hcl)
    have hv_ran : v ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal
        (X := U) ⟨closure {u}, isClosed_closure⟩).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hv_cl
    exact hv_ran

/-- For an open immersion `j : U ⟶ X` over `k` with `X` quasi-compact, restriction to `U` commutes with the first Chern cap operator: `(c₁(L) ∩ β)|_U = c₁(j^* L) ∩ (β|_U)`. -/
@[blueprint "first_chern_cap_operator.restrict"]
lemma ChowGroup.restrict_chernCap (k : Type u) [Field k]
    {X U : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [U.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U] [CompactSpace X]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (CommRingCat.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] {n : ℤ}
    (β : ChowGroup X (n + 1)) :
    TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n)
        (HodgeAtoms.Chow.ChowGroup.chernCap k L (n := n) β) =
      HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback j).obj L) (n := n)
        (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n + 1) β) := by
  classical
  obtain ⟨γ, rfl⟩ := cycleClass_surjective β
  -- On a compact scheme, `γ` has finite support, so it is a finite `ℤ`-linear combination of
  -- single-point cycles `[V(x)]`.
  have hfin : γ.val.support.Finite := by
    have hcov : ∀ z : X, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ (O ∩ γ.val.support).Finite := by
      intro z
      obtain ⟨t, ht, hft⟩ := γ.val.supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
      exact ⟨O, hO, hzO, hft.subset (Set.inter_subset_inter_left _ hOt)⟩
    choose O hO hzO hfinO using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO (fun z _ => Set.mem_iUnion.mpr ⟨z, hzO z⟩)
    refine (F.finite_toSet.biUnion fun z _ => hfinO z).subset ?_
    intro x hx
    obtain ⟨z, hzF, hxO⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Set.mem_biUnion hzF ⟨hxO, hx⟩
  let s := hfin.toFinset
  have hγ_sum : γ = ∑ x ∈ s.attach,
      γ.val x.1 • ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension
          (mem_cyclesOfDimension_iff.mp γ.2 (hfin.mem_toFinset.mp x.2))⟩ := by
    apply Subtype.ext
    ext y
    let evalY : cyclesOfDimension X (n + 1) →+ ℤ :=
      { toFun := fun c => (c : AlgebraicCycle X ℤ) y
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change evalY γ = evalY _
    rw [map_sum]
    by_cases hy : y ∈ s
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · change γ.val y = γ.val y * Function.locallyFinsuppWithin.single y (1 : ℤ) y
        simp
      · intro x _ hne
        have hne' : x.1 ≠ y := fun h => hne (Subtype.ext h)
        change γ.val x.1 * Function.locallyFinsuppWithin.single x.1 (1 : ℤ) y = 0
        simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hne']
      · intro h; exact absurd (Finset.mem_attach s ⟨y, hy⟩) h
    · have hy0 : γ.val y = 0 := by
        by_contra hne
        exact hy (hfin.mem_toFinset.mpr hne)
      rw [show evalY γ = γ.val y from rfl, hy0]
      symm
      apply Finset.sum_eq_zero
      intro x _
      have hne' : x.1 ≠ y := fun h => hy (h ▸ x.2)
      change γ.val x.1 * Function.locallyFinsuppWithin.single x.1 (1 : ℤ) y = 0
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hne']
  rw [hγ_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  have hx : x.1 ∈ pointsOfDimension X (n + 1) :=
    mem_cyclesOfDimension_iff.mp γ.2 (hfin.mem_toFinset.mp x.2)
  let αx : cyclesOfDimension X (n + 1) :=
    ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
  change TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j
      (HodgeAtoms.Chow.ChowGroup.chernCap k L (cycleClass αx)) =
    HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback j).obj L)
      (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (cycleClass αx))
  have hRes : ∀ {m : ℤ} (c : cyclesOfDimension X m),
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (cycleClass c) = cycleClass (cyclesRestrict k j c) :=
    fun c => TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass k j c
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass, hRes αx,
    HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  by_cases hmem : x.1 ∈ Set.range j
  · obtain ⟨u, hu⟩ := hmem
    exact restrict_chernCap_single k j L x.1 hx u hu
  · -- `x.1 ∉ Set.range j`: both sides are `0`!
    have hResZero : cyclesRestrict k j αx = 0 := by
      apply Subtype.ext; ext v
      rw [cyclesRestrict_apply]
      change Function.locallyFinsuppWithin.single x.1 (1 : ℤ) (j v) = 0
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
      intro h; exact absurd ⟨v, h⟩ hmem
    rw [hResZero, map_zero]
    rw [HodgeAtoms.Chow.cyclesChernCap_eq_of_section k L hx
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X x.1)).obj L)).choose_spec.2.2.some
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X x.1)).obj L)).choose_spec.2.1, hRes]
    have hZero : ∀ (c : AlgebraicCycle (cycleComponent X x.1) ℤ)
        (hc : AlgebraicCycle.map (cycleComponentι X x.1) height height c ∈ cyclesOfDimension X n),
        cyclesRestrict k j ⟨AlgebraicCycle.map (cycleComponentι X x.1) height height c, hc⟩ = 0 := by
      intro c hc
      apply Subtype.ext; ext v
      rw [cyclesRestrict_apply]
      apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
      rintro ⟨w, hw⟩
      have hcl : j v ∈ closure ({x.1} : Set X) := by
        rw [← hw]
        have h : (cycleComponentι X x.1) w ∈ Set.range (cycleComponentι X x.1) := Set.mem_range_self w
        change (cycleComponentι X x.1) w ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal
          (X := X) ⟨closure {x.1}, isClosed_closure⟩).subschemeι at h
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
        exact h
      have hspec : x.1 ⤳ j v := specializes_iff_mem_closure.mpr hcl
      exact hmem (hspec.mem_open j.isOpenEmbedding.isOpen_range ⟨v, rfl⟩)
    rw [hZero, map_zero]

end HodgeAtoms.Chow
