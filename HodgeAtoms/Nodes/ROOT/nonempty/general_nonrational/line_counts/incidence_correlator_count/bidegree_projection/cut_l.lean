module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.chart_triv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.ord
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.L.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWNoeth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWProper
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma hCutL (m n : ℕ) :
    haveI := (H1k (m + 1) n).property
    HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (m + 1) n).obj (n := ((m + n : ℕ) : ℤ))
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + 1) n))
          (((m + n : ℕ) : ℤ) + 1))) =
      ChowGroup.pushforward (ιL m n)
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) ((m + n : ℕ) : ℤ))) := by
  classical
  haveI := (H1k (m + 1) n).property
  let X := W (m + 1) n
  let Z := W m n
  let pr1 : X ⟶ (P (m + 1)).left := pullback.fst (P (m + 1)).hom (P n).hom
  let pr2 : X ⟶ (P n).left := pullback.snd (P (m + 1)).hom (P n).hom
  have hXdim : topologicalKrullDim X = ((m + n + 1 : ℕ) : WithBot ℕ∞) := by
    simpa [X, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hW_dim (m + 1) n
  have hZdim : topologicalKrullDim Z = ((m + n : ℕ) : WithBot ℕ∞) := hW_dim m n
  have hFundX := hFundSingle (X := X) (m + n + 1) hXdim
  have hFundZ := hFundSingle (X := Z) (m + n) hZdim
  have hDimCast : (((m + n : ℕ) : ℤ) + 1) = ((m + n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hGenMem : genericPoint X ∈ pointsOfDimension X (((m + n : ℕ) : ℤ) + 1) := by
    rw [hDimCast, mem_pointsOfDimension]
    refine ⟨m + n + 1, ?_, rfl⟩
    have hco : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      ℂ (genericPoint X)
    simp only [hco, WithBot.coe_zero, zero_add, hXdim] at hsum
    exact WithBot.coe_injective hsum
  have hFundX' : HodgeAtoms.Chow.closedSubschemeCycle (𝟙 X) (((m + n : ℕ) : ℤ) + 1) =
      ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hGenMem⟩ := by
    apply Subtype.ext
    have hgen : ∀ (a b : ℤ) (hab : a = b),
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 X) a : AlgebraicCycle X ℤ) =
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 X) b : AlgebraicCycle X ℤ) := by
      rintro a _ rfl; rfl
    rw [hgen _ _ hDimCast, hFundX]
  rw [hFundX', hFundZ, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass, ChowGroup.pushforward_cycleClass]
  -- On the integral scheme `X`, `cycleComponentι X (genericPoint X)` is an isomorphism!
  have hGenIso : IsIso (cycleComponentι X (genericPoint X)) := by
    change IsIso (Scheme.IdealSheafData.vanishingIdeal
      (X := X) ⟨closure {genericPoint X}, isClosed_closure⟩).subschemeι
    rw [Scheme.isIso_subschemeι_iff_eq_bot,
      show (⟨closure {genericPoint X}, isClosed_closure⟩ : TopologicalSpace.Closeds X) = ⊤ from
        SetLike.ext' (genericPoint_spec X),
      Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  -- Define the dense open `Ulast = pr1 ⁻¹ᵁ U (m + 1) ℂ (Fin.last (m + 1))` and its trivialization
  -- of `H1k (m + 1) n` coming from `chartIso 1 (X (Fin.last (m + 1)))`.
  let UlastP : (P (m + 1)).left.Opens := ProjectiveSpace.U (m + 1) ℂ (Fin.last (m + 1))
  let Ulast : X.Opens := pr1 ⁻¹ᵁ UlastP
  have hUlast_ne : (Ulast : Set X).Nonempty := by
    have h1 : Nonempty UlastP.toScheme := by
      let p0 : Spec (CommRingCat.of (MvPolynomial (Fin (m + 1)) ℂ)) := ⟨⊥, Ideal.isPrime_bot⟩
      let hIso := ProjectiveSpace.chart (n := m + 1) (R := ℂ) (Fin.last (m + 1))
      have hp0 : hIso p0 ∈ (UlastP : Set (P (m + 1)).left) := by
        have hr : hIso p0 ∈ (hIso.opensRange : (P (m + 1)).left.Opens) := ⟨p0, rfl⟩
        rw [ProjectiveSpace.opensRange_chart (n := m + 1) (R := ℂ) (Fin.last (m + 1))] at hr
        exact hr
      exact ⟨⟨hIso p0, hp0⟩⟩
    obtain ⟨x1⟩ := h1
    obtain ⟨x2⟩ := (inferInstance : Nonempty (P n).left)
    have hSurj : Function.Surjective pr1 := by
      have : Surjective (P n).hom := ⟨fun z => ⟨x2, Subsingleton.elim _ _⟩⟩
      have : Surjective pr1 := inferInstance
      exact this.surj
    obtain ⟨w, hw⟩ := hSurj x1.1
    exact ⟨w, show pr1 w ∈ UlastP from hw.symm ▸ x1.2⟩
  have hUlast_dense : Dense (Ulast : Set X) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨z, _, hzU, hzL⟩ := PreirreducibleSpace.isPreirreducible_univ U (Ulast : Set X)
      hU Ulast.isOpen (by simpa using hUne) (by simpa using hUlast_ne)
    exact ⟨z, hzU, hzL⟩
  -- Pull back the global section `X_{last}` of `O(1)` along `q := ιG ≫ pr1`, and evaluate
  -- `rationalSectionDivisor` on `U_last` (= 0) and on the polynomial charts `U_{j.castSucc} × U_r`
  -- (= 1 at `ιL (genericPoint Z)`, 0 elsewhere).
  let Wg := cycleComponent X (genericPoint X)
  let ιG : Wg ⟶ X := cycleComponentι X (genericPoint X)
  let q : Wg ⟶ (P (m + 1)).left := ιG ≫ pr1
  let MG : Wg.Modules := (Scheme.Modules.pullback ιG).obj (H1k (m + 1) n).obj
  haveI : SheafOfModules.isInvertible Wg MG := inferInstance
  let eQ : (Scheme.Modules.pullback q).obj (O1k (m + 1)).obj ≅ MG :=
    (Scheme.Modules.pullbackComp ιG pr1).symm.app (O1k (m + 1)).obj
  let adjQ := Scheme.Modules.pullbackPushforwardAdjunction q
  let uQ := adjQ.unit.app (O1k (m + 1)).obj
  -- Helper: for each `i`, construct the trivialization `chartTrivG i` of `MG` over `q ⁻¹ᵁ U_i`
  -- whose distinguished generator IS `eQ.hom.app (q ⁻¹ᵁ U_i) (uQ.app U_i (chartGenerator 1 (X i)))`!
  let sP : Γ((O1k (m + 1)).obj, ⊤) :=
    Proj.toTwistingSheaf (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 2)) ℂ) (j := 1) (n := 1)
      rfl ⊤ ⟨MvPolynomial.X (Fin.last (m + 1)), MvPolynomial.isHomogeneous_X ℂ _⟩
  let sG : Γ(MG, ⊤) := eQ.hom.app ⊤ (uQ.app ⊤ sP)
  -- Show on each `U_i` that `sP|_{U_i} = xDiv i last • chartGenerator 1 (X i)`.
  have hsP_chart : ∀ (i : Fin (m + 2)),
      (O1k (m + 1)).obj.presheaf.map (homOfLE le_top : ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op sP =
        ProjectiveSpace.xDiv (n := m + 1) (R := ℂ) i (Fin.last (m + 1)) •
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
            (MvPolynomial.isHomogeneous_X ℂ i)
            (ProjectiveSpace.U (m + 1) ℂ i) le_rfl := by
    intro i
    apply Subtype.ext
    funext x
    change sP.val ⟨x.1, trivial⟩ =
      ((ProjectiveSpace.xDiv (n := m + 1) (R := ℂ) i (Fin.last (m + 1))).val x).val *
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X ℂ i)
          (ProjectiveSpace.U (m + 1) ℂ i) le_rfl).val x
    dsimp only [ProjectiveSpace.xDiv]
    erw [Proj.val_awayToSection_mk_apply]
    have hCG := Proj.twistingSheaf.chartGenerator_apply 1 (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) (ProjectiveSpace.U (m + 1) ℂ i) le_rfl x
    rw [hCG]
    change Localization.mk (MvPolynomial.X (Fin.last (m + 1))) ⟨1, _⟩ =
      Localization.mk (MvPolynomial.X (Fin.last (m + 1))) ⟨MvPolynomial.X i ^ 1, _⟩ *
        Localization.mk (MvPolynomial.X i ^ 1) ⟨1, _⟩
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    ring
  have hChartTrivExists : ∀ (i : Fin (m + 2)),
      ∃ (t : _root_.SheafOfModules.free
            (R := Wg.ringCatSheaf.over (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) PUnit ≅
          MG.over (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i))
        (u : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)ˣ),
        eQ.hom.app (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)
          (uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
            (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
              (MvPolynomial.isHomogeneous_X ℂ i)
              (ProjectiveSpace.U (m + 1) ℂ i) le_rfl)) =
          (u : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) •
            Scheme.Modules.trivializationGenerator MG t :=
    fun i => hChartTrivG m n i
  let chartTrivG (i : Fin (m + 2)) := (hChartTrivExists i).choose
  let chartUnitG (i : Fin (m + 2)) : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)ˣ :=
    (hChartTrivExists i).choose_spec.choose
  have hChartTrivG_gen (i : Fin (m + 2)) :
      eQ.hom.app (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)
        (uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
          (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
            (MvPolynomial.isHomogeneous_X ℂ i)
            (ProjectiveSpace.U (m + 1) ℂ i) le_rfl)) =
        (chartUnitG i : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) •
          Scheme.Modules.trivializationGenerator MG (chartTrivG i) :=
    (hChartTrivExists i).choose_spec.choose_spec
  let UlastG : Wg.Opens := q ⁻¹ᵁ UlastP
  have hUlastG_eq : UlastG = ιG ⁻¹ᵁ Ulast := rfl
  have hUlastG_dense : Dense (UlastG : Set Wg) := by
    rw [hUlastG_eq, dense_iff_inter_open]
    intro U hU hUne
    let hHomeo := (asIso ιG).schemeIsoToHomeo
    obtain ⟨y, hyU, hyL⟩ := dense_iff_inter_open.mp hUlast_dense (hHomeo '' U)
      (hHomeo.isOpenMap U hU) (hUne.image hHomeo)
    obtain ⟨z, hzU, rfl⟩ := hyU
    exact ⟨z, hzU, hyL⟩
  let eG := chartTrivG (Fin.last (m + 1))
  -- NOW `hsG_chart` IS 4 LINES!!
  have hsG_chart : ∀ (i : Fin (m + 2)),
      MG.presheaf.map (homOfLE le_top : q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op sG =
        (q.app (ProjectiveSpace.U (m + 1) ℂ i) (ProjectiveSpace.xDiv i (Fin.last (m + 1))) *
          (chartUnitG i : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i))) •
          Scheme.Modules.trivializationGenerator MG (chartTrivG i) := by
    intro i
    have hNat1 : MG.presheaf.map (homOfLE le_top : q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op
          (eQ.hom.app ⊤ (uQ.app ⊤ sP)) =
        eQ.hom.app (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)
          (((Scheme.Modules.pullback q).obj (O1k (m + 1)).obj).presheaf.map
            (homOfLE le_top : q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op (uQ.app ⊤ sP)) := by
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (eQ.hom.val.naturality (homOfLE le_top : q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op))
        (uQ.app ⊤ sP)).symm
    have hNat2 : ((Scheme.Modules.pullback q).obj (O1k (m + 1)).obj).presheaf.map
          (homOfLE le_top : q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op (uQ.app ⊤ sP) =
        uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
          ((O1k (m + 1)).obj.presheaf.map
            (homOfLE le_top : ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op sP) := by
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (uQ.val.naturality (homOfLE le_top : ProjectiveSpace.U (m + 1) ℂ i ⟶ ⊤).op)) sP).symm
    change MG.presheaf.map _ (eQ.hom.app ⊤ (uQ.app ⊤ sP)) = _
    rw [hNat1, hNat2, hsP_chart i]
    let s1 : Γ((Scheme.Modules.pullback q).obj (O1k (m + 1)).obj,
        q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i) :=
      uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X ℂ i) (ProjectiveSpace.U (m + 1) ℂ i) le_rfl)
    have hSmul1 : (uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
        (ProjectiveSpace.xDiv i (Fin.last (m + 1)) •
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
            (MvPolynomial.isHomogeneous_X ℂ i) (ProjectiveSpace.U (m + 1) ℂ i) le_rfl) :
          Γ((Scheme.Modules.pullback q).obj (O1k (m + 1)).obj,
            q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) =
        (q.app (ProjectiveSpace.U (m + 1) ℂ i) (ProjectiveSpace.xDiv i (Fin.last (m + 1)))) • s1 :=
      (uQ.val.app (op (ProjectiveSpace.U (m + 1) ℂ i))).hom.map_smul _ _
    erw [hSmul1]
    rw [Scheme.Modules.Hom.app_smul, show eQ.hom.app _ s1 = _ from hChartTrivG_gen i, smul_smul]
  -- Apply `cyclesChernCap_eq_of_section` with `eG`, then evaluate `rationalSectionDivisor`!
  rw [HodgeAtoms.Chow.cyclesChernCap_eq_of_section ℂ (H1k (m + 1) n).obj hGenMem eG hUlastG_dense,
    cycleClass_eq_cycleClass_iff]
  have hU_ne : Nonempty UlastG := by
    obtain ⟨u, hu⟩ := hUlast_ne
    exact ⟨⟨(asIso ιG).inv u, by
      change pr1 (((asIso ιG).inv ≫ (asIso ιG).hom) u) ∈ UlastP
      rw [(asIso ιG).inv_hom_id]; exact hu⟩⟩
  let u0 : Wg.functionFieldˣ :=
    Scheme.Modules.trivializationGeneratorRationalUnit MG eG hUlastG_dense eG
  let u0_last : Wg.functionFieldˣ :=
    Units.map (Wg.germToFunctionField UlastG).hom.toMonoidHom (chartUnitG (Fin.last (m + 1)))
  let u0' : Wg.functionFieldˣ := u0_last * u0
  let : Wg.Over (Spec (CommRingCat.of ℂ)) := ⟨ιG ≫ (X ↘ Spec (CommRingCat.of ℂ))⟩
  have : ιG.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Wg ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (ιG ≫ (X ↘ Spec (CommRingCat.of ℂ))))
  have : IsLocallyNoetherian Wg := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent (genericPoint X)
  have hOrdUnit : ∀ (V : Wg.Opens) [Nonempty V] (u : Γ(Wg, V)ˣ) (v : Wg), v ∈ V →
      Wg.ord (Wg.germToFunctionField V (u : Γ(Wg, V))) v = 0 := by
    intro V _ u v hv
    have h1 : 0 ≤ Wg.ord (Wg.germToFunctionField V (u : Γ(Wg, V))) v :=
      TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg (u : Γ(Wg, V)) hv
    have h2 : 0 ≤ Wg.ord (Wg.germToFunctionField V ((u⁻¹ : Γ(Wg, V)ˣ) : Γ(Wg, V))) v :=
      TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg
        ((u⁻¹ : Γ(Wg, V)ˣ) : Γ(Wg, V)) hv
    have hne1 : Wg.germToFunctionField V (u : Γ(Wg, V)) ≠ 0 :=
      (Units.map (Wg.germToFunctionField V).hom.toMonoidHom u).ne_zero
    have hne2 : Wg.germToFunctionField V ((u⁻¹ : Γ(Wg, V)ˣ) : Γ(Wg, V)) ≠ 0 :=
      (Units.map (Wg.germToFunctionField V).hom.toMonoidHom u⁻¹).ne_zero
    have hprod : Wg.ord (Wg.germToFunctionField V (u : Γ(Wg, V))) v +
        Wg.ord (Wg.germToFunctionField V ((u⁻¹ : Γ(Wg, V)ˣ) : Γ(Wg, V))) v = 0 := by
      rw [← Scheme.ord_mul hne1 hne2, ← map_mul, Units.mul_inv, map_one]
      exact congrFun Scheme.ord_one v
    omega
  refine mem_ratEquiv_of_coe_eq_map_div ιG
    (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hGenMem) (u0'⁻¹) ?_
  ext x
  rw [AddSubgroup.coe_sub, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, coe_cyclesPushforward]
  change AlgebraicCycle.map ιG height height (HodgeAtoms.Chow.rationalSectionDivisor MG eG hUlastG_dense) x -
      AlgebraicCycle.map (ιL m n) height height (Function.locallyFinsuppWithin.single (genericPoint Z) 1) x =
    AlgebraicCycle.map ιG height height (AlgebraicCycle.div (u0'⁻¹)) x
  obtain ⟨w, rfl⟩ : ∃ w : Wg, ιG w = x := ⟨(asIso ιG).inv x, by
    change ((asIso ιG).inv ≫ (asIso ιG).hom) x = x
    rw [(asIso ιG).inv_hom_id]; rfl⟩
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply]
  rw [sub_eq_iff_eq_add]
  have hRat_sG : ∀ (V : Wg.Opens) [Nonempty V],
      Scheme.Modules.rationalFunction MG eG hUlastG_dense V
        (MG.presheaf.map (homOfLE le_top : V ⟶ ⊤).op sG) = (u0' : Wg.functionField) := by
    intro V _
    rw [Scheme.Modules.rationalFunction_map MG eG hUlastG_dense (homOfLE le_top : V ⟶ ⊤),
      ← Scheme.Modules.rationalFunction_map MG eG hUlastG_dense (homOfLE le_top : UlastG ⟶ ⊤),
      hsG_chart (Fin.last (m + 1)), ProjectiveSpace.xDiv_self]
    erw [RingHom.map_one, one_mul]
    rw [Scheme.Modules.rationalFunction_smul,
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit MG eG hUlastG_dense eG]
    rfl
  have hMemCov : q w ∈ ⨆ i : Fin (m + 2), ProjectiveSpace.U (m + 1) ℂ i := by
    rw [ProjectiveSpace.iSup_U]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hMemCov
  induction i using Fin.lastCases with
  | last =>
    rw [HodgeAtoms.Chow.rationalSectionDivisor_apply MG eG hUlastG_dense eG hi]
    refine Eq.trans (b := Wg.ord (↑u0'⁻¹) w + 0) ?_ (congrArg (Wg.ord (↑u0'⁻¹) w + ·) ?_).symm
    · rw [add_zero]
      have hRel : (↑(u0⁻¹) : Wg.functionField) =
          Wg.germToFunctionField UlastG (chartUnitG (Fin.last (m + 1)) : Γ(Wg, UlastG)) *
            (↑(u0'⁻¹) : Wg.functionField) := by
        change (↑(u0⁻¹) : Wg.functionField) =
          (u0_last : Wg.functionField) * (↑((u0_last * u0)⁻¹) : Wg.functionField)
        rw [← Units.val_mul]
        congr 1
        rw [mul_inv_rev, mul_comm u0⁻¹ u0_last⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hRel, Scheme.ord_mul (show Wg.germToFunctionField UlastG _ ≠ 0 from Units.ne_zero u0_last)
        (Units.ne_zero (u0'⁻¹)),
        hOrdUnit UlastG (chartUnitG (Fin.last (m + 1))) w hi, zero_add]
    · apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
      rintro ⟨z, hz⟩
      have hIn : pr1 (ιL m n z) ∈ UlastP := hz.symm ▸ hi
      have hEmpty : z ∈ (ιL m n ≫ pr1) ⁻¹ᵁ UlastP := hIn
      have hEqP : (ιL m n ≫ pr1) ⁻¹ᵁ UlastP = ⊥ := by
        have hLift : ιL m n ≫ pr1 = pullback.fst (P m).hom (P n).hom ≫ hyp m := by
          dsimp only [ιL, pr1]; exact pullback.lift_fst _ _ _
        rw [hLift]
        change pullback.fst (P m).hom (P n).hom ⁻¹ᵁ
          (hyp m ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ (Fin.last (m + 1))) = ⊥
        dsimp only [hyp]
        erw [ProjectiveSpace.hyperplane_preimage_U_last]
        rfl
      rw [hEqP] at hEmpty
      exact hEmpty
  | cast j =>
    let Uj := ProjectiveSpace.U (m + 1) ℂ j.castSucc
    let Wj := q ⁻¹ᵁ Uj
    have : Nonempty Wj := ⟨⟨w, hi⟩⟩
    have : Nonempty (pr1 ⁻¹ᵁ Uj : X.Opens) := ⟨⟨ιG w, hi⟩⟩
    rw [HodgeAtoms.Chow.rationalSectionDivisor_apply MG eG hUlastG_dense (chartTrivG j.castSucc) hi]
    have hInvEq :
        (↑(Scheme.Modules.trivializationGeneratorRationalUnit MG eG hUlastG_dense
            (chartTrivG j.castSucc))⁻¹ : Wg.functionField) =
          Wg.germToFunctionField Wj (q.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1)))) *
            Wg.germToFunctionField Wj (chartUnitG j.castSucc : Γ(Wg, Wj)) *
            (↑(u0'⁻¹) : Wg.functionField) := by
      have h1 := hRat_sG Wj
      rw [hsG_chart j.castSucc, Scheme.Modules.rationalFunction_smul, map_mul,
        ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h1
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      have hu0_ne : (u0' : Wg.functionField) ≠ 0 := Units.ne_zero u0'
      have huj_ne : (Scheme.Modules.trivializationGeneratorRationalUnit MG eG hUlastG_dense
          (chartTrivG j.castSucc) : Wg.functionField) ≠ 0 := Units.ne_zero _
      field_simp [hu0_ne, huj_ne]
      rw [← h1]; ring
    have hq_ne : Wg.germToFunctionField Wj
        (q.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1)))) ≠ 0 := by
      intro h0
      have h1 := hRat_sG Wj
      rw [hsG_chart j.castSucc, Scheme.Modules.rationalFunction_smul, map_mul, h0, zero_mul, zero_mul] at h1
      exact Units.ne_zero u0' h1.symm
    have hu_ne : Wg.germToFunctionField Wj (chartUnitG j.castSucc : Γ(Wg, Wj)) ≠ 0 :=
      (Units.map (Wg.germToFunctionField Wj).hom.toMonoidHom (chartUnitG j.castSucc)).ne_zero
    rw [hInvEq, Scheme.ord_mul (mul_ne_zero hq_ne hu_ne) (Units.ne_zero (u0'⁻¹)),
      Scheme.ord_mul hq_ne hu_ne, hOrdUnit Wj (chartUnitG j.castSucc) w hi, add_zero, add_comm]
    congr 1
    have : IsIso ιG := hGenIso
    have hGerm : Wg.germToFunctionField Wj (q.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1)))) =
        (Scheme.Hom.functionFieldMap ιG) (X.germToFunctionField (pr1 ⁻¹ᵁ Uj)
          (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) := by
      exact (congr($(ιG.germToFunctionField_functionFieldMap (pr1 ⁻¹ᵁ Uj))
        (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1)))))).symm
    rw [hGerm, TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ιG]
    convert hOrdXDiv m n j (ιG w) hi

end BidegProj
end
end HodgeAtoms
end
