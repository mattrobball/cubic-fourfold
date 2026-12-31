module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact

public noncomputable section

open CategoryTheory Limits

namespace HodgeAtoms

universe v u

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- Exact-sequence construction of the degree-`0` subcomplex `V` and degree-`-1` quotient `C`
removing the complementary summands of a two-term complex `J` supported in degrees `[-1, 0]`. -/
theorem twoTermCorrection_exists
    (J : CochainComplex 𝒜 ℤ) [J.IsStrictlyGE (-1)] [J.IsStrictlyLE 0]
    {K0 Km1 : 𝒜}
    (r0 : J.homology 0 ⟶ K0) (h0 : K0 ⟶ J.homology 0) (hr0 : h0 ≫ r0 = 𝟙 K0)
    (rm1 : J.homology (-1) ⟶ Km1) (hm1 : Km1 ⟶ J.homology (-1)) (hrm1 : hm1 ≫ rm1 = 𝟙 Km1) :
    haveI : IsZero (J.X 1) := CochainComplex.isZero_of_isStrictlyLE J 0 1 (by omega)
    haveI : IsZero (J.X (-2)) := CochainComplex.isZero_of_isStrictlyGE J (-1) (-2) (by omega)
    haveI : IsIso (J.iCycles 0) :=
      ShortComplex.isIso_iCycles (J.sc 0) (by
        have hZ : IsZero ((J.sc 0).X₃) := by
          change IsZero (J.X ((ComplexShape.up ℤ).next 0))
          rw [show (ComplexShape.up ℤ).next 0 = 1 from
            ComplexShape.next_eq' _ (by norm_num : (ComplexShape.up ℤ).Rel 0 1)]
          exact CochainComplex.isZero_of_isStrictlyLE J 0 1 (by omega)
        exact hZ.eq_of_tgt _ _)
    haveI : IsIso (J.pOpcycles (-1)) :=
      ShortComplex.isIso_pOpcycles (J.sc (-1)) (by
        have hZ : IsZero ((J.sc (-1)).X₁) := by
          change IsZero (J.X ((ComplexShape.up ℤ).prev (-1)))
          rw [show (ComplexShape.up ℤ).prev (-1) = -2 from
            ComplexShape.prev_eq' _ (by norm_num : (ComplexShape.up ℤ).Rel (-2) (-1))]
          exact CochainComplex.isZero_of_isStrictlyGE J (-1) (-2) (by omega)
        exact hZ.eq_of_src _ _)
    let e0 : J.homology 0 ⟶ J.homology 0 := r0 ≫ h0
    let em1 : J.homology (-1) ⟶ J.homology (-1) := rm1 ≫ hm1
    let W0 : 𝒜 := kernel e0
    let Sm1 : 𝒜 := kernel em1
    let W_coch : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj W0
    let S_coch : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) (-1)).obj Sm1
    ∃ (πW0 : J.homology 0 ⟶ W0)
      (V_coch C_coch : CochainComplex 𝒜 ℤ)
      (l_coch : V_coch ⟶ J) (p_coch : J ⟶ W_coch)
      (s_coch : S_coch ⟶ V_coch) (q_coch : V_coch ⟶ C_coch)
      (wlp : l_coch ≫ p_coch = 0) (wsq : s_coch ≫ q_coch = 0),
      πW0 ≫ kernel.ι e0 = 𝟙 (J.homology 0) - e0 ∧
      p_coch.f 0 = inv (J.iCycles 0) ≫ J.homologyπ 0 ≫ πW0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0).inv ∧
      s_coch.f (-1) ≫ l_coch.f (-1) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) Sm1).hom ≫
          kernel.ι em1 ≫ J.homologyι (-1) ≫ inv (J.pOpcycles (-1)) ∧
      (ShortComplex.mk l_coch p_coch wlp).ShortExact ∧
      (ShortComplex.mk s_coch q_coch wsq).ShortExact ∧
      (∀ n : ℤ, Nonempty (IsLimit (KernelFork.ofι (l_coch.f n)
        (show l_coch.f n ≫ p_coch.f n = 0 from by rw [← HomologicalComplex.comp_f, wlp]; rfl)))) ∧
      (∀ n : ℤ, Nonempty (IsColimit (CokernelCofork.ofπ (q_coch.f n)
        (show s_coch.f n ≫ q_coch.f n = 0 from by rw [← HomologicalComplex.comp_f, wsq]; rfl)))) ∧
      W_coch.IsStrictlyGE 0 ∧
      C_coch.IsStrictlyLE 0 ∧
      h0 ≫ HomologicalComplex.homologyMap p_coch 0 = 0 ∧
      (∀ n : ℤ, Mono (HomologicalComplex.homologyMap l_coch n)) ∧
      (∃ e0_iso : C_coch.homology 0 ≅ K0,
        HomologicalComplex.homologyMap l_coch 0 ≫ r0 =
          HomologicalComplex.homologyMap q_coch 0 ≫ e0_iso.hom) ∧
      (∃ em1_iso : C_coch.homology (-1) ≅ Km1,
        HomologicalComplex.homologyMap l_coch (-1) ≫ rm1 =
          HomologicalComplex.homologyMap q_coch (-1) ≫ em1_iso.hom) ∧
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (J.homology n) ∧ IsZero (C_coch.homology n)) := by
  have hX1 : IsZero (J.X 1) := CochainComplex.isZero_of_isStrictlyLE J 0 1 (by omega)
  have hXm2 : IsZero (J.X (-2)) := CochainComplex.isZero_of_isStrictlyGE J (-1) (-2) (by omega)
  haveI : IsIso (J.iCycles 0) :=
    ShortComplex.isIso_iCycles (J.sc 0) (by
      have hZ : IsZero ((J.sc 0).X₃) := by
        change IsZero (J.X ((ComplexShape.up ℤ).next 0))
        rw [show (ComplexShape.up ℤ).next 0 = 1 from
          ComplexShape.next_eq' _ (by norm_num : (ComplexShape.up ℤ).Rel 0 1)]
        exact hX1
      exact hZ.eq_of_tgt _ _)
  haveI : IsIso (J.pOpcycles (-1)) :=
    ShortComplex.isIso_pOpcycles (J.sc (-1)) (by
      have hZ : IsZero ((J.sc (-1)).X₁) := by
        change IsZero (J.X ((ComplexShape.up ℤ).prev (-1)))
        rw [show (ComplexShape.up ℤ).prev (-1) = -2 from
          ComplexShape.prev_eq' _ (by norm_num : (ComplexShape.up ℤ).Rel (-2) (-1))]
        exact hXm2
      exact hZ.eq_of_src _ _)
  haveI : Mono hm1 := by
    haveI : IsSplitMono hm1 := IsSplitMono.mk' { retraction := rm1, id := hrm1 }
    infer_instance
  let e0 : J.homology 0 ⟶ J.homology 0 := r0 ≫ h0
  let em1 : J.homology (-1) ⟶ J.homology (-1) := rm1 ≫ hm1
  let W0 : 𝒜 := kernel e0
  let Sm1 : 𝒜 := kernel em1
  let W_coch : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj W0
  let S_coch : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) (-1)).obj Sm1
  have he0_idem : e0 ≫ e0 = e0 := by
    dsimp only [e0]
    rw [Category.assoc, reassoc_of% hr0]
  have hem1_idem : em1 ≫ em1 = em1 := by
    dsimp only [em1]
    rw [Category.assoc, reassoc_of% hrm1]
  let πW0 : J.homology 0 ⟶ W0 := kernel.lift e0 (𝟙 _ - e0) (by
    rw [Preadditive.sub_comp, Category.id_comp, he0_idem, sub_self])
  have hπW0_ι : πW0 ≫ kernel.ι e0 = 𝟙 (J.homology 0) - e0 := kernel.lift_ι _ _ _
  have hι_πW0 : kernel.ι e0 ≫ πW0 = 𝟙 W0 := by
    rw [← cancel_mono (kernel.ι e0), Category.assoc, hπW0_ι, Category.id_comp,
      Preadditive.comp_sub, Category.comp_id, kernel.condition, sub_zero]
  haveI : IsSplitEpi πW0 := IsSplitEpi.mk' { section_ := kernel.ι e0, id := hι_πW0 }
  haveI : Epi πW0 := inferInstance
  have hh0_πW0 : h0 ≫ πW0 = 0 := by
    rw [← cancel_mono (kernel.ι e0), Category.assoc, hπW0_ι, zero_comp,
      Preadditive.comp_sub, Category.comp_id]
    dsimp only [e0]
    rw [← Category.assoc, hr0, Category.id_comp, sub_self]
  let πJ0 : J.X 0 ⟶ J.homology 0 := inv (J.iCycles 0) ≫ J.homologyπ 0
  haveI : Epi πJ0 := epi_comp _ _
  have hd_πJ0 : J.d (-1) 0 ≫ πJ0 = 0 := by
    dsimp only [πJ0]
    have hfac : J.toCycles (-1) 0 ≫ J.iCycles 0 = J.d (-1) 0 := J.toCycles_i (-1) 0
    rw [← hfac, Category.assoc, IsIso.hom_inv_id_assoc]
    exact J.toCycles_comp_homologyπ (-1) 0
  let ιJm1 : J.homology (-1) ⟶ J.X (-1) := J.homologyι (-1) ≫ inv (J.pOpcycles (-1))
  haveI : Mono ιJm1 := mono_comp _ _
  have hιJm1_d : ιJm1 ≫ J.d (-1) 0 = 0 := by
    dsimp only [ιJm1]
    have hfac : J.pOpcycles (-1) ≫ J.fromOpcycles (-1) 0 = J.d (-1) 0 := J.p_fromOpcycles (-1) 0
    rw [← hfac, Category.assoc, IsIso.inv_hom_id_assoc]
    exact J.homologyι_comp_fromOpcycles (-1) 0
  let p_coch : J ⟶ W_coch := HomologicalComplex.mkHomToSingle (πJ0 ≫ πW0) (fun i hi => by
    change i + 1 = 0 at hi
    have hi' : i = -1 := by omega
    subst hi'
    rw [reassoc_of% hd_πJ0, zero_comp])
  have hp0 : p_coch.f 0 = inv (J.iCycles 0) ≫ J.homologyπ 0 ≫ πW0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0).inv := by
    simp [p_coch, πJ0, Category.assoc]
  have hp_epi_f : ∀ n : ℤ, Epi (p_coch.f n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hp0]
      exact epi_comp _ _
    · have hz : IsZero (W_coch.X n) := HomologicalComplex.isZero_single_obj_X _ 0 W0 n hn
      exact ⟨fun {Z} g₁ g₂ _ => hz.eq_of_src g₁ g₂⟩
  haveI : Epi p_coch := HomologicalComplex.epi_of_epi_f p_coch hp_epi_f
  let V_coch : CochainComplex 𝒜 ℤ := kernel p_coch
  let l_coch : V_coch ⟶ J := kernel.ι p_coch
  have wlp : l_coch ≫ p_coch = 0 := kernel.condition p_coch
  have hSES1 : (ShortComplex.mk l_coch p_coch wlp).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p_coch)
      inferInstance inferInstance
  have hlimV : ∀ n : ℤ, Nonempty (IsLimit (KernelFork.ofι (l_coch.f n)
      (show l_coch.f n ≫ p_coch.f n = 0 from by rw [← HomologicalComplex.comp_f, wlp]; rfl))) := by
    intro n
    haveI : PreservesLimit (parallelPair p_coch 0) (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) n) :=
      HomologicalComplex.eval_preservesLimit_of_hasKernel_f p_coch n
    refine ⟨?_⟩
    exact isLimitOfHasKernelOfPreservesLimit
      (G := HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) n) (f := p_coch)
  let s_to_J : S_coch ⟶ J := HomologicalComplex.mkHomFromSingle (kernel.ι em1 ≫ ιJm1) (fun k hk => by
    change (-1 : ℤ) + 1 = k at hk
    have hk' : k = 0 := by omega
    subst hk'
    rw [Category.assoc, hιJm1_d, comp_zero])
  have hs_p : s_to_J ≫ p_coch = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    have hz : IsZero (W_coch.X (-1)) :=
      HomologicalComplex.isZero_single_obj_X _ 0 W0 (-1) (by omega)
    exact hz.eq_of_tgt _ _
  let s_coch : S_coch ⟶ V_coch := kernel.lift p_coch s_to_J hs_p
  have hsl : s_coch ≫ l_coch = s_to_J := kernel.lift_ι p_coch s_to_J hs_p
  have hsm1 : s_coch.f (-1) ≫ l_coch.f (-1) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) Sm1).hom ≫
        kernel.ι em1 ≫ J.homologyι (-1) ≫ inv (J.pOpcycles (-1)) := by
    have h1 := congrArg (fun φ => φ.f (-1)) hsl
    simpa [s_to_J, ιJm1, Category.assoc] using h1
  have hs_mono_f : ∀ n : ℤ, Mono (s_coch.f n) := by
    intro n
    by_cases hn : n = -1
    · subst hn
      haveI : Mono (s_coch.f (-1) ≫ l_coch.f (-1)) := by
        rw [hsm1]
        refine mono_comp' (by infer_instance : Mono _) ?_
        refine mono_comp' (by infer_instance : Mono _) ?_
        exact mono_comp' (by infer_instance : Mono _) (by infer_instance : Mono _)
      exact mono_of_mono (s_coch.f (-1)) (l_coch.f (-1))
    · have hz : IsZero (S_coch.X n) := HomologicalComplex.isZero_single_obj_X _ (-1) Sm1 n hn
      exact ⟨fun {Z} g₁ g₂ _ => hz.eq_of_tgt g₁ g₂⟩
  haveI : Mono s_coch := HomologicalComplex.mono_of_mono_f s_coch hs_mono_f
  let C_coch : CochainComplex 𝒜 ℤ := cokernel s_coch
  let q_coch : V_coch ⟶ C_coch := cokernel.π s_coch
  have wsq : s_coch ≫ q_coch = 0 := cokernel.condition s_coch
  have hSES2 : (ShortComplex.mk s_coch q_coch wsq).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel s_coch)
      inferInstance inferInstance
  have hcolimC : ∀ n : ℤ, Nonempty (IsColimit (CokernelCofork.ofπ (q_coch.f n)
      (show s_coch.f n ≫ q_coch.f n = 0 from by rw [← HomologicalComplex.comp_f, wsq]; rfl))) := by
    intro n
    haveI : PreservesColimit (parallelPair s_coch 0) (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) n) :=
      HomologicalComplex.eval_preservesColimit_of_hasCokernel_f s_coch n
    refine ⟨?_⟩
    exact isColimitOfHasCokernelOfPreservesColimit
      (G := HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) n) (f := s_coch)
  -- Degreewise vanishing of V_coch and C_coch outside [-1, 0]
  have hV_zero : ∀ n : ℤ, (n < -1 ∨ 0 < n) → IsZero (V_coch.X n) := by
    intro n hn
    have hJn : IsZero (J.X n) := by
      rcases hn with hlt | hgt
      · exact CochainComplex.isZero_of_isStrictlyGE J (-1) n hlt
      · exact CochainComplex.isZero_of_isStrictlyLE J 0 n hgt
    haveI : Mono (l_coch.f n) := mono_of_isLimit_fork (hlimV n).some
    exact IsZero.of_mono (l_coch.f n) hJn
  have hC_zero : ∀ n : ℤ, (n < -1 ∨ 0 < n) → IsZero (C_coch.X n) := by
    intro n hn
    haveI : Epi (q_coch.f n) := epi_of_isColimit_cofork (hcolimC n).some
    exact IsZero.of_epi (q_coch.f n) (hV_zero n hn)
  have hW_ge : W_coch.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ 0 W0 i (by omega)
  have hC_le : C_coch.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hC_zero i (Or.inr hi)
  -- Identify homologyMap p_coch 0 with πW0
  have hHp0 : HomologicalComplex.homologyMap p_coch 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0).hom = πW0 := by
    rw [← cancel_epi (J.homologyπ 0)]
    rw [HomologicalComplex.homologyπ_naturality_assoc]
    rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    rw [HomologicalComplex.singleObjCyclesSelfIso_hom]
    rw [HomologicalComplex.cyclesMap_i_assoc]
    rw [hp0]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc]
  have hh0_Hp : h0 ≫ HomologicalComplex.homologyMap p_coch 0 = 0 := by
    rw [← cancel_mono (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0).hom,
      Category.assoc, hHp0, zero_comp]
    exact hh0_πW0
  -- Identify homologyMap s_to_J (-1) with kernel.ι em1
  have hHsm1 : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) Sm1).inv ≫
      HomologicalComplex.homologyMap s_to_J (-1) = kernel.ι em1 := by
    rw [← cancel_mono (J.homologyι (-1)), Category.assoc]
    rw [HomologicalComplex.homologyι_naturality]
    rw [HomologicalComplex.singleObjHomologySelfIso_inv_homologyι_assoc]
    rw [HomologicalComplex.singleObjOpcyclesSelfIso_hom]
    rw [Category.assoc, HomologicalComplex.p_opcyclesMap]
    have hst : s_to_J.f (-1) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) Sm1).hom ≫
          kernel.ι em1 ≫ J.homologyι (-1) ≫ inv (J.pOpcycles (-1)) := by
      simp [s_to_J, ιJm1, Category.assoc]
    rw [hst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  -- Mono (homologyMap l_coch n) for all n
  have hHl_mono : ∀ n : ℤ, Mono (HomologicalComplex.homologyMap l_coch n) := by
    intro n
    by_cases hn : n = 1
    · subst hn
      have hz : IsZero (V_coch.homology 1) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ (hV_zero 1 (Or.inr (by omega)))
      exact ⟨fun {Z} g₁ g₂ _ => hz.eq_of_tgt g₁ g₂⟩
    · have hEx := hSES1.homology_exact₁ (n - 1) n (by change (n - 1) + 1 = n; omega)
      have hz : IsZero (W_coch.homology (n - 1)) :=
        HomologicalComplex.isZero_single_obj_homology _ 0 W0 (n - 1) (by omega)
      exact hEx.mono_g (hz.eq_of_src _ _)
  -- Degree 0 isomorphism C_coch.homology 0 ≅ K0
  have hdeg0 : ∃ e0_iso : C_coch.homology 0 ≅ K0,
      HomologicalComplex.homologyMap l_coch 0 ≫ r0 =
        HomologicalComplex.homologyMap q_coch 0 ≫ e0_iso.hom := by
    -- H^0(q) is iso since H^0(S_coch) = 0 and H^1(S_coch) = 0
    have hS0 : IsZero (S_coch.homology 0) :=
      HomologicalComplex.isZero_single_obj_homology _ (-1) Sm1 0 (by omega)
    have hS1 : IsZero (S_coch.homology 1) :=
      HomologicalComplex.isZero_single_obj_homology _ (-1) Sm1 1 (by omega)
    haveI hq0_mono : Mono (HomologicalComplex.homologyMap q_coch 0) :=
      (hSES2.homology_exact₂ 0).mono_g (hS0.eq_of_src _ _)
    haveI hq0_epi : Epi (HomologicalComplex.homologyMap q_coch 0) :=
      (hSES2.homology_exact₃ 0 1 (by change (0 : ℤ) + 1 = 1; omega)).epi_f (hS1.eq_of_tgt _ _)
    haveI : IsIso (HomologicalComplex.homologyMap q_coch 0) :=
      isIso_of_mono_of_epi _
    -- H^0(l) ≫ r0 is an iso V.homology 0 ≅ K0
    haveI : Mono (HomologicalComplex.homologyMap l_coch 0) := hHl_mono 0
    have hEx0 := hSES1.homology_exact₂ 0
    obtain ⟨s0, hs0⟩ := hEx0.lift' h0 hh0_Hp
    have hsr : s0 ≫ HomologicalComplex.homologyMap l_coch 0 ≫ r0 = 𝟙 K0 := by
      rw [← Category.assoc, hs0, hr0]
    have hrs : (HomologicalComplex.homologyMap l_coch 0 ≫ r0) ≫ s0 = 𝟙 (V_coch.homology 0) := by
      rw [← cancel_mono (HomologicalComplex.homologyMap l_coch 0), Category.id_comp,
        Category.assoc, Category.assoc, hs0]
      have hsub : HomologicalComplex.homologyMap l_coch 0 ≫ (𝟙 (J.homology 0) - e0) = 0 := by
        rw [← hπW0_ι, ← hHp0, ← Category.assoc, ← Category.assoc,
          ← HomologicalComplex.homologyMap_comp, wlp, HomologicalComplex.homologyMap_zero,
          zero_comp, zero_comp]
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hsub
      exact hsub.symm
    let eVK : V_coch.homology 0 ≅ K0 :=
      { hom := HomologicalComplex.homologyMap l_coch 0 ≫ r0
        inv := s0
        hom_inv_id := hrs
        inv_hom_id := hsr }
    refine ⟨(asIso (HomologicalComplex.homologyMap q_coch 0)).symm ≪≫ eVK, ?_⟩
    simp [eVK]
  -- Degree -1 isomorphism C_coch.homology (-1) ≅ Km1
  have hdegm1 : ∃ em1_iso : C_coch.homology (-1) ≅ Km1,
      HomologicalComplex.homologyMap l_coch (-1) ≫ rm1 =
        HomologicalComplex.homologyMap q_coch (-1) ≫ em1_iso.hom := by
    -- H^{-1}(l) is iso since H^{-1}(W_coch) = 0
    have hWm1 : IsZero (W_coch.homology (-1)) :=
      HomologicalComplex.isZero_single_obj_homology _ 0 W0 (-1) (by omega)
    haveI hl_mono : Mono (HomologicalComplex.homologyMap l_coch (-1)) := hHl_mono (-1)
    haveI hl_epi : Epi (HomologicalComplex.homologyMap l_coch (-1)) :=
      (hSES1.homology_exact₂ (-1)).epi_f (hWm1.eq_of_tgt _ _)
    haveI : IsIso (HomologicalComplex.homologyMap l_coch (-1)) :=
      isIso_of_mono_of_epi _
    -- H^{-1}(q) is cokernel of H^{-1}(s) since H^0(S_coch) = 0
    have hS0 : IsZero (S_coch.homology 0) :=
      HomologicalComplex.isZero_single_obj_homology _ (-1) Sm1 0 (by omega)
    haveI hqm1_epi : Epi (HomologicalComplex.homologyMap q_coch (-1)) :=
      (hSES2.homology_exact₃ (-1) 0 (by change (-1 : ℤ) + 1 = 0; omega)).epi_f (hS0.eq_of_tgt _ _)
    have hExm1 := hSES2.homology_exact₂ (-1)
    have hs_zero : HomologicalComplex.homologyMap s_coch (-1) ≫
        HomologicalComplex.homologyMap l_coch (-1) ≫ rm1 = 0 := by
      rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hsl]
      rw [← cancel_epi (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) Sm1).inv,
        comp_zero, reassoc_of% hHsm1]
      rw [← cancel_mono hm1, Category.assoc, zero_comp]
      exact kernel.condition em1
    obtain ⟨f, hf⟩ := hExm1.desc' (HomologicalComplex.homologyMap l_coch (-1) ≫ rm1) hs_zero
    let g : Km1 ⟶ C_coch.homology (-1) :=
      hm1 ≫ inv (HomologicalComplex.homologyMap l_coch (-1)) ≫
        HomologicalComplex.homologyMap q_coch (-1)
    have hgf : g ≫ f = 𝟙 Km1 := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc, hf, IsIso.inv_hom_id_assoc, hrm1]
    have hfg : f ≫ g = 𝟙 (C_coch.homology (-1)) := by
      rw [← cancel_epi (HomologicalComplex.homologyMap q_coch (-1)), Category.comp_id,
        ← Category.assoc, hf]
      dsimp only [g]
      have hfac : (𝟙 (J.homology (-1)) - em1) ≫ inv (HomologicalComplex.homologyMap l_coch (-1)) ≫
          HomologicalComplex.homologyMap q_coch (-1) = 0 := by
        let πSm1 : J.homology (-1) ⟶ Sm1 := kernel.lift em1 (𝟙 _ - em1) (by
          rw [Preadditive.sub_comp, Category.id_comp, hem1_idem, sub_self])
        have hπSm1 : πSm1 ≫ kernel.ι em1 = 𝟙 _ - em1 := kernel.lift_ι _ _ _
        rw [← hπSm1, Category.assoc, ← hHsm1, ← hsl, HomologicalComplex.homologyMap_comp,
          Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
          ← HomologicalComplex.homologyMap_comp, wsq, HomologicalComplex.homologyMap_zero,
          comp_zero, comp_zero]
      have hsub := congrArg (HomologicalComplex.homologyMap l_coch (-1) ≫ ·) hfac
      rw [comp_zero, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
        sub_eq_zero] at hsub
      calc (HomologicalComplex.homologyMap l_coch (-1) ≫ rm1) ≫ hm1 ≫
            inv (HomologicalComplex.homologyMap l_coch (-1)) ≫
            HomologicalComplex.homologyMap q_coch (-1)
          = HomologicalComplex.homologyMap l_coch (-1) ≫
              inv (HomologicalComplex.homologyMap l_coch (-1)) ≫
              HomologicalComplex.homologyMap q_coch (-1) := by
            simpa only [em1, Category.assoc] using hsub.symm
        _ = HomologicalComplex.homologyMap q_coch (-1) := by
            rw [IsIso.hom_inv_id_assoc]
    let eCK : C_coch.homology (-1) ≅ Km1 :=
      { hom := f
        inv := g
        hom_inv_id := hfg
        inv_hom_id := hgf }
    exact ⟨eCK, hf.symm⟩
  -- Other degrees zero
  have hother : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (J.homology n) ∧ IsZero (C_coch.homology n) := by
    intro n hnm1 hn0
    have hlt_or_gt : n < -1 ∨ 0 < n := by omega
    have hJn : IsZero (J.X n) := by
      rcases hlt_or_gt with hlt | hgt
      · exact CochainComplex.isZero_of_isStrictlyGE J (-1) n hlt
      · exact CochainComplex.isZero_of_isStrictlyLE J 0 n hgt
    exact ⟨ShortComplex.isZero_homology_of_isZero_X₂ _ hJn,
      ShortComplex.isZero_homology_of_isZero_X₂ _ (hC_zero n hlt_or_gt)⟩
  exact ⟨πW0, V_coch, C_coch, l_coch, p_coch, s_coch, q_coch, wlp, wsq,
    hπW0_ι, hp0, hsm1, hSES1, hSES2, hlimV, hcolimC, hW_ge, hC_le,
    hh0_Hp, hHl_mono, hdeg0, hdegm1, hother⟩

end HodgeAtoms
