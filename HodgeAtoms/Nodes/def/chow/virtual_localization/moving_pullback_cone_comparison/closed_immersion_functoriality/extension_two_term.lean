module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.MappingConeComplex
import StacksFrontier.Algebra.Homology.ShortComplex.ShortExactTransport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_two_term.quasi_iso

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

set_option autoImplicit false

/-- **Dividing a cone by its lower terms.** Let `B` be a complex in degrees `-1` and `0`, `F` a
complex vanishing in positive degrees with a quasi-isomorphism to `P` in degree `0`, and
`φ : F ⟶ B`. The cone of `φ`, divided by the image of its differential in degree `-2`, is a
two-term complex whose degree `-1` term is an extension of `P` by the degree `-1` term of `B`,
and the inclusion of `B` into the cone induces that extension. -/
theorem exists_twoTerm_of_cone {C : Type*} [Category C] [Abelian C]
    {B F : CochainComplex C ℤ} {P : C}
    (hBge : B.IsStrictlyGE (-1)) (hBle : B.IsStrictlyLE 0) (hFge : F.IsStrictlyGE (-1))
    (hFle : F.IsStrictlyLE 0)
    (q : F ⟶ (CochainComplex.singleFunctor C 0).obj P) [QuasiIso q]
    (φ : F ⟶ B) :
    ∃ (T : CochainComplex C ℤ) (ψ : CochainComplex.mappingCone φ ⟶ T) (_ : QuasiIso ψ)
      (f : B ⟶ T) (g : T.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0),
      (ShortComplex.mk (f.f (-1)) g zero).ShortExact ∧ IsIso (f.f 0) ∧
        T.IsStrictlyGE (-1) ∧ T.IsStrictlyLE 0 ∧
        (∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (T.X i)) ∧
        f = HomologicalComplex.homotopyCofiber.inr φ ≫ ψ := by
  classical
  have hB2 : IsZero (B.X (-2)) :=
    (CochainComplex.isStrictlyGE_iff B (-1)).mp hBge (-2) (by norm_num)
  have hB1 : IsZero (B.X 1) :=
    (CochainComplex.isStrictlyLE_iff B 0).mp hBle 1 (by norm_num)
  have hF1 : IsZero (F.X 1) :=
    (CochainComplex.isStrictlyLE_iff F 0).mp hFle 1 (by norm_num)
  have hsz : IsZero (((CochainComplex.singleFunctor C 0).obj P).X (-1)) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)
  have hsd1 : ((CochainComplex.singleFunctor C 0).obj P).d (-1) 0 = 0 := hsz.eq_of_src _ _
  have hFXm2 : IsZero (F.X (-2)) :=
    (CochainComplex.isStrictlyGE_iff F (-1)).mp hFge (-2) (by norm_num)
  have hFexactm1 : F.ExactAt (-1) := by
    have hrem : IsZero (F.homology (-1)) := by
      haveI : QuasiIsoAt q (-1) := inferInstance
      have hszh : IsZero (((CochainComplex.singleFunctor C 0).obj P).homology (-1)) :=
        (HomologicalComplex.ExactAt.of_isZero hsz).isZero_homology
      exact hszh.of_iso (asIso (HomologicalComplex.homologyMap q (-1)))
    exact (HomologicalComplex.exactAt_iff_isZero_homology F (-1)).mpr hrem
  have hdFmono : Mono (F.d (-1) 0) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z u hu
    obtain ⟨A', π, hπ, w, hw⟩ :=
      (HomologicalComplex.exactAt_iff_exact_up_to_refinements F (-2) (-1) 0
        (by simp) (by simp)).mp hFexactm1 u hu
    haveI := hπ
    have hπu : π ≫ u = 0 := by
      rw [hw, hFXm2.eq_of_tgt w 0, zero_comp]
    exact (cancel_epi π).mp (by rw [hπu, comp_zero])
  have hdconemono : Mono ((HomologicalComplex.homotopyCofiber φ).d (-2) (-1)) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z u hu
    have hfst : u ≫ HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl) = 0 := by
      have h1 : (u ≫ HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl)) ≫
          F.d (-1) 0 = 0 := by
        have hdf := HomologicalComplex.homotopyCofiber.d_fstX φ (-2) (-1) 0 (by rfl) (by rfl)
        rw [← HomologicalComplex.homotopyCofiber_d] at hdf
        have h2 := congrArg (fun t => u ≫ t) hdf
        simp only [← Category.assoc, hu, zero_comp, CategoryTheory.Preadditive.comp_neg,
          Preadditive.neg_comp] at h2
        exact neg_eq_zero.mp h2.symm
      exact (Preadditive.mono_iff_cancel_zero _).mp hdFmono _ _ h1
    have hsnd : u ≫ HomologicalComplex.homotopyCofiber.sndX φ (-2) = 0 :=
      hB2.eq_of_tgt _ _
    exact HomologicalComplex.homotopyCofiber.ext_to_X φ (-2) (-1) (by rfl)
      (by rw [hfst, zero_comp]) (by rw [hsnd, zero_comp])
  have hconeLe : CochainComplex.IsStrictlyLE (K := HomologicalComplex.homotopyCofiber φ) 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    apply HomologicalComplex.homotopyCofiber.isZero_X φ i
    · exact (CochainComplex.isStrictlyLE_iff B 0).mp hBle i hi
    · intro j hj
      rw [ComplexShape.up_Rel] at hj
      exact (CochainComplex.isStrictlyLE_iff F 0).mp hFle j (by omega)
  have hconeGe : CochainComplex.IsGE (K := HomologicalComplex.homotopyCofiber φ) (-1) := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    by_cases hi2 : i = -2
    · subst hi2
      rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements
        (HomologicalComplex.homotopyCofiber φ) (-3) (-2) (-1) (by simp) (by simp)]
      intro A u hu
      have hu0 : u = 0 := (Preadditive.mono_iff_cancel_zero _).mp hdconemono A u hu
      exact ⟨A, 𝟙 A, inferInstance, 0, by simp [hu0]⟩
    · have hXi : IsZero ((HomologicalComplex.homotopyCofiber φ).X i) := by
        apply HomologicalComplex.homotopyCofiber.isZero_X φ i
        · exact (CochainComplex.isStrictlyGE_iff B (-1)).mp hBge i hi
        · intro j hj
          rw [ComplexShape.up_Rel] at hj
          have hj1 : j < -1 := by omega
          exact (CochainComplex.isStrictlyGE_iff F (-1)).mp hFge j hj1
      exact HomologicalComplex.ExactAt.of_isZero hXi
  -- `X1`, the cokernel of the cone differential in degree `-2`.
  set X1 := cokernel ((HomologicalComplex.homotopyCofiber φ).d (-2) (-1)) with hX1def
  set π1 : (HomologicalComplex.homotopyCofiber φ).X (-1) ⟶ X1 := cokernel.π _ with hπ1def
  have hdesc : (HomologicalComplex.homotopyCofiber φ).d (-2) (-1) ≫
      ((HomologicalComplex.homotopyCofiber φ).d (-1) 0 ≫
        HomologicalComplex.homotopyCofiber.sndX φ 0) = 0 := by
    rw [← Category.assoc, HomologicalComplex.d_comp_d]
    simp
  set dT : X1 ⟶ B.X 0 := cokernel.desc _
    ((HomologicalComplex.homotopyCofiber φ).d (-1) 0 ≫
      HomologicalComplex.homotopyCofiber.sndX φ 0) hdesc with hdTdef
  have hdT : π1 ≫ dT = (HomologicalComplex.homotopyCofiber φ).d (-1) 0 ≫
      HomologicalComplex.homotopyCofiber.sndX φ 0 := cokernel.π_desc _ _ _
  have hgdesc : (HomologicalComplex.homotopyCofiber φ).d (-2) (-1) ≫
      (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl) ≫ q.f 0) = 0 := by
    have hz : IsZero (((CochainComplex.singleFunctor C 0).obj P).X (-1)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)
    have hsd : ((CochainComplex.singleFunctor C 0).obj P).d (-1) 0 = 0 := hz.eq_of_src _ _
    rw [← Category.assoc, HomologicalComplex.homotopyCofiber_d,
      HomologicalComplex.homotopyCofiber.d_fstX φ (-2) (-1) 0 (by rfl) (by rfl),
      Preadditive.neg_comp, Category.assoc, ← q.comm (-1) 0, hsd]
    simp
  set g1 : X1 ⟶ P := cokernel.desc _
    (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl) ≫ q.f 0) hgdesc with hg1def
  have hg1 : π1 ≫ g1 =
      HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl) ≫ q.f 0 :=
    cokernel.π_desc _ _ _
  set fminus1 : B.X (-1) ⟶ X1 :=
    HomologicalComplex.homotopyCofiber.inrX φ (-1) ≫ π1 with hfminus1def
  have hzero : fminus1 ≫ g1 = 0 := by
    simp only [hfminus1def, Category.assoc, hg1]
    simp
  have hfd : fminus1 ≫ dT = B.d (-1) 0 := by
    simp only [hfminus1def, Category.assoc, hdT, ← Category.assoc,
      HomologicalComplex.homotopyCofiber.inrX_d, Category.assoc]
    simp
  -- The two-term complex.
  set T : CochainComplex C ℤ := HomologicalComplex.double dT
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) with hTdef
  set e0 : T.X (-1) ≅ X1 := HomologicalComplex.doubleXIso₀ dT
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) with he0def
  set e1 : T.X 0 ≅ B.X 0 := HomologicalComplex.doubleXIso₁ dT
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by norm_num) with he1def
  have hdT' : T.d (-1) 0 = e0.hom ≫ dT ≫ e1.inv :=
    HomologicalComplex.double_d dT _ (by norm_num)
  -- The map from the cone to `T`.
  set ψf : ∀ i : ℤ, (HomologicalComplex.homotopyCofiber φ).X i ⟶ T.X i := fun i =>
    if h : i = -1 then h.symm ▸ (π1 ≫ e0.inv)
    else if h : i = 0 then h.symm ▸ (HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ e1.inv)
    else 0 with hψfdef
  have hψm1 : ψf (-1) = π1 ≫ e0.inv := by simp [hψfdef]
  have hψ0 : ψf 0 = HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ e1.inv := by
    simp [hψfdef]
  have hψother : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → ψf i = 0 := by
    intro i hi1 hi0
    simp [hψfdef, hi1, hi0]
  set ψ : HomologicalComplex.homotopyCofiber φ ⟶ T :=
    { f := ψf
      comm' := by
        intro i j hij
        have hj : j = i + 1 := by
          rw [ComplexShape.up_Rel] at hij
          exact hij.symm
        by_cases hi1 : i = -1
        · subst hi1
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hψm1, hψ0, hdT', Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hdT,
            Category.assoc]
        · by_cases hi0 : i = 0
          · subst hi0
            have hj1 : j = 1 := by omega
            subst hj1
            have hd01T : T.d 0 1 = 0 := by
              rw [hTdef]
              exact HomologicalComplex.double_d_eq_zero₁ dT _ 0 1 (by norm_num)
            rw [hψother 1 (by norm_num) (by norm_num), hd01T]
            simp
          · by_cases him2 : i = -2
            · subst him2
              have hjm1 : j = -1 := by omega
              subst hjm1
              rw [hψother (-2) (by norm_num) (by norm_num), hψm1]
              have hc : (HomologicalComplex.homotopyCofiber φ).d (-2) (-1) ≫ π1 = 0 :=
                cokernel.condition _
              rw [zero_comp, ← Category.assoc, hc, zero_comp]
            · have h2 : j ≠ -1 := by omega
              have h3 : j ≠ 0 := by omega
              rw [hψother i hi1 hi0, hψother j h2 h3]
              simp } with hψdef
  -- The inclusion of `B` in `T`.
  set ff : ∀ i : ℤ, B.X i ⟶ T.X i := fun i =>
    if h : i = -1 then h.symm ▸ (fminus1 ≫ e0.inv)
    else if h : i = 0 then h.symm ▸ e1.inv else 0 with hffdef
  have hfm1 : ff (-1) = fminus1 ≫ e0.inv := by simp [hffdef]
  have hf0 : ff 0 = e1.inv := by simp [hffdef]
  have hfother : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → ff i = 0 := by
    intro i hi1 hi0
    simp [hffdef, hi1, hi0]
  have hBX0 : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (B.X i) := by
    intro i hi1 hi0
    by_cases hi : i < -1
    · exact (CochainComplex.isStrictlyGE_iff B (-1)).mp hBge i hi
    · exact (CochainComplex.isStrictlyLE_iff B 0).mp hBle i (by omega)
  have hBd0 : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → B.d i (i + 1) = 0 := fun i hi1 hi0 =>
    (hBX0 i hi1 hi0).eq_of_src _ _
  set fmap : B ⟶ T :=
    { f := ff
      comm' := by
        intro i j hij
        have hj : j = i + 1 := by
          rw [ComplexShape.up_Rel] at hij
          exact hij.symm
        by_cases hi1 : i = -1
        · subst hi1
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hfm1, hf0, hdT', Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hfd]
        · by_cases hi0 : i = 0
          · subst hi0
            have hj1 : j = 1 := by omega
            subst hj1
            have hd01 : B.d 0 1 = 0 := hB1.eq_of_tgt _ _
            have hd01T : T.d 0 1 = 0 := by
              rw [hTdef]
              exact HomologicalComplex.double_d_eq_zero₁ dT _ 0 1 (by norm_num)
            rw [hfother 1 (by norm_num) (by norm_num), hd01, hd01T]
            simp
          · have hBdij : B.d i j = 0 := hj.symm ▸ hBd0 i hi1 hi0
            rw [hfother i hi1 hi0, hBdij]
            simp } with hfmapdef
  -- The projection to `P` and the bound for `T`.
  set g : T.X (-1) ⟶ P := e0.hom ≫ g1 with hgdef
  have hzero' : fmap.f (-1) ≫ g = 0 := by
    have h1 : fmap.f (-1) = fminus1 ≫ e0.inv := hfm1
    rw [h1, hgdef, Category.assoc, Iso.inv_hom_id_assoc]
    exact hzero
  have hTge : T.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [hTdef]
    exact HomologicalComplex.isZero_double_X dT
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i (by omega) (by omega)
  have hTle : T.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [hTdef]
    exact HomologicalComplex.isZero_double_X dT
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i (by omega) (by omega)
  have hTzero : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (T.X i) := fun i hi1 hi0 => by
    rw [hTdef]
    exact HomologicalComplex.isZero_double_X dT
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i hi1 hi0
  have hf0iso : IsIso (fmap.f 0) := by
    have h1 : fmap.f 0 = e1.inv := hf0
    rw [h1]
    infer_instance
  -- The projection `g1` is epi: `q.f 0` is epi since `q` is a quasi-isomorphism.
  have hsz1 : IsZero (((CochainComplex.singleFunctor C 0).obj P).X 1) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)
  haveI : IsIso (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0) :=
    HomologicalComplex.isIso_homologyπ _ (-1) 0 (by simp) hsd1
  haveI : IsIso (((CochainComplex.singleFunctor C 0).obj P).iCycles 0) :=
    HomologicalComplex.isIso_iCycles _ 0 1 (by simp) (hsz1.eq_of_tgt _ _)
  have hcycleEpi : Epi (HomologicalComplex.cyclesMap q 0) := by
    haveI : Epi (F.homologyπ 0 ≫ HomologicalComplex.homologyMap q 0) := by infer_instance
    rw [HomologicalComplex.homologyπ_naturality] at this
    exact (CategoryTheory.epi_comp_iff_of_isIso _ _).mp this
  have hq0epi : Epi (q.f 0) := by
    haveI := hcycleEpi
    haveI : Epi (F.iCycles 0 ≫ q.f 0) := by
      rw [← HomologicalComplex.cyclesMap_i]
      infer_instance
    constructor
    intro Z g h hh
    apply (cancel_epi (F.iCycles 0 ≫ q.f 0)).mp
    rw [Category.assoc, Category.assoc, hh]
  have hfstXepi : Epi (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) := by
    have hsp : SplitEpi (biprod.fst : F.X 0 ⊞ B.X (-1) ⟶ F.X 0) :=
      ⟨biprod.inl, biprod.inl_fst⟩
    haveI := hsp.epi
    exact inferInstanceAs (Epi
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod φ (-1) 0 (by rfl)).hom ≫ biprod.fst))
  have hg1epi : Epi g1 := by
    haveI := hfstXepi
    haveI := hq0epi
    haveI : Epi (π1 ≫ g1) := by
      rw [hg1]
      infer_instance
    constructor
    intro Z g h hh
    apply (cancel_epi (π1 ≫ g1)).mp
    rw [Category.assoc, Category.assoc, hh]
  have hmono : Mono fminus1 := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z u hu
    have hu0 : (u ≫ HomologicalComplex.homotopyCofiber.inrX φ (-1)) ≫ π1 = 0 := by
      rw [hfminus1def, ← Category.assoc] at hu
      exact hu
    obtain ⟨A', π, hπ, v, hv⟩ := (ShortComplex.exact_cokernel
      ((HomologicalComplex.homotopyCofiber φ).d (-2) (-1))).exact_up_to_refinements _ hu0
    haveI := hπ
    have hfstv : v ≫ HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl) ≫
        F.d (-1) 0 = 0 := by
      have hdf := HomologicalComplex.homotopyCofiber.d_fstX φ (-2) (-1) 0 (by rfl) (by rfl)
      rw [← HomologicalComplex.homotopyCofiber_d] at hdf
      have h2 := congrArg (fun t => v ≫ t) hdf
      rw [← Category.assoc, ← hv] at h2
      simp only [Category.assoc, HomologicalComplex.homotopyCofiber.inrX_fstX, comp_zero,
        Preadditive.neg_comp, CategoryTheory.Preadditive.comp_neg, neg_eq_zero] at h2
      exact neg_eq_zero.mp h2.symm
    rw [← Category.assoc] at hfstv
    have hfstv0 : v ≫ HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl) = 0 :=
      (Preadditive.mono_iff_cancel_zero _).mp hdFmono _ _ hfstv
    have hsndv : v ≫ HomologicalComplex.homotopyCofiber.sndX φ (-2) = 0 :=
      hB2.eq_of_tgt _ _
    have hv0 : v = 0 := HomologicalComplex.homotopyCofiber.ext_to_X φ (-2) (-1) (by rfl)
      (by rw [hfstv0, zero_comp]) (by rw [hsndv, zero_comp])
    have hπinr : π ≫ (u ≫ HomologicalComplex.homotopyCofiber.inrX φ (-1)) = 0 := by
      rw [hv, hv0, zero_comp]
    have hπu2 : π ≫ u = 0 := by
      have e : π ≫ u = (π ≫ u) ≫ HomologicalComplex.homotopyCofiber.inrX φ (-1) ≫
          HomologicalComplex.homotopyCofiber.sndX φ (-1) := by
        rw [HomologicalComplex.homotopyCofiber.inrX_sndX, Category.comp_id]
      rw [e, ← Category.assoc, Category.assoc π u _, hπinr, zero_comp]
    exact (cancel_epi π).mp (by rw [hπu2, comp_zero])
  have hexact : (ShortComplex.mk fminus1 g1 hzero).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z z hz
    change z ≫ g1 = 0 at hz
    haveI : Epi π1 := by
      rw [hπ1def]
      infer_instance
    have hzpull : pullback.fst z π1 ≫ z = pullback.snd z π1 ≫ π1 := pullback.condition
    have hcond : (HomologicalComplex.homotopyCofiber φ).d (-2) (-1) ≫ π1 = 0 :=
      cokernel.condition _
    have ha : (pullback.snd z π1 ≫ HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) ≫
        q.f 0 = 0 := by
      rw [Category.assoc, ← hg1, ← Category.assoc, ← hzpull, Category.assoc, hz, comp_zero]
    haveI : IsIso (F.iCycles 0) :=
      HomologicalComplex.isIso_iCycles F 0 1 (by simp) (hF1.eq_of_tgt _ _)
    set ã : pullback z π1 ⟶ F.cycles 0 :=
      (pullback.snd z π1 ≫ HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) ≫
        inv (F.iCycles 0) with hãdef
    have h1 : ((ã ≫ HomologicalComplex.cyclesMap q 0) ≫
        (((CochainComplex.singleFunctor C 0).obj P).iCycles 0)) =
        (pullback.snd z π1 ≫ HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) ≫
          q.f 0 := by
      rw [Category.assoc, HomologicalComplex.cyclesMap_i, hãdef, Category.assoc,
        ← Category.assoc (inv (F.iCycles 0)) (F.iCycles 0) (q.f 0), IsIso.inv_hom_id,
        Category.id_comp]
    have h2 : ã ≫ HomologicalComplex.cyclesMap q 0 ≫
        (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0) = 0 := by
      have h3 := congrArg (fun t => t ≫ inv
        (((CochainComplex.singleFunctor C 0).obj P).iCycles 0) ≫
        (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0)) h1
      have e1gen : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Y ⟶ W) [IsIso g],
          (f ≫ g) ≫ inv g ≫ h = f ≫ h := by
        intro X Y Z W f g h _
        rw [← Category.assoc, Category.assoc f g (inv g), IsIso.hom_inv_id, Category.comp_id]
      have e1 : ((ã ≫ HomologicalComplex.cyclesMap q 0) ≫
          (((CochainComplex.singleFunctor C 0).obj P).iCycles 0)) ≫
          inv (((CochainComplex.singleFunctor C 0).obj P).iCycles 0) ≫
          (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0) =
          ã ≫ HomologicalComplex.cyclesMap q 0 ≫
            (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0) := by
        rw [e1gen, Category.assoc]
      have e2 : ((pullback.snd z π1 ≫
            HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) ≫ q.f 0) ≫
          inv (((CochainComplex.singleFunctor C 0).obj P).iCycles 0) ≫
          (((CochainComplex.singleFunctor C 0).obj P).homologyπ 0) = 0 := by
        rw [← Category.assoc, ha, zero_comp, zero_comp]
      rw [e1, e2] at h3
      exact h3
    have hãπ : ã ≫ F.homologyπ 0 = 0 := by
      haveI : IsIso (HomologicalComplex.homologyMap q 0) := inferInstance
      apply (cancel_mono (HomologicalComplex.homologyMap q 0)).mp
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality, h2, zero_comp]
    obtain ⟨W', π', hπ', b, hb⟩ :=
      (CategoryTheory.Limits.CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
        (F.homologyIsCokernel (-1) 0 (by simp)) ã).mp hãπ
    haveI := hπ'
    have hba : π' ≫ (pullback.snd z π1 ≫
        HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) = b ≫ F.d (-1) 0 := by
      have hh1 : π' ≫ ã ≫ F.iCycles 0 = b ≫ F.d (-1) 0 := by
        rw [← Category.assoc, hb, Category.assoc, HomologicalComplex.toCycles_i]
      simp only [hãdef, Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
        at hh1
      exact hh1
    set z' : W' ⟶ (HomologicalComplex.homotopyCofiber φ).X (-1) :=
      π' ≫ pullback.snd z π1 + b ≫ HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2)
        (by rfl) ≫ (HomologicalComplex.homotopyCofiber φ).d (-2) (-1) with hz'def
    have hfst0 : z' ≫ HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl) = 0 := by
      have e1 : (b ≫ HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2) (by rfl) ≫
          (HomologicalComplex.homotopyCofiber φ).d (-2) (-1)) ≫
          HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl) =
          -(b ≫ F.d (-1) 0) := by
        calc (b ≫ HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2) (by rfl) ≫
              (HomologicalComplex.homotopyCofiber φ).d (-2) (-1)) ≫
              HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)
            = b ≫ HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2) (by rfl) ≫
                ((HomologicalComplex.homotopyCofiber φ).d (-2) (-1) ≫
                  HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 (by rfl)) := by
              rw [Category.assoc, Category.assoc]
          _ = b ≫ HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2) (by rfl) ≫
                (-HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl) ≫
                  F.d (-1) 0) := by
              rw [HomologicalComplex.homotopyCofiber_d,
                HomologicalComplex.homotopyCofiber.d_fstX φ (-2) (-1) 0 (by rfl) (by rfl)]
          _ = -(b ≫ F.d (-1) 0) := by
              rw [CategoryTheory.Preadditive.comp_neg,
                CategoryTheory.Preadditive.comp_neg,
                ← Category.assoc (HomologicalComplex.homotopyCofiber.inlX φ (-1) (-2) (by rfl))
                  (HomologicalComplex.homotopyCofiber.fstX φ (-2) (-1) (by rfl)) (F.d (-1) 0),
                HomologicalComplex.homotopyCofiber.inlX_fstX, Category.id_comp]
      rw [hz'def, Preadditive.add_comp, Category.assoc, e1, ← hba, add_neg_cancel]
    have hz'π : z' ≫ π1 = π' ≫ pullback.fst z π1 ≫ z := by
      rw [hz'def, Preadditive.add_comp, Category.assoc, ← hzpull]
      simp only [Category.assoc, hcond, comp_zero, add_zero]
    have hz'snd : (z' ≫ HomologicalComplex.homotopyCofiber.sndX φ (-1)) ≫ fminus1 =
        z' ≫ π1 := by
      have hzi : (z' ≫ HomologicalComplex.homotopyCofiber.sndX φ (-1)) ≫
          HomologicalComplex.homotopyCofiber.inrX φ (-1) = z' := by
        apply HomologicalComplex.homotopyCofiber.ext_to_X φ (-1) 0 (by rfl)
        · rw [Category.assoc, HomologicalComplex.homotopyCofiber.inrX_fstX, comp_zero, hfst0]
        · rw [Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX, Category.comp_id]
      rw [hfminus1def, ← Category.assoc (z' ≫
        HomologicalComplex.homotopyCofiber.sndX φ (-1)) _ π1, hzi]
    exact ⟨W', π' ≫ pullback.fst z π1, inferInstance,
      z' ≫ HomologicalComplex.homotopyCofiber.sndX φ (-1), by
        rw [Category.assoc, ← hz'π, ← hz'snd]⟩
  have hses1 : (ShortComplex.mk fminus1 g1 hzero).ShortExact :=
    ShortComplex.ShortExact.mk' hexact hmono hg1epi
  have hses : (ShortComplex.mk (fmap.f (-1)) g hzero').ShortExact :=
    Stacks.ShortComplex.shortExact_of_iso₂₃ hses1 e0.symm (Iso.refl P)
      hfm1.symm (by simp [hgdef, Category.assoc]) hzero'
  have hfψ : fmap = HomologicalComplex.homotopyCofiber.inr φ ≫ ψ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    by_cases hi1 : i = -1
    · subst hi1
      show ff (-1) = HomologicalComplex.homotopyCofiber.inrX φ (-1) ≫ ψf (-1)
      rw [hfm1, hψm1, hfminus1def, Category.assoc]
    · by_cases hi0 : i = 0
      · subst hi0
        show ff 0 = HomologicalComplex.homotopyCofiber.inrX φ 0 ≫ ψf 0
        rw [hf0, hψ0, ← Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX,
          Category.id_comp]
      · show ff i = HomologicalComplex.homotopyCofiber.inrX φ i ≫ ψf i
        rw [hfother i hi1 hi0, hψother i hi1 hi0, comp_zero]
  have hψq : QuasiIso ψ := by
    apply HodgeAtoms.quasiIso_of_cokernel_truncation hconeLe hconeGe hTge hTle ψ e0.symm
    · exact hψm1
    · haveI : IsIso (HomologicalComplex.homotopyCofiber.sndX φ 0) := by
        have hsnd : HomologicalComplex.homotopyCofiber.sndX φ 0 =
            (HomologicalComplex.homotopyCofiber.XIsoBiprod φ 0 1 (by rfl)).hom ≫
              biprod.snd := by
          apply HomologicalComplex.homotopyCofiber.ext_from_X φ 1 0 (by rfl)
          · simp [HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom]
          · simp [HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom]
        rw [hsnd]
        haveI : IsIso (biprod.snd : F.X 1 ⊞ B.X 0 ⟶ B.X 0) := ⟨⟨biprod.inr, by
          apply biprod.hom_ext'
          · simp only [← Category.assoc, biprod.inl_snd, zero_comp, Category.id_comp,
              Category.comp_id]
            exact (hF1.eq_of_src (biprod.inl : F.X 1 ⟶ F.X 1 ⊞ B.X 0) 0).symm
          · simp only [← Category.assoc, biprod.inr_snd, Category.id_comp, Category.comp_id],
            biprod.inr_snd⟩⟩
        infer_instance
      have hψ0' : ψ.f 0 = HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ e1.inv := hψ0
      rw [hψ0']
      infer_instance
  exact ⟨T, ψ, hψq, fmap, g, hzero', hses, hf0iso, hTge, hTle, hTzero, hfψ⟩

end HodgeAtoms
