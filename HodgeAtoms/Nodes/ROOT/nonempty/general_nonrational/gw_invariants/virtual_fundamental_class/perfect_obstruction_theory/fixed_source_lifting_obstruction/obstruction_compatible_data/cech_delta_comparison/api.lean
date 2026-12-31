module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.cochain_cycle_class
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

public section

open CategoryTheory Limits Opposite HomologicalComplex


namespace HodgeAtoms.PseudoTorsor

universe w' w v u

/-- In degree zero, sheaf cohomology of `F` is its global sections, via `Ext.addEquiv₀`,
the constant-sheaf–global-sections adjunction, and evaluation at `1`. -/
noncomputable def hZeroEquivGamma
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    (F : Sheaf J AddCommGrpCat.{max u v w}) :
    Sheaf.H F 0 ≃+ (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj F :=
  (Abelian.Ext.addEquiv₀ (X := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))) (Y := F)).trans
    (((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
      (AddCommGrpCat.of (ULift.{max u v w} ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj F)))

/-- The value of `hZeroEquivGamma` on the Ext class of a morphism from the constant
integer sheaf. -/
lemma hZeroEquivGamma_mk₀
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (χ : (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ)) ⟶ F) :
    hZeroEquivGamma F (Abelian.Ext.mk₀ χ) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj F))
        ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
          (AddCommGrpCat.of (ULift.{max u v w} ℤ)) F χ) := by
  dsimp only [hZeroEquivGamma]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
  have h1 : Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ χ) = χ := by
    rw [← Abelian.Ext.addEquiv₀_symm_apply χ]
    exact AddEquiv.apply_symm_apply _ _
  rw [h1]

open CategoryTheory.Limits in
lemma equivHomShift_symm_ofHom
    {D : Type*} [Category* D] [Preadditive D]
    {K L : CochainComplex D ℤ} (φ : K ⟶ L) :
    CochainComplex.HomComplex.Cocycle.equivHomShift.symm
      (CochainComplex.HomComplex.Cocycle.ofHom φ) =
      ShiftedHom.mk₀ (0 : ℤ) rfl φ := by
  apply CochainComplex.HomComplex.Cocycle.equivHomShift.injective
  rw [CochainComplex.HomComplex.Cocycle.equivHomShift.apply_symm_apply]
  rw [CochainComplex.HomComplex.Cocycle.equivHomShift_apply]
  apply CochainComplex.HomComplex.Cocycle.ext
  rw [CochainComplex.HomComplex.Cocycle.ofHom_coe,
    CochainComplex.HomComplex.Cocycle.rightUnshift_coe]
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.rightUnshift_v (p' := p) (hp' := by simp)]
  rw [CochainComplex.HomComplex.Cocycle.ofHom_coe]
  rw [ShiftedHom.mk₀]
  simp [CochainComplex.HomComplex.Cochain.ofHom,
    CochainComplex.HomComplex.Cochain.ofHoms_v,
    CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.comp_f,
    HomologicalComplex.XIsoOfEq_rfl, eqToIso_refl, Iso.inv_hom_id,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp]

open CategoryTheory.Limits in
lemma cocycle_fromSingleMk_ι'
    {D : Type*} [Category* D] [Abelian D] [HasExt D] {Y : D}
    (I : InjectiveResolution Y) :
    let f : Y ⟶ I.cochainComplex.X 0 :=
      I.ι.f 0 ≫ (I.cochainComplexXIso (0 : ℤ) 0 (by simp)).inv
    (CochainComplex.HomComplex.Cocycle.fromSingleMk f (zero_add 0) 1 (by simp)
        (by
          dsimp [f]
          simp [InjectiveResolution.cochainComplex_d,
            InjectiveResolution.ι_f_zero_comp_complex_d]) :
      CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor D 0).obj Y) I.cochainComplex 0) =
      CochainComplex.HomComplex.Cocycle.ofHom I.ι' := by
  intro f
  apply CochainComplex.HomComplex.Cocycle.ext
  apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv (p := 0) (q := 0) (n := 0)
    (zero_add 0)).injective
  simp [CochainComplex.HomComplex.Cocycle.fromSingleMk,
    CochainComplex.HomComplex.Cochain.fromSingleEquiv,
    CochainComplex.HomComplex.Cochain.fromSingleMk,
    CochainComplex.HomComplex.Cochain.ofHom, InjectiveResolution.ι'_f_zero,
    f]

open CategoryTheory.Limits in
lemma extMk_ofShortExact_ι₀
    {D : Type*} [Category* D] [Abelian D] [HasExt D]
    {S : ShortComplex D} (hS : S.ShortExact) [Injective S.X₂]
    (R : InjectiveResolution S.X₃) :
    let I := R.ofShortExact hS
    I.extMk (I.ι.f 0) 1 rfl (by simp) = Abelian.Ext.mk₀ (𝟙 S.X₁) := by
  intro I
  letI := HasDerivedCategory.standard D
  ext
  simp only [Abelian.Ext.mk₀_hom, InjectiveResolution.extMk_hom,
    DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app,
    Nat.cast_zero, Nat.cast_one]
  have hcoc : (CochainComplex.HomComplex.Cocycle.fromSingleMk
      (I.ι.f 0 ≫ (I.cochainComplexXIso ((0 : ℕ) : ℤ) 0 (by simp)).inv) (zero_add 0)
      (1 : ℤ) (by norm_num) (by simp [InjectiveResolution.cochainComplex_d]) :
        CochainComplex.HomComplex.Cocycle
          ((CochainComplex.singleFunctor D 0).obj
            (((CochainComplex.single₀ D).obj S.X₁).X 0)) I.cochainComplex 0) =
      CochainComplex.HomComplex.Cocycle.ofHom I.ι' := by
    have h := cocycle_fromSingleMk_ι' I
    simpa using h
  rw [hcoc, equivHomShift_symm_ofHom]
  rw [ShiftedHom.map_mk₀ (m₀ := (0 : ℤ)) (hm₀ := rfl) (f := I.ι') (F := DerivedCategory.Q)]
  simp only [ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_id_comp]
  simp [IsIso.hom_inv_id, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.Limits in
lemma ofShortExact_extMk_ι₀_eq_neg_extClass
    {D : Type*} [Category* D] [Abelian D] [HasExt D]
    {S : ShortComplex D} (hS : S.ShortExact) [Injective S.X₂]
    (R : InjectiveResolution S.X₃) :
    let I := R.ofShortExact hS
    I.extMk R.ι₀ 2 rfl (by
      rw [show I.cocomplex.d 1 2 = R.cocomplex.d 0 1 from
        InjectiveResolution.ofShortExact_cocomplex_d_succ_succ hS R 0 1]
      exact R.ι₀_comp_d) = - hS.extClass := by
  intro I
  have hd12 : I.cocomplex.d 1 2 = R.cocomplex.d 0 1 :=
    InjectiveResolution.ofShortExact_cocomplex_d_succ_succ hS R 0 1
  have hd01 : I.cocomplex.d 0 1 = S.g ≫ R.ι₀ :=
    InjectiveResolution.ofShortExact_cocomplex_d_zero_one hS R
  have hcoc : R.ι₀ ≫ I.cocomplex.d 1 2 = 0 := by
    rw [hd12]
    exact R.ι₀_comp_d
  let f₁ : S.X₁ ⟶ I.cocomplex.X 0 := I.ι.f 0
  let f₂ : S.X₂ ⟶ I.cocomplex.X 0 := 𝟙 S.X₂
  let f₃ : S.X₃ ⟶ I.cocomplex.X 1 := -R.ι₀
  have hf₁coc : f₁ ≫ I.cocomplex.d 0 1 = 0 := by
    dsimp [f₁]
    rw [hd01, InjectiveResolution.ι_f_zero, InjectiveResolution.ofShortExact_ι₀]
    simp [ShortComplex.zero]
  have hf₂ : S.f ≫ f₂ = f₁ := by
    dsimp [f₁, f₂]
    rw [Category.comp_id, InjectiveResolution.ι_f_zero,
      InjectiveResolution.ofShortExact_ι₀]
  have hf₃ : Int.negOnePow 1 • (S.g ≫ f₃) = f₂ ≫ I.cocomplex.d 0 1 := by
    dsimp [f₂, f₃]
    rw [hd01]
    simp [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  have hf₃coc : f₃ ≫ I.cocomplex.d 1 2 = 0 := by
    rw [hd12]
    dsimp [f₃]
    rw [Preadditive.neg_comp, R.ι₀_comp_d]
    simp
  have hstep := InjectiveResolution.extClass_comp_extMk I hS f₁ f₂ hf₂ 1 rfl f₃ hf₃ 2 rfl
  have h1 : I.extMk f₁ 1 rfl hf₁coc = Abelian.Ext.mk₀ (𝟙 S.X₁) := by
    have h := extMk_ofShortExact_ι₀ hS R
    simpa [f₁] using h
  have h2 : I.extMk f₃ 2 rfl hf₃coc = - I.extMk R.ι₀ 2 rfl hcoc := by
    dsimp [f₃]
    rw [InjectiveResolution.neg_extMk]
  have h3 : hS.extClass.comp (Abelian.Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = hS.extClass :=
    Abelian.Ext.comp_mk₀_id hS.extClass
  have h4 : hS.extClass.comp (I.extMk f₁ 1 rfl hf₁coc) (by lia) =
      I.extMk f₃ 2 rfl hf₃coc := hstep
  rw [h1, h3] at h4
  have hmain : hS.extClass = - I.extMk R.ι₀ 2 rfl hcoc := h4.trans h2
  simpa using congrArg Neg.neg hmain.symm

section CycleClass

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]

lemma siteGlobalSectionsHomologyIso_cycle_apply
    (F : Sheaf J AddCommGrpCat.{max u v w}) (I : InjectiveResolution F) (n : ℕ)
    (u : (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).X n)
    (hu : (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).d n (n + 1) u = 0)
    (φ : (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ)) ⟶ I.cocomplex.X n)
    (hφ : φ ≫ I.cocomplex.d n (n + 1) = 0)
    (hφu : (AddCommGrpCat.uliftZMultiplesAddEquiv
        ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj (I.cocomplex.X n)))
      ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
        (AddCommGrpCat.of (ULift.{max u v w} ℤ)) (I.cocomplex.X n) φ) = u) :
    I.homologyLinearCoyonedaEquiv (k := ℤ)
        (X := (constantSheaf J AddCommGrpCat.{max u v w}).obj
          (AddCommGrpCat.of (ULift.{max u v w} ℤ))) n
      ((siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom
        (cochainCycleClass _ n u hu)) =
      I.extMk φ (n + 1) rfl hφ := by
  classical
  let K := I.cocomplex
  unfold siteGlobalSectionsHomologyIso
  extract_lets Z0 forgetModules0 gs c0 T0 e0 sections0 forgetHomology0 ident0
  let P := preadditiveCoyoneda.obj (op Z0)
  let KΓ := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex c0).obj K
  let KP := (P.mapHomologicalComplex c0).obj K
  let L := (T0.mapHomologicalComplex c0).obj K
  let S := (shortComplexFunctor (ModuleCat.{max u v w} ℤ) c0 n).obj L
  have hgs_φ : (gs.hom.app (K.X n)) φ = u := by
    simp only [gs, NatIso.ofComponents_hom_app, AddEquiv.toAddCommGrpIso_hom,
      AddCommGrpCat.ofHom_apply, AddEquiv.trans_apply]
    exact hφu
  have hφ_eq : gs.inv.app (K.X n) u = φ := by
    conv_lhs => rw [← hφu]
    simp only [gs, K, NatIso.ofComponents_inv_app]
    unfold AddEquiv.toAddCommGrpIso
    rw [AddCommGrpCat.ofHom_apply, AddEquiv.coe_toAddMonoidHom]
    exact AddEquiv.symm_apply_apply _ φ
  have hcomp_f : (e0.symm.app K).hom.f n = gs.inv.app (K.X n) := by
    simpa [e0] using
      (NatIso.mapHomologicalComplex_inv_app_f (α := gs) (c := c0) (C := K) (x := n))
  have hsections_hom :
      (sections0.app K).hom = homologyMap (e0.symm.app K).hom n := rfl
  have hP : KP.d n (n + 1) φ = 0 := by
    change (φ ≫ K.d n (n + 1)) = 0
    exact hφ
  have hsections_apply :
      (sections0.app K).hom (cochainCycleClass KΓ n u hu) =
        cochainCycleClass KP n φ hP := by
    rw [hsections_hom]
    have hmap := cochainCycleClass_map KΓ KP (e0.symm.app K).hom n u hu
    rw [← hmap]
    exact cochainCycleClass_congr KP (by rw [hcomp_f, hφ_eq]) _ _
  have hφL : (L.d n (n + 1)).hom φ = 0 := by
    change φ ≫ K.d n (n + 1) = 0
    exact hφ
  have hφK : ((forgetModules0.mapHomologicalComplex c0).obj L).d n (n + 1) φ = 0 := by
    change KP.d n (n + 1) φ = 0
    exact hP
  have hforget_hom : (forgetHomology0.app K).hom =
      (S.mapHomologyIso forgetModules0).hom := rfl
  have hforget_apply :
      (forgetHomology0.app K).hom (cochainCycleClass KP n φ hP) =
        L.moduleCatKerHomologyClass (n := n) (m := n + 1) (by simp [c0]) ⟨φ, hφL⟩ := by
    rw [hforget_hom]
    change (S.mapHomologyIso forgetModules0).hom
      (cochainCycleClass ((forgetModules0.mapHomologicalComplex c0).obj L) n φ hφK) =
        L.moduleCatKerHomologyClass (n := n) (m := n + 1) (by simp [c0]) ⟨φ, hφL⟩
    exact forget_mapHomologyIso_cycle L n φ hφL hφK
  have hident : (ident0.app K).hom =
      (sections0.app K).hom ≫ (forgetHomology0.app K).hom := rfl
  change I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z0) n
    ((ident0.app K).hom (cochainCycleClass KΓ n u hu)) =
    I.extMk φ (n + 1) rfl hφ
  rw [hident]
  change I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z0) n
    ((forgetHomology0.app K).hom ((sections0.app K).hom (cochainCycleClass KΓ n u hu))) =
    I.extMk φ (n + 1) rfl hφ
  rw [hsections_apply, hforget_apply]
  exact I.homologyLinearCoyonedaEquiv_moduleCatKerHomologyClass (n := n) ⟨φ, hφL⟩

end CycleClass
end HodgeAtoms.PseudoTorsor