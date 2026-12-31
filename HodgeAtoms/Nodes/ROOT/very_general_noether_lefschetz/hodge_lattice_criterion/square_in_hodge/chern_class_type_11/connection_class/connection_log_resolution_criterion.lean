module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import StacksFrontier.Algebra.Category.Grp.Products
import TauCeti.Algebra.Category.Grp.Preadditive
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_exact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.ext_zero_via_resolution
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.api
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections_public.mathlib_sheaf_h_derived_sections
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_total_boundary_two
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Algebra.Homology.ConcreteCategory

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step 2 of assessment 657 for `connection_log_c1_class`: from the cochain
equations for `h` and `σ` alone (no comparison assumed), the injective-resolution
Ext chase and the total-complex criterion give the negative disjunct. -/
@[blueprint "connection_log_resolution_criterion"]
theorem connectionLogResolutionCriterion {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    [hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω]
    {κ : Type} (U : κ → Opens (TopCat.of Y)) (hU : IsOpenCover U)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (E : FrameExtension n Y Z.Fiber)
    (ρ : (exponentialSequence n Y).X₁ ≅
      TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ))
    (hρ : ρ = (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapIso
      AddEquiv.ulift.toAddCommGrpIso)
    (h : ↑(((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).X 1))
    (σ : ↑(((cechComplexFunctor U).obj E.X.obj).X 0))
    (hδ : ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h =
        (((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
          ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
            (((cechComplexFunctor U).obj
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))))
    (hσg : ∀ a : Fin 1 → κ,
        E.g.hom.app (op (∏ᶜ (U ∘ a)))
            ((Pi.π (fun a : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom σ) =
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from (∏ᶜ (U ∘ a))).op
            (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
              Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)))
                (ULift.up 1)))
    (hσδ : ((((cechComplexFunctor U).obj E.X.obj).d 0 1).hom σ =
        -(((cechComplexFunctor U).map E.f.hom).f 1).hom
          ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h))) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    let a := cechToSheafCohomologyComparison X κ U hU F 2
        (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
    let c := SheafSingular.singularToConstantSheafCohomology n Y 2
        (integralFirstChernClass n Y Z.Fiber)
    a = -c := by
  classical
  let F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat :=
    TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)
  let R : InjectiveResolution F := CategoryTheory.injectiveResolution F
  have hS : (exponentialSequence n Y).ShortExact := exponentialSequence_shortExact n Y
  haveI : Mono (exponentialSequence n Y).f := hS.mono_f
  haveI : Epi (exponentialSequence n Y).g := hS.epi_g
  obtain ⟨lam, hlam⟩ := Injective.factors (ρ.hom ≫ R.ι₀) (exponentialSequence n Y).f
  have hlamd : (exponentialSequence n Y).f ≫ (lam ≫ R.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, hlam, Category.assoc]
    simp
  obtain ⟨β, hβ⟩ := hS.exact.desc' (-(lam ≫ R.cocomplex.d 0 1)) (by
    simp [hlamd])
  have hβd : β ≫ R.cocomplex.d 1 2 = 0 := by
    haveI := hS.epi_g
    apply (cancel_epi (exponentialSequence n Y).g).mp
    rw [← Category.assoc, hβ]
    simp [Category.assoc, HomologicalComplex.d_comp_d]
  haveI : Mono (ShortComplex.mk E.f E.g E.zero).f := E.shortExact.mono_f
  haveI : Epi (ShortComplex.mk E.f E.g E.zero).g := E.shortExact.epi_g
  obtain ⟨μ, hμ⟩ := @Injective.factors _ _ _ _ _ _ β (ShortComplex.mk E.f E.g E.zero).f
    E.shortExact.mono_f
  have hμd0 : (ShortComplex.mk E.f E.g E.zero).f ≫ (μ ≫ R.cocomplex.d 1 2) = 0 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R.cocomplex.d 1 2) hμ).trans hβd)
  obtain ⟨ν', hν'⟩ := E.shortExact.exact.desc' (μ ≫ R.cocomplex.d 1 2) hμd0
  have hν'd : ν' ≫ R.cocomplex.d 2 3 = 0 := by
    apply (cancel_epi (ShortComplex.mk E.f E.g E.zero).g).mp
    rw [← Category.assoc, hν']
    simp [Category.assoc, HomologicalComplex.d_comp_d]
  have hf3S : Int.negOnePow 1 • (exponentialSequence n Y).g ≫ β =
      lam ≫ R.cocomplex.d 0 1 := by
    simp [hβ]
  have hf3E : Int.negOnePow 2 • (ShortComplex.mk E.f E.g E.zero).g ≫ ν' =
      μ ≫ R.cocomplex.d 1 2 := by
    have e2 : Int.negOnePow (2 : ℤ) = 1 := rfl
    simp [hν', e2]
  have step1 : hS.extClass.comp
        (R.extMk (ρ.hom ≫ R.ι₀) 1 (by norm_num) (by simp)) (by norm_num) =
      R.extMk β 2 (by norm_num) hβd :=
    InjectiveResolution.extClass_comp_extMk R hS (ρ.hom ≫ R.ι₀) lam hlam 1 rfl β hf3S 2 rfl
  have step2 : E.shortExact.extClass.comp
        (R.extMk β 2 (by norm_num) hβd) (by norm_num) =
      R.extMk ν' 3 (by norm_num) hν'd :=
    InjectiveResolution.extClass_comp_extMk R E.shortExact β μ hμ 2 rfl ν' hf3E 3 rfl
  have hφ : (TopCat.Sheaf.constantFunctor (TopCat.of Y)).map
        AddEquiv.ulift.toAddCommGrpIso.hom = ρ.hom := by
    rw [hρ]
    rfl
  have hδeq : Sheaf.H.δ hS 1 2 rfl E.shortExact.extClass =
      E.shortExact.extClass.comp hS.extClass (by norm_num) := rfl
  have hExt : R.extMk ν' 3 (by norm_num) hν'd =
      SheafSingular.singularToConstantSheafCohomology n Y 2
        (integralFirstChernClass n Y Z.Fiber) := by
    rw [singularToConstantSheafCohomology_integralFirstChernClass]
    calc R.extMk ν' 3 (by norm_num) hν'd
        = E.shortExact.extClass.comp (R.extMk β 2 (by norm_num) hβd) (by norm_num) :=
          step2.symm
      _ = E.shortExact.extClass.comp
            (hS.extClass.comp (CategoryTheory.Abelian.Ext.mk₀ ρ.hom)
              (show 1 + 0 = 1 from add_zero 1)) (show 1 + 1 = 2 from rfl) := by
          have e1 : R.extMk β 2 (by norm_num) hβd =
              hS.extClass.comp (CategoryTheory.Abelian.Ext.mk₀ ρ.hom)
                (show 1 + 0 = 1 from add_zero 1) :=
            step1.symm.trans (congrArg
              (hS.extClass.comp · (show 1 + 0 = 1 from add_zero 1))
              (extZero_via_resolution R ρ.hom))
          exact congrArg (fun w => E.shortExact.extClass.comp w (show 1 + 1 = 2 from rfl)) e1
      _ = (E.shortExact.extClass.comp hS.extClass (show 1 + 1 = 2 from rfl)).comp
            (CategoryTheory.Abelian.Ext.mk₀ ρ.hom) (show 2 + 0 = 2 from add_zero 2) :=
          (CategoryTheory.Abelian.Ext.comp_assoc E.shortExact.extClass hS.extClass
            (CategoryTheory.Abelian.Ext.mk₀ ρ.hom) (show 1 + 1 = 2 from rfl)
            (show 1 + 0 = 1 from add_zero 1) (show 1 + 1 + 0 = 2 from by norm_num)).symm
      _ = (CategoryTheory.Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor (TopCat.of Y)).map
            AddEquiv.ulift.toAddCommGrpIso.hom)).postcomp
            ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
              (AddCommGrpCat.of (ULift.{0} ℤ))) (show 2 + 0 = 2 from add_zero 2)
            (exponentialChernClass n Y Z.Fiber) := by
          rw [hφ, exponentialChernClass_eq_delta, lineBundleClass_eq_extClass, hδeq]
          rfl
  let Zsh : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0} :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift.{0} ℤ))
  let oneZ : CategoryTheory.ToType (Zsh.obj.obj (op (⊤_ (Opens (TopCat.of Y))))) :=
    ConcreteCategory.hom
      ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}
        Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)
  let oneZ' : CategoryTheory.ToType (Zsh.obj.obj (op ⊤)) :=
    ConcreteCategory.hom
      (Zsh.obj.map (Limits.terminal.from (⊤ : Opens (TopCat.of Y))).op) oneZ
  let ΓN : CochainComplex AddCommGrpCat.{0} ℕ :=
    (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      R.cocomplex
  let vsec : CategoryTheory.ToType (ΓN.X 2) :=
    ConcreteCategory.hom (ν'.hom.app (op ⊤)) oneZ'
  have hvs : ConcreteCategory.hom (ΓN.d 2 3) vsec = 0 := by
    calc ConcreteCategory.hom (ΓN.d 2 3) vsec =
        ConcreteCategory.hom ((ν' ≫ R.cocomplex.d 2 3).hom.app (op ⊤)) oneZ' := rfl
      _ = 0 := by rw [hν'd]; rfl
  have hj : (ComplexShape.up ℕ).next 2 = 3 := ComplexShape.next_eq' _ rfl
  let _ : HasForget₂ AddCommGrpCat.{0} Ab.{0} := ⟨𝟭 AddCommGrpCat.{0}, rfl⟩
  have : (forget₂ AddCommGrpCat.{0} Ab.{0}).Additive := by
    show (𝟭 AddCommGrpCat.{0}).Additive
    infer_instance
  have : (forget₂ AddCommGrpCat.{0} Ab.{0}).PreservesHomology := by
    show (𝟭 AddCommGrpCat.{0}).PreservesHomology
    constructor <;> infer_instance
  let y0 : CategoryTheory.ToType (ΓN.cycles 2) := ΓN.cyclesMk vsec 3 hj hvs
  have hy_i : ConcreteCategory.hom (ΓN.iCycles 2) y0 = vsec :=
    ΓN.i_cyclesMk vsec 3 hj hvs
  let t10 : CategoryTheory.ToType
      ((((cechComplexFunctor U).obj
        ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).X 1)) :=
    ConcreteCategory.hom
      (((cechComplexFunctor U).map
        ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).map lam)).f 1) h
  let t01 : CategoryTheory.ToType
      ((((cechComplexFunctor U).obj
        ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).obj (R.cocomplex.X 1))).X 0)) :=
    ConcreteCategory.hom
      (((cechComplexFunctor U).map
        ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).map μ)).f 0) σ
  have ht : ConcreteCategory.hom
        ((((cechComplexFunctor U).obj
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).d 1 2)) t10 =
      ConcreteCategory.hom
        ((((cechComplexFunctor U).map
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).map R.ι₀)).f 2))
        (ConcreteCategory.hom
          ((((cechComplexFunctor U).obj
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj F)).iCycles 2)) z) := by
    calc ConcreteCategory.hom
          ((((cechComplexFunctor U).obj
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).d 1 2)) t10 =
        ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map lam)).f 2))
          (ConcreteCategory.hom
            ((((cechComplexFunctor U).obj
              (exponentialSequence n Y).X₂.obj).d 1 2)) h) := by
          exact ConcreteCategory.congr_hom
            ((((cechComplexFunctor U).map
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).map lam)).comm 1 2)) h
      _ = ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map R.ι₀)).f 2))
          (ConcreteCategory.hom
            ((((cechComplexFunctor U).obj
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).obj F)).iCycles 2)) z) := by
          rw [hδ]
          simp only [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
            ← Functor.map_comp]
          congr 2
          simp only [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp]
          congr 1
          congr 2
          congr 1
          exact congrArg (·.hom) (by
            rw [hlam, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] :
            ρ.inv ≫ (exponentialSequence n Y).f ≫ lam = R.ι₀)
  have hmid : ConcreteCategory.hom
        ((((cechComplexFunctor U).obj
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (R.cocomplex.X 1))).d 0 1)) t01 =
      ConcreteCategory.hom
        ((((cechComplexFunctor U).map
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 1)) t10 := by
    calc ConcreteCategory.hom
          ((((cechComplexFunctor U).obj
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (R.cocomplex.X 1))).d 0 1)) t01 =
        ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map μ)).f 1))
          (ConcreteCategory.hom
            ((((cechComplexFunctor U).obj E.X.obj).d 0 1)) σ) := by
          exact ConcreteCategory.congr_hom
            ((((cechComplexFunctor U).map
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).map μ)).comm 0 1)) σ
      _ = -ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map ((exponentialSequence n Y).g ≫ β))).f 1)) h := by
          rw [hσδ, map_neg]
          erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
            ← Functor.map_comp, ← Functor.map_comp]
          congr 2
          congr 1
          congr 1
          congr 1
          exact congrArg (fun φ => (exponentialSequence n Y).g.hom ≫ φ.hom) hμ
      _ = ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 1))
          (ConcreteCategory.hom
            ((((cechComplexFunctor U).map
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).map lam)).f 1)) h) := by
          rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
            ← Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 2
          simp [hβ, map_neg, ← ConcreteCategory.comp_apply,
            ← HomologicalComplex.comp_f, ← Functor.map_comp]
          rw [show (-lam ≫ R.cocomplex.d 0 1).hom =
              -(lam.hom ≫ (R.cocomplex.d 0 1).hom) from rfl]
          simp [map_neg]
      _ = ConcreteCategory.hom
          ((((cechComplexFunctor U).map
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 1)) t10 := rfl
  have pi_ext : ∀ {Q : (Opens (TopCat.of Y))ᵒᵖ ⥤ AddCommGrpCat.{0}}
      (a b : CategoryTheory.ToType (((cechComplexFunctor U).obj Q).X 0)),
      (∀ s : Fin 1 → κ,
        ConcreteCategory.hom
          (Pi.π (fun s : Fin 1 → κ => Q.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s) a =
        ConcreteCategory.hom
          (Pi.π (fun s : Fin 1 → κ => Q.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s) b) →
      a = b := by
    intro Q a b h
    apply (Concrete.productEquiv
      (fun s : Fin 1 → κ => Q.obj (op (∏ᶜ fun j : Fin 1 => U (s j))))).injective
    funext s
    exact (Concrete.productEquiv_apply_apply _ a s).trans
      ((h s).trans (Concrete.productEquiv_apply_apply _ b s).symm)
  have hy : ConcreteCategory.hom
        (Limits.Pi.lift (fun s : Fin 1 → κ =>
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom (ΓN.iCycles 2) y0) =
      ConcreteCategory.hom
        ((((cechComplexFunctor U).map
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).map (R.cocomplex.d 1 2))).f 0)) t01 := by
    rw [hy_i]
    apply pi_ext
    intro s
    have hL : ConcreteCategory.hom
          (Pi.π (fun s : Fin 1 → κ =>
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).obj
                (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
          (ConcreteCategory.hom
            (Limits.Pi.lift (fun s : Fin 1 → κ =>
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
                (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)) vsec) =
        ConcreteCategory.hom
          (((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op) vsec := by
      simp
    have hR : ConcreteCategory.hom
          (Pi.π (fun s : Fin 1 → κ =>
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).obj
                (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
          (ConcreteCategory.hom
            ((((cechComplexFunctor U).map
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).map (R.cocomplex.d 1 2))).f 0)) t01) =
        ConcreteCategory.hom
          ((R.cocomplex.d 1 2).hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom
            (Pi.π (fun s : Fin 1 → κ =>
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).obj
                  (op (∏ᶜ fun j : Fin 1 => U (s j)))) s) t01) := by
      erw [← ConcreteCategory.comp_apply,
        TauCeti.CategoryTheory.cechComplexFunctor_map_f_π, ConcreteCategory.comp_apply]
    have ht01π : ConcreteCategory.hom
          (Pi.π (fun s : Fin 1 → κ =>
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).obj
                (op (∏ᶜ fun j : Fin 1 => U (s j)))) s) t01 =
        ConcreteCategory.hom (μ.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom
            (Pi.π (fun s : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s) σ) := by
      erw [← ConcreteCategory.comp_apply,
        TauCeti.CategoryTheory.cechComplexFunctor_map_f_π, ConcreteCategory.comp_apply]
    rw [hL, hR, ht01π]
    calc ConcreteCategory.hom
          (((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op) vsec =
        ConcreteCategory.hom (ν'.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom
            (((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj Zsh).map
              (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op) oneZ') := by
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
          exact ConcreteCategory.congr_hom (ν'.hom.naturality _).symm oneZ'
      _ = ConcreteCategory.hom (ν'.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom (E.g.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
            (ConcreteCategory.hom
              (Pi.π (fun s : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
              σ)) := by
          congr 1
          calc ConcreteCategory.hom
                (((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
                  AddCommGrpCat.{0}).obj Zsh).map
                  (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op) oneZ' =
              ConcreteCategory.hom
                (Zsh.obj.map (Limits.terminal.from (∏ᶜ fun j : Fin 1 => U (s j))).op)
                (ConcreteCategory.hom
                  ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
                    AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app
                      (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)) := by
                show ConcreteCategory.hom
                    (Zsh.obj.map
                      (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)
                    (ConcreteCategory.hom
                      (Zsh.obj.map
                        (Limits.terminal.from (⊤ : Opens (TopCat.of Y))).op) oneZ) = _
                rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
                  show (Limits.terminal.from (⊤ : Opens (TopCat.of Y))).op ≫
                      (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op =
                    (Limits.terminal.from (∏ᶜ fun j : Fin 1 => U (s j))).op from
                    Subsingleton.elim _ _]
            _ = ConcreteCategory.hom (E.g.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
                (ConcreteCategory.hom
                  (Pi.π (fun s : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
                  σ) := (hσg s).symm
      _ = ConcreteCategory.hom ((μ ≫ R.cocomplex.d 1 2).hom.app
            (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom
            (Pi.π (fun s : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
            σ) := by
          rw [← ConcreteCategory.comp_apply]
          exact ConcreteCategory.congr_hom
            (congrArg (fun φ => φ.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j)))) hν') _
      _ = ConcreteCategory.hom ((R.cocomplex.d 1 2).hom.app
            (op (∏ᶜ fun j : Fin 1 => U (s j))))
          (ConcreteCategory.hom (μ.hom.app (op (∏ᶜ fun j : Fin 1 => U (s j))))
            (ConcreteCategory.hom
              (Pi.π (fun s : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ fun j : Fin 1 => U (s j)))) s)
              σ)) := rfl
  have hTB := cech_total_boundary_comparison_two (TopCat.of Y) κ U R z t10 t01 ht hmid y0 hy
  obtain ⟨⟨η, hηapp, hcompW⟩, -, -, -⟩ := Classical.choose_spec
    (mathlib_sheaf_h_derived_sections (Opens.grothendieckTopology (TopCat.of Y))
      Limits.isTerminalTop)
  have hcompWext : ∀ (c : Zsh ⟶ R.cocomplex.X 2) (hc : c ≫ R.cocomplex.d 2 3 = 0),
      ∃ zz : ((((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj R.cochainComplex).cycles ((2 : ℕ) : ℤ),
        ConcreteCategory.hom
          (((((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex).iCycles ((2 : ℕ) : ℤ)) zz =
          η.hom.app (R.cochainComplex.X ((2 : ℕ) : ℤ))
            (c ≫ (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) ∧
        Classical.choose (mathlib_sheaf_h_derived_sections
            (Opens.grothendieckTopology (TopCat.of Y)) Limits.isTerminalTop) F R 2
            (R.extMk c 3 rfl hc) =
          ConcreteCategory.hom
            (((((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj R.cochainComplex).homologyπ ((2 : ℕ) : ℤ)) zz := by
    intro c hc
    classical
    let n : ℤ := ((2 : ℕ) : ℤ)
    let ZshW : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0} :=
      (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))
    let K := (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}) 0).obj ZshW
    let HC := CochainComplex.HomComplex K R.cochainComplex
    let D := CochainComplex.HomComplex.leftHomologyData K R.cochainComplex n
    let SecK := (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
        AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj R.cochainComplex
    let Φ : HC ⟶ SecK :=
      (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda ZshW
        R.cochainComplex).hom ≫
        ((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app R.cochainComplex).hom
    let coc : CochainComplex.HomComplex.Cocycle K R.cochainComplex n :=
      CochainComplex.HomComplex.Cocycle.fromSingleMk
        (c ≫ (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) (zero_add ((2 : ℕ) : ℤ))
        ((2 + 1 : ℕ) : ℤ) (by omega)
        (by
          simp only [R.cochainComplex_d ((2 : ℕ) : ℤ) ((2 + 1 : ℕ) : ℤ) 2 (2 + 1) rfl rfl,
            Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc, Limits.zero_comp])
    let w := ConcreteCategory.hom D.cyclesIso.inv coc
    let z := ConcreteCategory.hom (HomologicalComplex.cyclesMap Φ n) w
    have hcoc_rfl : R.extEquivCohomologyClass (R.extMk c (2 + 1) rfl hc) =
        CochainComplex.HomComplex.CohomologyClass.mk coc := by
      simpa only [coc] using
        InjectiveResolution.extEquivCohomologyClass_extMk R c (2 + 1) rfl hc
    have hB1 : (CochainComplex.HomComplex.homologyAddEquiv K R.cochainComplex n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk coc) =
        ConcreteCategory.hom (HomologicalComplex.homologyπ HC n) w := by
      rw [CochainComplex.HomComplex.homologyAddEquiv,
        Iso.addCommGroupIsoToAddEquiv_symm_apply, HomologicalComplex.homologyπ]
      have hraw := ConcreteCategory.congr_hom
        (CategoryTheory.ShortComplex.LeftHomologyData.π_comp_homologyIso_inv
          (HomologicalComplex.sc HC n) D) coc
      simp only [ConcreteCategory.comp_apply] at hraw
      rw [CochainComplex.HomComplex.leftHomologyData_π_hom_apply] at hraw
      simpa [w] using hraw
    have hinc : ConcreteCategory.hom (HomologicalComplex.iCycles HC n) w = coc.1 := by
      have hraw := ConcreteCategory.congr_hom D.cyclesIso_inv_comp_iCycles coc
      simp only [ConcreteCategory.comp_apply] at hraw
      rw [CochainComplex.HomComplex.leftHomologyData_i_hom_apply] at hraw
      simpa [HomologicalComplex.iCycles, w] using hraw
    have hφ : ConcreteCategory.hom (Φ.f n) coc.1 =
        η.hom.app (R.cochainComplex.X n)
          (c ≫ (R.cochainComplexXIso n 2 rfl).inv) := by
      have hcocval : coc.1 =
          CochainComplex.HomComplex.Cochain.fromSingleMk
            (c ≫ (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv)
            (zero_add ((2 : ℕ) : ℤ)) := by
        rfl
      have hηf : ((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            R.cochainComplex).hom.f n =
          η.hom.app (R.cochainComplex.X n) :=
        CategoryTheory.NatIso.mapHomologicalComplex_hom_app_f η _ _ _
      rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hcocval, hηf]
      congr 1
    have hmap : ConcreteCategory.hom (HomologicalComplex.iCycles SecK n) z =
        ConcreteCategory.hom (Φ.f n)
          (ConcreteCategory.hom (HomologicalComplex.iCycles HC n) w) := by
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Φ n) w
    have hsec : ConcreteCategory.hom (HomologicalComplex.iCycles SecK n) z =
        η.hom.app (R.cochainComplex.X n)
          (c ≫ (R.cochainComplexXIso n 2 rfl).inv) :=
      (hmap.trans (congrArg (ConcreteCategory.hom (Φ.f n)) hinc)).trans hφ
    have hB2 : ConcreteCategory.hom (HomologicalComplex.homologyMap Φ n)
        (ConcreteCategory.hom (HomologicalComplex.homologyπ HC n) w) =
        ConcreteCategory.hom (HomologicalComplex.homologyπ SecK n) z := by
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Φ n) w
    have hclass : ConcreteCategory.hom (HomologicalComplex.homologyMap Φ n)
        ((CochainComplex.HomComplex.homologyAddEquiv K R.cochainComplex n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk coc)) =
        ConcreteCategory.hom (HomologicalComplex.homologyπ SecK n) z :=
      (congrArg (ConcreteCategory.hom (HomologicalComplex.homologyMap Φ n)) hB1).trans hB2
    refine ⟨z, hsec, ?_⟩
    rw [hcompW F R 2, AddEquiv.trans_apply, AddEquiv.trans_apply,
      InjectiveResolution.extAddEquivCohomologyClass_apply, hcoc_rfl,
      Iso.addCommGroupIsoToAddEquiv_apply, Functor.mapIso_hom, Iso.trans_hom,
      HomologicalComplex.homologyFunctor_map]
    exact hclass
  let ΓZ : CochainComplex AddCommGrpCat.{0} ℤ :=
    (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj R.cochainComplex
  let u_int : CategoryTheory.ToType (ΓZ.X ((2 : ℕ) : ℤ)) :=
    ConcreteCategory.hom
      (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
        AddCommGrpCat.{0}).obj (op ⊤)).map
          (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) vsec
  have hu_int : ConcreteCategory.hom (ΓZ.d ((2 : ℕ) : ℤ) (3 : ℤ)) u_int = 0 := by
    calc ConcreteCategory.hom (ΓZ.d ((2 : ℕ) : ℤ) (3 : ℤ)) u_int =
        ConcreteCategory.hom
          (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (op ⊤)).map
              (R.cochainComplex.d ((2 : ℕ) : ℤ) (3 : ℤ)))
          (ConcreteCategory.hom
            (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj (op ⊤)).map
                (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) vsec) := rfl
      _ = ConcreteCategory.hom
          (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj (op ⊤)).map
              (R.cocomplex.d 2 3 ≫ (R.cochainComplexXIso (3 : ℤ) 3 rfl).inv)) vsec := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 2
          rw [R.cochainComplex_d ((2 : ℕ) : ℤ) (3 : ℤ) 2 3 rfl rfl]
          simp [Category.assoc]
      _ = 0 := by
          rw [Functor.map_comp, ConcreteCategory.comp_apply,
            show ConcreteCategory.hom
              (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).obj (op ⊤)).map (R.cocomplex.d 2 3)) vsec =
              ConcreteCategory.hom (ΓN.d 2 3) vsec from rfl, hvs, map_zero]
  have hnext_int : (ComplexShape.up ℤ).next ((2 : ℕ) : ℤ) = (3 : ℤ) :=
    (ComplexShape.up ℤ).next_eq' (show ((2 : ℕ) : ℤ) + 1 = (3 : ℤ) by norm_num)
  let c_int : CategoryTheory.ToType (ΓZ.cycles ((2 : ℕ) : ℤ)) :=
    ΓZ.cyclesMk u_int (3 : ℤ) hnext_int hu_int
  have hc_int_i : ConcreteCategory.hom (ΓZ.iCycles ((2 : ℕ) : ℤ)) c_int = u_int :=
    ΓZ.i_cyclesMk u_int (3 : ℤ) hnext_int hu_int
  have hc_int : ConcreteCategory.hom (ΓZ.iCycles ((2 : ℕ) : ℤ)) c_int =
      ConcreteCategory.hom
        (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).obj (op ⊤)).map
            (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv)
        (ConcreteCategory.hom (ΓN.iCycles 2) y0) := by
    erw [hc_int_i, hy_i]
  have hg := cechToSheafCohomologyComparison_globalSections_homology_iso_hom_homologyπ
    (TopCat.of Y) R 2 y0 c_int hc_int
  have hηv : η.hom.app (R.cochainComplex.X ((2 : ℕ) : ℤ))
        (ν' ≫ (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) =
      ConcreteCategory.hom
        (((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{0}).obj (op ⊤)).map
            (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv) vsec := by
    rw [hηapp, Adjunction.homEquiv_unit, ConcreteCategory.comp_apply]
    have hunitnat0 := (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
        AddCommGrpCat.{0}).unit.app ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℤ))) |>.naturality
        (Limits.terminal.from (⊤ : Opens (TopCat.of Y))).op
    have hunitnat := ConcreteCategory.congr_hom hunitnat0 (ULift.up 1)
    simp only [Functor.const_obj_map, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at hunitnat
    exact congrArg (fun w => ConcreteCategory.hom
      ((ν' ≫ (R.cochainComplexXIso ((2 : ℕ) : ℤ) 2 rfl).inv).hom.app (op ⊤)) w) hunitnat
  obtain ⟨zz, hz1, hz2⟩ := hcompWext ν' hν'd
  have hzz : zz = c_int :=
    (AddCommGrpCat.mono_iff_injective (ΓZ.iCycles ((2 : ℕ) : ℤ))).1 inferInstance
      (hz1.trans (hηv.trans hc_int_i.symm))
  have hcompWν' : Classical.choose (mathlib_sheaf_h_derived_sections
        (Opens.grothendieckTopology (TopCat.of Y)) Limits.isTerminalTop) F R 2
        (R.extMk ν' 3 rfl hν'd) =
      ConcreteCategory.hom (ΓZ.homologyπ ((2 : ℕ) : ℤ)) c_int := by
    rw [hz2, hzz]
  have hTB' : ConcreteCategory.hom
        (((((cechComplexFunctor U).obj
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj F)).extendHomologyIso
            ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap (cechResolutionAugmentation κ U F R) (2 : ℤ) ≫
            (cechToSheafCohomologyComparison_total_homology_iso (TopCat.of Y) κ U R 2).hom))
        (ConcreteCategory.hom
          ((((cechComplexFunctor U).obj
            ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
              AddCommGrpCat.{0}).obj F)).homologyπ 2)) z) =
      ConcreteCategory.hom
        (HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2)
        (-ConcreteCategory.hom (ΓN.homologyπ 2) y0) := by
    rw [map_neg]
    exact hTB
  show cechToSheafCohomologyComparison (TopCat.of Y) κ U hU F 2
      (ConcreteCategory.hom
        ((((cechComplexFunctor U).obj
          ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).obj F)).homologyπ 2)) z) =
    -SheafSingular.singularToConstantSheafCohomology n Y 2
      (integralFirstChernClass n Y Z.Fiber)
  erw [cechToSheafCohomologyComparison_eq_of_restrictionAugmentation (TopCat.of Y) κ U hU
    F 2 _ _ hTB']
  have hgneg : ConcreteCategory.hom
        (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom
        (-ConcreteCategory.hom (ΓN.homologyπ 2) y0) =
      -ConcreteCategory.hom (ΓZ.homologyπ ((2 : ℕ) : ℤ)) c_int := by
    exact (map_neg (ConcreteCategory.hom
      (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom) _).trans
      (congrArg Neg.neg hg)
  rw [hgneg, map_neg, ← hExt]
  congr 1
  exact (AddEquiv.symm_apply_eq _).mpr hcompWν'.symm

end HodgeAtoms
