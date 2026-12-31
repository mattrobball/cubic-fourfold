module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_resolution_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.total_differential_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.total_differential_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms.PseudoTorsor

attribute [local instance] HodgeAtoms.siteCechTotalComplexShape
attribute [local instance] _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasFiniteProducts (WithTerminal C)]
  [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]

/-- The comparison of signs, part D (first half), step (iii): for a short exact sequence
of abelian sheaves `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, a pseudo-torsor `P` under `S.X₁`, a cover `U`,
and local sections `s_i` of `P`, let `t` be a Čech zero-cochain on the enlarged cover with
values in `S.X₂` whose differential is the image under `S.f` of the section-difference
cocycle, and let `qΓ` be a global section of `S.X₃` whose restrictions are the local values of
the image of `t` under `S.g`. Then the derived Čech class of the sections equals the image
under the connecting homomorphism of `S` of `qΓ` viewed as an element of `H⁰(S.X₃)`: the sign
is `+1`, with no correction. -/
theorem derivedCechClass_eq_delta_of_cech_lift_of_injective_middle
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v w})} (hS : S.ShortExact)
    [Injective S.X₂]
    {ι : Type (max u v w)} (U : ι → C) (hU : J.CoversTop U)
    (P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (R : InjectiveResolution S.X₃)
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).X 0)
    (ht : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).d 0 1 t =
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
          (HodgeAtoms.siteCechPresheaf.map S.f)).f 1
        ((P.withTerminal S.X₁).sectionDifferenceCechCochain
          (WithTerminal.incl.obj ∘ U) s))
    (qΓ : (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃)
    (hqΓ : ∀ i, S.X₃.ΓRes (op (U i)) qΓ =
      (HodgeAtoms.siteCechPresheaf.obj S.X₃).map
        (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))).op
        (Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
            WithTerminal.incl.obj (U (b j))))) (fun _ => i)
          (((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
            (HodgeAtoms.siteCechPresheaf.map S.g)).f 0 t))) :
    P.derivedCechClass U hU s =
      Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ) := by
  classical
  let U' := WithTerminal.incl.obj ∘ U
  set δc := (P.withTerminal S.X₁).sectionDifferenceCechCochain U' s with hδc
  have hδ : ((cechComplexFunctor U').obj
      (HodgeAtoms.siteCechPresheaf.obj S.X₁)).d 1 2 δc = 0 :=
    (P.withTerminal S.X₁).sectionDifferenceCechCochain_laws U' s |>.1
  set z : ((cechComplexFunctor U').obj (HodgeAtoms.siteCechPresheaf.obj S.X₁)).homology 1 :=
    (P.withTerminal S.X₁).sectionDifferenceCechClass U' s with hzdef
  show HodgeAtoms.siteCechToSheafCohomology U hU S.X₁ 1 z = _
  -- the comparison formula for the chosen injective resolution `I` of `S.X₁`
  let ext := HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
  let D := ext ⋙ cechComplexFunctor U'
  let I : InjectiveResolution S.X₁ := R.ofShortExact hS
  let B := HomologicalComplex₂.flip
    ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  let Tot := B.total (ComplexShape.up ℕ)
  let SΓ := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex
  have hcmp := HodgeAtoms.Stack.siteCechComparisonResolutionFormula U hU S.X₁ I 1
  have hcmpe := congrArg (fun φ => φ z) hcmp
  dsimp only [] at hcmpe
  rw [AddCommGrpCat.ofHom_apply] at hcmpe
  simp only [ConcreteCategory.comp_apply] at hcmpe
  let a := (HodgeAtoms.siteCechTotalAugmentations U hU S.X₁ I).choose
  let b := (HodgeAtoms.siteCechTotalAugmentations U hU S.X₁ I).choose_spec.choose
  obtain ⟨haq, hbq, hqui⟩ :=
    (HodgeAtoms.siteCechTotalAugmentations U hU S.X₁ I).choose_spec.choose_spec
  haveI : QuasiIso a := hqui
  set hsec := (asIso (homologyMap a 1)).inv ((homologyMap b 1) z) with hsecdef
  -- global section transport along `R.ι₀`
  let uΓ : SΓ.X 1 :=
    (Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀ qΓ
  -- the comparison map `φ : c^{-1}F₂ → F₁` pulled back from `φq`
  letI : (constantSheaf J AddCommGrpCat.{max u v w}).Additive := by
    change ((Functor.const Cᵒᵖ) ⋙ presheafToSheaf J AddCommGrpCat.{max u v w}).Additive
    infer_instance
  let Z0 : AddCommGrpCat.{max u v w} := AddCommGrpCat.of (ULift.{max u v w} ℤ)
  let Z : Sheaf J AddCommGrpCat.{max u v w} :=
    (constantSheaf J AddCommGrpCat.{max u v w}).obj Z0
  let φq : Z ⟶ S.X₃ :=
    ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv Z0 S.X₃).symm
      ((AddCommGrpCat.uliftZMultiplesAddEquiv
        ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃)).symm qΓ)
  let φ : Z ⟶ I.cocomplex.X 1 := φq ≫ R.ι₀
  have hinner : (AddCommGrpCat.uliftZMultiplesAddEquiv
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃))
      ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
        Z0 S.X₃ φq) = qΓ := by
    dsimp only [φq]
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  -- cycle condition in the global-sections complex at `uΓ`
  have huΓ : SΓ.d 1 2 uΓ = 0 := by
    dsimp only [SΓ, uΓ, I]
    rw [Functor.mapHomologicalComplex_obj_d]
    rw [InjectiveResolution.ofShortExact_cocomplex_d_succ_succ hS R 0 1]
    calc
      (Sheaf.Γ J AddCommGrpCat.{max u v w}).map (R.cocomplex.d 0 1)
          ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀ qΓ) =
          ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀ ≫
            (Sheaf.Γ J AddCommGrpCat.{max u v w}).map (R.cocomplex.d 0 1)) qΓ := rfl
      _ = ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map
            (R.ι₀ ≫ R.cocomplex.d 0 1)) qΓ := by
              rw [Functor.map_comp]
      _ = 0 := by
              rw [InjectiveResolution.ι₀_comp_d R]
              simp
  -- `φ` is a cocycle
  have hφ : φ ≫ I.cocomplex.d 1 2 = 0 := by
    dsimp only [φ, I]
    rw [show (R.ofShortExact hS).cocomplex.d 1 2 = R.cocomplex.d 0 1 from
      InjectiveResolution.ofShortExact_cocomplex_d_succ_succ hS R 0 1]
    exact (Category.assoc φq R.ι₀ (R.cocomplex.d 0 1)).trans (by
      rw [InjectiveResolution.ι₀_comp_d R, CategoryTheory.Limits.comp_zero]
      rfl)
  -- `φ` evaluates to `uΓ` at `1`
  have hφu :
      (AddCommGrpCat.uliftZMultiplesAddEquiv
        ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj (I.cocomplex.X 1)))
        ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
          Z0 (I.cocomplex.X 1) φ) = uΓ := by
    have h1 : (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
        Z0 (I.cocomplex.X 1) φ =
        (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
          Z0 S.X₃ φq ≫
          (Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀ := by
      change (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv
          Z0 (I.cocomplex.X 1) (φq ≫ R.ι₀) =
        (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv
          Z0 S.X₃ φq ≫
          (Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀
      exact (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv_naturality_right
        (X := Z0) (Y := S.X₃) (Y' := I.cocomplex.X 1) φq R.ι₀
    rw [h1]
    have hcomp := AddCommGrpCat.uliftZMultiplesAddEquiv_comp
      (((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv Z0 S.X₃) φq)
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀)
    exact hcomp.trans (by rw [hinner])
  -- the coordinate computation identifying the Čech augmentation with the glued cochain
  have hqy : TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
      (ext.obj S.X₃) qΓ = (D.map S.g).f 0 t := by
    apply TauCeti.CategoryTheory.cechComplexFunctor_obj_X_ext
      (U := U') (P := ext.obj S.X₃) (n := 0)
    intro a
    let i := a 0
    have ha : a = fun _ : Fin 1 => i := by
      funext j
      fin_cases j
      rfl
    rw [ha]
    have hL : Pi.π (fun b : Fin 1 → ι =>
        (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i)
        (TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
          (ext.obj S.X₃) qΓ) =
        (ext.obj S.X₃).map (WithTerminal.starTerminal.from
          (∏ᶜ fun _ : Fin 1 => U' i)).op qΓ := by
      have hc := TauCeti.CategoryTheory.cechAugmentation₀_comp_π U'
        WithTerminal.starTerminal (ext.obj S.X₃) (fun _ : Fin 1 => i)
      have hval := ConcreteCategory.congr_hom hc qΓ
      change (ConcreteCategory.hom (Pi.π (fun b : Fin 1 → ι =>
          (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ : Fin 1 => i)))
          ((ConcreteCategory.hom (TauCeti.CategoryTheory.cechAugmentation₀ U'
            WithTerminal.starTerminal (ext.obj S.X₃))) qΓ) =
        (ConcreteCategory.hom ((ext.obj S.X₃).map
          (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op)) qΓ at hval
      exact hval
    have hsite : (ext.obj S.X₃).map
        (WithTerminal.starTerminal.from (U' i)).op = S.X₃.ΓRes (op (U i)) := by
      dsimp only [ext, U', HodgeAtoms.siteCechPresheaf, WithTerminal.incl]
      simp only [Functor.comp_map, WithTerminal.opEquiv_functor_map,
        WithInitial.lift_map]
      rfl
    have hcomp : (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))) ≫
        WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i) =
        WithTerminal.starTerminal.from (U' i) :=
      WithTerminal.starTerminal.hom_ext _ _
    have hop : (ext.obj S.X₃).map
          (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op ≫
        (ext.obj S.X₃).map (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op =
        (ext.obj S.X₃).map (WithTerminal.starTerminal.from (U' i)).op := by
      rw [← Functor.map_comp]
      rw [← op_comp]
      rw [hcomp]
    have hlift_iso : IsIso (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))) := by
      refine ⟨⟨Limits.Pi.π (fun _ : Fin 1 => U' i) default, ?_, ?_⟩⟩
      · rw [Limits.Pi.lift_comp_π]
      · apply Limits.Pi.hom_ext
        intro b
        fin_cases b
        rw [Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id,
          Category.id_comp]
        rfl
    have h2 : (ext.obj S.X₃).map
          (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
          ((ext.obj S.X₃).map
            (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op qΓ) =
        (ext.obj S.X₃).map
          (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
          (Pi.π (fun b : Fin 1 → ι =>
            (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i)
            ((D.map S.g).f 0 t)) := by
      have h1 : (ext.obj S.X₃).map
          (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
          ((ext.obj S.X₃).map
            (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op qΓ) =
          S.X₃.ΓRes (op (U i)) qΓ := by
        rw [show (ext.obj S.X₃).map
              (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
              ((ext.obj S.X₃).map
                (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op qΓ) =
            ((ext.obj S.X₃).map
                (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op ≫
              (ext.obj S.X₃).map
                (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op) qΓ from rfl]
        rw [hop, hsite]
        rfl
      exact h1.trans (hqΓ i)
    haveI : IsIso ((ext.obj S.X₃).map
        (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op) := inferInstance
    have hcoord : (ext.obj S.X₃).map
        (WithTerminal.starTerminal.from (∏ᶜ fun _ : Fin 1 => U' i)).op qΓ =
        Pi.π (fun b : Fin 1 → ι =>
          (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i)
          ((D.map S.g).f 0 t) :=
      (ConcreteCategory.bijective_of_isIso
        ((ext.obj S.X₃).map
          (Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op)).1 h2
    have hxi (x : ((cechComplexFunctor U').obj (ext.obj S.X₃)).X 0) :
        Pi.π (fun b : Fin 1 → ι =>
          (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ : Fin 1 => i)
          ((TauCeti.CategoryTheory.cechXIso U' (ext.obj S.X₃) 0).hom x) =
        Pi.π (fun b : Fin 1 → ι =>
          (ext.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ : Fin 1 => i) x := by
      have hπ := TauCeti.CategoryTheory.cechXIso_hom_π U' (ext.obj S.X₃) 0
        (fun _ : Fin 1 => i)
      have hcongr := ConcreteCategory.congr_hom hπ x
      rw [ConcreteCategory.comp_apply] at hcongr
      exact hcongr
    rw [hxi (TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
        (ext.obj S.X₃) qΓ), hxi ((D.map S.g).f 0 t)]
    exact hL.trans hcoord
  -- naturality of the Čech augmentation along `R.ι₀`
  have haug_nat : (D.map R.ι₀).f 0
      (TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
        (ext.obj S.X₃) qΓ) =
      TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
        (ext.obj (I.cocomplex.X 1)) uΓ := by
    have hna := TauCeti.CategoryTheory.augmentation₀_naturality U' WithTerminal.starTerminal
      (ext.obj S.X₃) (ext.map R.ι₀)
    have hval := ConcreteCategory.congr_hom hna qΓ
    change (ConcreteCategory.hom (((cechComplexFunctor U').map (ext.map R.ι₀)).f 0))
        ((ConcreteCategory.hom (TauCeti.CategoryTheory.cechAugmentation₀ U'
          WithTerminal.starTerminal (ext.obj S.X₃))) qΓ) =
      (ConcreteCategory.hom (TauCeti.CategoryTheory.cechAugmentation₀ U'
        WithTerminal.starTerminal (ext.obj (R.cocomplex.X 0))))
        ((ConcreteCategory.hom ((ext.map R.ι₀).app (op WithTerminal.star))) qΓ) at hval
    have happ : (ext.map R.ι₀).app (op WithTerminal.star) =
        (Sheaf.Γ J AddCommGrpCat.{max u v w}).map R.ι₀ := by
      rfl
    rw [happ] at hval
    exact hval
  have hkey : TauCeti.CategoryTheory.cechAugmentation₀ U' WithTerminal.starTerminal
      (ext.obj (I.cocomplex.X 1)) uΓ =
      (D.map R.ι₀).f 0 ((D.map S.g).f 0 t) := by
    rw [← haug_nat, hqy]
  -- reading the two sides of the boundary formula
  have hι0 : I.ι.f 0 = (show S.X₁ ⟶ I.cocomplex.X 0 from S.f) := by
    dsimp only [I]
    rw [InjectiveResolution.ι_f_zero, InjectiveResolution.ofShortExact_ι₀]
  have hD1 : (D.map (I.ι.f 0)).f 1 = (D.map S.f).f 1 :=
    congrArg (fun g : S.X₁ ⟶ I.cocomplex.X 0 => (D.map g).f 1) hι0
  have hBd0 : (B.d 0 1).f 0 t = (D.map S.f).f 1 δc := by
    dsimp only [B, HomologicalComplex₂.flip, D, I]
    exact ht
  have hb1 : b.f 1 δc = B.ιTotal (ComplexShape.up ℕ) 1 0 1 (Nat.add_zero 1)
      ((D.map S.f).f 1 δc) := by
    have h := congrArg (fun φ => φ δc) (hbq 1)
    rw [ConcreteCategory.comp_apply] at h
    have h1 := congrArg (fun φ => φ δc) hD1
    exact h.trans (congrArg (fun x =>
      B.ιTotal (ComplexShape.up ℕ) 1 0 1 (Nat.add_zero 1) x) h1)
  have hBvert : (B.X 0).d 0 1 t =
      (D.map R.ι₀).f 0 ((D.map S.g).f 0 t) := by
    dsimp only [B, HomologicalComplex₂.flip, I]
    rw [Functor.mapHomologicalComplex_obj_d]
    rw [InjectiveResolution.ofShortExact_cocomplex_d_zero_one hS R]
    have hmc : D.map (S.g ≫ R.ι₀) = D.map S.g ≫ D.map R.ι₀ :=
      Functor.map_comp D S.g R.ι₀
    calc
      ((D.map (S.g ≫ R.ι₀)).f 0) t
          = ((D.map S.g ≫ D.map R.ι₀).f 0) t := by rw [hmc]
      _ = ((D.map R.ι₀).f 0) ((D.map S.g).f 0 t) := by
            rw [HomologicalComplex.comp_f]
            rfl
  have hPi : (Limits.Pi.lift fun t' : Fin 1 → ι =>
        (HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
            (I.cocomplex.X 1) |>.map
          (WithTerminal.starTerminal.from
            (∏ᶜ (WithTerminal.incl.obj ∘ U ∘ t'))).op) =
      TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
        WithTerminal.starTerminal
        ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
          (I.cocomplex.X 1)) := by
    apply Limits.Pi.hom_ext
    intro t'
    rw [Limits.Pi.lift_comp_π]
    exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π
      (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal
      ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
        (I.cocomplex.X 1)) t').symm
  have ha1 : a.f 1 uΓ = B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)
      ((D.map R.ι₀).f 0 ((D.map S.g).f 0 t)) := by
    have h := congrArg (fun φ => φ uΓ) (haq 1)
    rw [hPi] at h
    have hkey' : TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
        WithTerminal.starTerminal
        ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
          (I.cocomplex.X 1)) uΓ =
        (D.map R.ι₀).f 0 ((D.map S.g).f 0 t) := by
      simpa [ext, U'] using hkey
    have h' : (TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
        WithTerminal.starTerminal
        ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
          (I.cocomplex.X 1)) ≫
        B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)) uΓ =
        B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)
          ((D.map R.ι₀).f 0 ((D.map S.g).f 0 t)) := by
      rw [show (TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
          WithTerminal.starTerminal
          ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
            (I.cocomplex.X 1)) ≫
        B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)) uΓ =
        B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)
          (TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
            WithTerminal.starTerminal
            ((HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj
              (I.cocomplex.X 1)) uΓ) from rfl]
      rw [hkey']
    exact h.trans h'
  have hboundary :
      Tot.d 0 1 (B.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) t) =
      b.f 1 δc + a.f 1 uΓ := by
    have hform := total_d_ιTotal_zero_zero B t
    calc
      Tot.d 0 1 (B.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) t)
          = B.ιTotal (ComplexShape.up ℕ) 1 0 1 (Nat.add_zero 1) ((B.d 0 1).f 0 t) +
            B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1) ((B.X 0).d 0 1 t) := hform
      _ = B.ιTotal (ComplexShape.up ℕ) 1 0 1 (Nat.add_zero 1) ((D.map S.f).f 1 δc) +
            B.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1)
              ((D.map R.ι₀).f 0 ((D.map S.g).f 0 t)) := by rw [hBd0, hBvert]
      _ = b.f 1 δc + a.f 1 uΓ := by rw [← hb1, ← ha1]
  -- the two cycle classes sum to zero
  have hz_a : Tot.d 1 2 (a.f 1 uΓ) = 0 :=
    total_d_apply_eq_zero_of_cycle B SΓ a uΓ huΓ
  have hmap : (homologyMap b 1) z =
      cochainCycleClass Tot 1 (b.f 1 δc)
        (map_cycle_condition (D.obj S.X₁) Tot b 1 δc hδ) := by
    have hzc : z = cochainCycleClass
        ((cechComplexFunctor U').obj (HodgeAtoms.siteCechPresheaf.obj S.X₁)) 1 δc hδ := by
      rw [hzdef]
      have hsec := sectionDifferenceCechClass_apply (P.withTerminal S.X₁) U' s
      rw [hsec]
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
      rw [AddCommGrpCat.comp_apply]
      rw [← cochainCycleClass_eq_homologyπ]
    rw [hzc]
    exact (cochainCycleClass_map (D.obj S.X₁) Tot b 1 δc hδ).symm
  have hsum :
      cochainCycleClass Tot 1 (b.f 1 δc)
        (map_cycle_condition (D.obj S.X₁) Tot b 1 δc hδ) +
      cochainCycleClass Tot 1 (a.f 1 uΓ) hz_a = 0 := by
    exact cochainCycleClass_add_eq_zero_of_eq_d (K := Tot)
      (z₁ := b.f 1 δc) (z₂ := a.f 1 uΓ)
      (map_cycle_condition (D.obj S.X₁) Tot b 1 δc hδ) hz_a
      (B.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) t) hboundary
  let cS : SΓ.homology 1 := cochainCycleClass SΓ 1 uΓ huΓ
  have hmap_a : (homologyMap a 1) cS =
      cochainCycleClass Tot 1 (a.f 1 uΓ) hz_a := by
    dsimp only [cS]
    rw [← cochainCycleClass_map SΓ Tot a 1 uΓ huΓ]
  have hsec_eq : hsec + cS = 0 := by
    have hf := congrArg (fun x => (asIso (homologyMap a 1)).inv x) hsum
    rw [map_add, map_zero] at hf
    have hf1 : (asIso (homologyMap a 1)).inv
        (cochainCycleClass Tot 1 (b.f 1 δc)
          (map_cycle_condition (D.obj S.X₁) Tot b 1 δc hδ)) = hsec := by
      dsimp only [hsec]
      rw [hmap]
    have hf2 : (asIso (homologyMap a 1)).inv
        (cochainCycleClass Tot 1 (a.f 1 uΓ) hz_a) = cS := by
      rw [← hmap_a]
      exact (asIso (homologyMap a 1)).hom_inv_id_apply cS
    rw [hf1, hf2] at hf
    exact hf
  have hsec_neg : hsec = - cS := eq_neg_of_add_eq_zero_left hsec_eq
  -- evaluate the comparison iso on the cycle class
  let gHom := (HodgeAtoms.siteGlobalSectionsHomologyIso (J := J) I.cocomplex 1).hom
  have hcycle := HodgeAtoms.PseudoTorsor.siteGlobalSectionsHomologyIso_cycle_apply
    (J := J) (F := S.X₁) (I := I) (n := 1) (u := uΓ) (hu := huΓ)
    (φ := φ) (hφ := hφ) (hφu := hφu)
  -- identify the Ext class via `q` and the extension class
  have hR : (show S.X₃ ⟶ I.cocomplex.X 1 from R.ι₀) ≫ I.cocomplex.d 1 2 = 0 := by
    dsimp only [I]
    rw [InjectiveResolution.ofShortExact_cocomplex_d_succ_succ hS R 0 1]
    exact InjectiveResolution.ι₀_comp_d R
  have hmk : I.extMk φ 2 rfl hφ =
      (Abelian.Ext.mk₀ φq).comp
        (InjectiveResolution.extMk I (n := 1)
          (show S.X₃ ⟶ I.cocomplex.X 1 from R.ι₀) 2 rfl hR) (zero_add 1) :=
    (InjectiveResolution.mk₀_comp_extMk I (n := 1)
      (f := (show S.X₃ ⟶ I.cocomplex.X 1 from R.ι₀)) (m := 2)
      (hm := rfl) (hf := hR) (g := φq)).symm
  have hR0 : InjectiveResolution.extMk I (n := 1)
      (show S.X₃ ⟶ I.cocomplex.X 1 from R.ι₀) 2 rfl hR = - hS.extClass :=
    ofShortExact_extMk_ι₀_eq_neg_extClass hS R
  have hq_eq : (hZeroEquivGamma S.X₃).symm qΓ = Abelian.Ext.mk₀ φq := by
    apply (hZeroEquivGamma S.X₃).injective
    rw [AddEquiv.apply_symm_apply]
    symm
    exact (hZeroEquivGamma_mk₀ S.X₃ φq).trans hinner
  have hδ_eq : Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ) =
      - I.extMk φ 2 rfl hφ := by
    rw [hq_eq]
    change (Abelian.Ext.mk₀ φq).comp hS.extClass (zero_add 1) =
      - I.extMk φ 2 rfl hφ
    rw [hmk, hR0]
    simp [Abelian.Ext.comp_neg]
  -- combine
  have hEhsec : I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) 1 (gHom hsec) =
      - I.extMk φ 2 rfl hφ := by
    have hg : gHom hsec = - gHom cS := by
      rw [hsec_neg]
      exact gHom.hom.map_neg cS
    rw [hg]
    rw [map_neg]
    rw [show I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) 1 (gHom cS) =
        I.extMk φ 2 rfl hφ from hcycle]
  rw [hcmpe]
  change I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) 1 (gHom hsec) =
    Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ)
  rw [hEhsec, hδ_eq]

end HodgeAtoms.PseudoTorsor
