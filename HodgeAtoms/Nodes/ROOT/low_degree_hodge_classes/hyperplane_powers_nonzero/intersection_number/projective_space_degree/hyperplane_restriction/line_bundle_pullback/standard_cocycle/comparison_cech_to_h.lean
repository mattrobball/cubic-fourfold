module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.api
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.total_boundary
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.connecting_representative
import Oka.Topology.Sheaves.Cohomology.CechInjective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

namespace HodgeAtoms

/-- In degree one, the Čech-to-sheaf comparison agrees with Oka's class of a Čech cocycle:
if `z` is a Mathlib Čech 1-cycle of an abelian sheaf `F` whose pair components are the
restrictions of an Oka Čech 1-cocycle `u`, then
`cechToSheafCohomologyComparison` sends the class of `z` to `TopCat.Sheaf.cechToH` of `u`. -/
theorem cechToSheafCohomologyComparison_one_eq_cechToH
    (X : TopCat.{0}) (A : Type) (W : A → TopologicalSpace.Opens X)
    (hW : TopologicalSpace.IsOpenCover W)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (u : TopCat.Presheaf.CechCochain W F.obj 1)
    (hu : TopCat.Presheaf.cechD W F.obj 1 u = 0)
    (z : (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
        ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).cycles 1 :
          Type))
    (hz : ∀ p : Fin 2 → A,
      AddCommGrpCat.Hom.hom
          (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
            ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).iCycles 1 ≫
            Pi.π _ p) z =
        F.obj.map (homOfLE (show (∏ᶜ fun a => W (p a)) ≤ TopCat.Presheaf.cechOpen W p from
          le_iInf fun a => leOfHom (Pi.π _ a))).op (u p)) :
    cechToSheafCohomologyComparison X A W hW F 1
        ((((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
          ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).homologyπ
            1).hom z) =
      TopCat.Sheaf.cechToH hW F u hu := by
  classical
  let J := Opens.grothendieckTopology X
  let R : InjectiveResolution F := injectiveResolution F
  let S : ShortComplex X.AbSheaf :=
    ShortComplex.mk R.ι₀ (cokernel.π R.ι₀) (cokernel.condition R.ι₀)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel R.ι₀) }
  have : Injective (R.cocomplex.X 0) := R.injective 0
  obtain ⟨t, s, hts⟩ := TopCat.Sheaf.exists_isCechLift (S := S) hW
    (TopCat.Presheaf.isCechAcyclic_of_injective_sheaf W (R.cocomplex.X 0) 0) hu
  have hδ : TopCat.Sheaf.cechToH hW F u hu = TopCat.Sheaf.H.δSections hS s :=
    TopCat.Sheaf.cechToH_eq hW hS hu hts
  let v : S.X₃ ⟶ R.cocomplex.X 1 :=
    cokernel.desc R.ι₀ (-R.cocomplex.d 0 1)
      (by rw [Preadditive.comp_neg, R.ι₀_comp_d, neg_zero])
  have hv : S.g ≫ v = -R.cocomplex.d 0 1 := cokernel.π_desc _ _ _
  obtain ⟨⟨η, hη, hcomp⟩, -⟩ := Classical.choose_spec
    (mathlib_sheaf_h_derived_sections (Opens.grothendieckTopology X)
      CategoryTheory.Limits.isTerminalTop)
  obtain ⟨c, hc_i, hc⟩ := sheafConnecting_cokernel_representative R hS v hv _ η hη hcomp s
  -- Products of the Čech complex: extensionality.
  have pi_ext : ∀ {n : ℕ} {Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}}
      (a b : ToType (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj Q).X n)),
      (∀ σ : Fin (n + 1) → A,
        ConcreteCategory.hom
          (Pi.π (fun σ : Fin (n + 1) → A => Q.obj (op (∏ᶜ fun j => W (σ j)))) σ) a =
        ConcreteCategory.hom
          (Pi.π (fun σ : Fin (n + 1) → A => Q.obj (op (∏ᶜ fun j => W (σ j)))) σ) b) → a = b := by
    intro n Q a b h
    apply (Concrete.productEquiv
      (fun σ : Fin (n + 1) → A => Q.obj (op (∏ᶜ fun j => W (σ j))))).injective
    funext σ
    exact (Concrete.productEquiv_apply_apply _ a σ).trans
      ((h σ).trans (Concrete.productEquiv_apply_apply _ b σ).symm)
  have hle : ∀ {n : ℕ} (σ : Fin (n + 1) → A),
      (∏ᶜ fun j => W (σ j)) ≤ TopCat.Presheaf.cechOpen W σ :=
    fun σ => le_iInf fun a => leOfHom (Pi.π _ a)
  -- The Mathlib 0-cochain of the lift.
  let P0 := (sheafToPresheaf J AddCommGrpCat.{0}).obj (R.cocomplex.X 0)
  let t' : ToType (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj P0).X 0) :=
    (Concrete.productEquiv
      (fun σ : Fin 1 → A => P0.obj (op (∏ᶜ fun j => W (σ j))))).symm
      (fun σ => P0.map (homOfLE (hle σ)).op (t σ))
  have ht'π : ∀ σ : Fin 1 → A,
      ConcreteCategory.hom
        (Pi.π (fun σ : Fin 1 → A => P0.obj (op (∏ᶜ fun j => W (σ j)))) σ) t' =
      P0.map (homOfLE (hle σ)).op (t σ) := fun σ =>
    Concrete.productEquiv_symm_apply_π _ _ σ
  -- The Čech differential of `t'` is the image of `z`.
  have hL : ∀ p : Fin 2 → A,
      ConcreteCategory.hom
        (Pi.π (fun σ : Fin 2 → A => P0.obj (op (∏ᶜ fun j => W (σ j)))) p)
        (ConcreteCategory.hom
          (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj P0).d 0 1) t') =
      P0.map (homOfLE (hle p)).op (TopCat.Presheaf.cechD W P0 0 t p) := by
    intro p
    erw [← ConcreteCategory.comp_apply,
      TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π W P0 0 p]
    erw [AddCommGrpCat.sum_apply]
    rw [TopCat.Presheaf.cechD_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_zsmul]
    have hzs : ∀ (k : ℤ) {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (x : ToType M),
        ConcreteCategory.hom (k • f) x = k • ConcreteCategory.hom f x := fun k M N f x => rfl
    erw [hzs]
    congr 1
    erw [ConcreteCategory.comp_apply, ht'π, ← ConcreteCategory.comp_apply, ← P0.map_comp,
      ← ConcreteCategory.comp_apply, ← P0.map_comp]
    congr 2
  have hR : ∀ p : Fin 2 → A,
      ConcreteCategory.hom
        (Pi.π (fun σ : Fin 2 → A => P0.obj (op (∏ᶜ fun j => W (σ j)))) p)
        (ConcreteCategory.hom
          (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).map
            ((sheafToPresheaf J AddCommGrpCat.{0}).map R.ι₀)).f 1)
          (ConcreteCategory.hom
            (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
              ((sheafToPresheaf J AddCommGrpCat.{0}).obj F)).iCycles 1) z)) =
      P0.map (homOfLE (hle p)).op (ConcreteCategory.hom (R.ι₀.hom.app _) (u p)) := by
    intro p
    erw [← ConcreteCategory.comp_apply, TauCeti.CategoryTheory.cechComplexFunctor_map_f_π,
      ConcreteCategory.comp_apply]
    erw [← ConcreteCategory.comp_apply _ (Pi.π _ p), hz p]
    erw [← ConcreteCategory.comp_apply, R.ι₀.hom.naturality, ConcreteCategory.comp_apply]
  have ht : ConcreteCategory.hom
      (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
          ((sheafToPresheaf J AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).d 0 1) t' =
      ConcreteCategory.hom
        (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).map
          ((sheafToPresheaf J AddCommGrpCat.{0}).map R.ι₀)).f 1)
        (ConcreteCategory.hom
          (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).obj
            ((sheafToPresheaf J AddCommGrpCat.{0}).obj F)).iCycles 1) z) := by
    apply pi_ext
    intro p
    rw [hL p, hR p]
    exact congrArg _ (congrFun hts.1 p)
  -- The global cycle `v(s)` of the natural-number-indexed global-sections complex.
  let ΓN := (((sheafSections J AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj R.cocomplex
  let vs : ToType (ΓN.X 1) := ConcreteCategory.hom (v.hom.app (op ⊤)) s
  have hvd : v ≫ R.cocomplex.d 1 2 = 0 := by
    have : Epi S.g := hS.epi_g
    refine (cancel_epi S.g).1 ?_
    rw [← Category.assoc, hv, Preadditive.neg_comp, HomologicalComplex.d_comp_d, neg_zero,
      comp_zero]
  have hvs : ConcreteCategory.hom (ΓN.d 1 2) vs = 0 := by
    calc ConcreteCategory.hom (ΓN.d 1 2) vs =
        ConcreteCategory.hom ((v ≫ R.cocomplex.d 1 2).hom.app (op ⊤)) s := rfl
      _ = 0 := by rw [hvd]; rfl
  let _ : HasForget₂ AddCommGrpCat.{0} Ab.{0} := ⟨𝟭 AddCommGrpCat.{0}, rfl⟩
  have : (forget₂ AddCommGrpCat.{0} Ab.{0}).Additive := by
    show (𝟭 AddCommGrpCat.{0}).Additive
    infer_instance
  have : (forget₂ AddCommGrpCat.{0} Ab.{0}).PreservesHomology := by
    show (𝟭 AddCommGrpCat.{0}).PreservesHomology
    constructor <;> infer_instance
  have hj : (ComplexShape.up ℕ).next 1 = 2 := ComplexShape.next_eq' _ rfl
  let y := ΓN.cyclesMk vs 2 hj hvs
  have hy_i : ConcreteCategory.hom (ΓN.iCycles 1) y = vs := ΓN.i_cyclesMk vs 2 hj hvs
  have hy : ConcreteCategory.hom
        (Pi.lift (fun σ : Fin 1 → A =>
          ((sheafToPresheaf J AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => W (σ j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom (ΓN.iCycles 1) y) =
      -ConcreteCategory.hom
        (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).map
          ((sheafToPresheaf J AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 0) t' := by
    rw [hy_i]
    apply pi_ext
    intro σ
    let P1 := (sheafToPresheaf J AddCommGrpCat.{0}).obj (R.cocomplex.X 1)
    have hRHS : ConcreteCategory.hom
        (Pi.π (fun σ' : Fin 1 → A => P1.obj (op (∏ᶜ fun j => W (σ' j)))) σ)
        (ConcreteCategory.hom
          (((cechComplexFunctor (C := Opens X) (A := AddCommGrpCat.{0}) W).map
            ((sheafToPresheaf J AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 0) t') =
        ConcreteCategory.hom ((R.cocomplex.d 0 1).hom.app _)
          (ConcreteCategory.hom (P0.map (homOfLE (hle σ)).op) (t σ)) := by
      erw [← ConcreteCategory.comp_apply,
        TauCeti.CategoryTheory.cechComplexFunctor_map_f_π, ConcreteCategory.comp_apply, ht'π σ]
      rfl
    erw [map_neg, hRHS, ← ConcreteCategory.comp_apply, CategoryTheory.Limits.Pi.lift_comp_π]
    have h2 := congrFun hts.2 σ
    rw [TopCat.Presheaf.cechAugment_apply] at h2
    change ConcreteCategory.hom (S.g.hom.app _) (t σ) = _ at h2
    let Q := S.X₃.obj
    calc ConcreteCategory.hom (((sheafToPresheaf J AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => W (σ j)) ≤ ⊤ from le_top)).op) vs
        = ConcreteCategory.hom (v.hom.app _)
            (ConcreteCategory.hom (Q.map
              (homOfLE (show (∏ᶜ fun j : Fin 1 => W (σ j)) ≤ ⊤ from le_top)).op) s) := by
          simp only [vs]
          erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← v.hom.naturality]
      _ = ConcreteCategory.hom (v.hom.app _)
            (ConcreteCategory.hom (Q.map (homOfLE (hle σ)).op)
              (ConcreteCategory.hom (Q.map (homOfLE
                (TopCat.Presheaf.cechOpen_le W (fun _ => le_top) σ)).op) s)) := by
          rw [← ConcreteCategory.comp_apply (Q.map _) (Q.map _), ← Q.map_comp]
          rfl
      _ = ConcreteCategory.hom (v.hom.app _)
            (ConcreteCategory.hom (Q.map (homOfLE (hle σ)).op)
              (ConcreteCategory.hom (S.g.hom.app _) (t σ))) := by
          rw [h2]
      _ = ConcreteCategory.hom ((S.g ≫ v).hom.app _)
            (ConcreteCategory.hom (P0.map (homOfLE (hle σ)).op) (t σ)) := by
          erw [← ConcreteCategory.comp_apply (S.g.hom.app _) (Q.map _), ← S.g.hom.naturality,
            ConcreteCategory.comp_apply]
      _ = -ConcreteCategory.hom ((R.cocomplex.d 0 1).hom.app _)
            (ConcreteCategory.hom (P0.map (homOfLE (hle σ)).op) (t σ)) := by
          rw [hv]
          rfl
  -- Assembly.
  have hTB := cech_total_boundary_comparison X A W R z t' ht y hy
  erw [cechToSheafCohomologyComparison_eq_of_restrictionAugmentation X A W hW F 1 _ _ hTB]
  have hg := cechToSheafCohomologyComparison_globalSections_homology_iso_hom_homologyπ X R 1 y c
    (by erw [hy_i]; exact hc_i)
  erw [hg]
  rw [hδ]
  refine Eq.trans ?_ (AddEquiv.symm_apply_apply (Classical.choose
    (mathlib_sheaf_h_derived_sections (Opens.grothendieckTopology X)
      CategoryTheory.Limits.isTerminalTop) F R 1) (TopCat.Sheaf.H.δSections hS s))
  erw [hc]
  rfl

end HodgeAtoms
