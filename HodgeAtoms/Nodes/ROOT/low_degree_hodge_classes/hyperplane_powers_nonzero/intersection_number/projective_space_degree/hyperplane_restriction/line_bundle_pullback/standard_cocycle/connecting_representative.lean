module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexSingle
public import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections_public.mathlib_sheaf_h_derived_sections
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.ext_mk_comp_ext_class
import TauCeti.CategoryTheory.Abelian.Injective.Horseshoe
import StacksCore.CategoryTheory.Limits.Shapes.BinaryBiproducts
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.ext_zero_via_resolution
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Ext identity for the connecting class of the cokernel sequence `S = (F → I⁰ → Q)`:
the connecting class of a global section `s` of `Q` is the `extMk` class in `I` of the
cocycle `φ ≫ v`, where `φ` is a morphism from the constant integer sheaf representing
`equiv₀⁻¹ s` and `v` descends `-d_I` along the cokernel projection. Proved by the
horseshoe chase: the twist cocycle differs from `φ ≫ v` by the coboundary descending
`𝟙 - e` for the horseshoe extension `e`. -/
theorem sheafConnecting_cokernel_extMk {X : TopCat.{0}} {F : X.AbSheaf}
    (I : InjectiveResolution F) :
    let S : ShortComplex X.AbSheaf :=
      ShortComplex.mk I.ι₀ (Limits.cokernel.π I.ι₀) (Limits.cokernel.condition I.ι₀)
    ∀ (hS : S.ShortExact) (v : S.X₃ ⟶ I.cocomplex.X 1),
      S.g ≫ v = -I.cocomplex.d 0 1 →
      ∀ s : S.X₃.obj.obj (op ⊤),
      ∃ (φ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of (ULift ℤ))) ⟶ S.X₃)
        (c1 : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of (ULift ℤ))) ⟶ I.cocomplex.X 1)
        (hc : c1 ≫ I.cocomplex.d 1 2 = 0),
        (TopCat.Sheaf.H.equiv₀ S.X₃).symm s = Abelian.Ext.mk₀ φ ∧ c1 = φ ≫ v ∧
        TopCat.Sheaf.H.δSections hS s = I.extMk c1 2 rfl hc := by
  intro S hS v hv s
  classical
  let Z : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ))
  obtain ⟨φs, hφs⟩ := (Abelian.Ext.mk₀_bijective Z S.X₃).2
    ((TopCat.Sheaf.H.equiv₀ S.X₃).symm s)
  let R3 : InjectiveResolution S.X₃ := injectiveResolution S.X₃
  let fI : I.Hom (I.horseshoe R3 hS) S.f :=
    ⟨I.horseshoeInl R3 hS, by
      have h0 := congrArg (fun φ => φ.f (0 : ℕ)) (I.ι_comp_horseshoeInl R3 hS)
      simpa only [HomologicalComplex.comp_f] using h0⟩
  let gI : (I.horseshoe R3 hS).Hom R3 S.g :=
    ⟨I.horseshoeSnd R3 hS, by
      have h0 := congrArg (fun φ => φ.f (0 : ℕ)) (I.horseshoeι_comp_horseshoeSnd R3 hS)
      simpa only [HomologicalComplex.comp_f] using h0⟩
  have hwI : fI.hom ≫ gI.hom = 0 := I.horseshoeInl_comp_horseshoeSnd R3 hS
  let c3 : Z ⟶ R3.cocomplex.X 0 := φs ≫ R3.ι₀
  have hc3 : c3 ≫ R3.cocomplex.d 0 1 = 0 := by
    simp [c3, R3.ι₀_comp_d]
  have hExt0 : R3.extMk c3 1 rfl hc3 = Abelian.Ext.mk₀ φs :=
    extZero_via_resolution R3 φs
  have hequiv : (TopCat.Sheaf.H.equiv₀ S.X₃).symm s = R3.extMk c3 1 rfl hc3 := by
    rw [hExt0, hφs]
  let c2 : Z ⟶ (I.horseshoe R3 hS).cocomplex.X 0 := Limits.biprod.lift 0 c3
  have hc2 : c2 ≫ gI.hom.f 0 = c3 := by
    simp [c2, gI]
  have : Epi S.g := hS.epi_g
  let u : S.X₃ ⟶ I.cocomplex.X 1 := R3.ι₀ ≫ I.horseshoeTwist R3 hS 0
  have huπ : S.g ≫ u = -(I.horseshoeExtension hS ≫ I.cocomplex.d 0 1) := by
    rw [← Category.assoc]
    exact I.comp_horseshoeTwist_zero R3 hS
  let β : S.X₃ ⟶ I.cocomplex.X 0 :=
    Limits.cokernel.desc I.ι₀ (𝟙 (I.cocomplex.X 0) - I.horseshoeExtension hS) (by
      have he : I.ι₀ ≫ I.horseshoeExtension hS = I.ι₀ := I.comp_horseshoeExtension hS
      simp [Preadditive.comp_sub, he])
  have hβπ : S.g ≫ β = 𝟙 (I.cocomplex.X 0) - I.horseshoeExtension hS :=
    Limits.cokernel.π_desc I.ι₀ _ _
  have hβd : β ≫ I.cocomplex.d 0 1 = u - v := by
    refine (cancel_epi S.g).1 ?_
    rw [← Category.assoc, hβπ, Preadditive.sub_comp, Preadditive.comp_sub, huπ, hv,
      Category.id_comp]
    abel
  let c1' : Z ⟶ I.cocomplex.X 1 := φs ≫ u
  let c1 : Z ⟶ I.cocomplex.X 1 := φs ≫ v
  have hc1'coc : c1' ≫ I.cocomplex.d 1 2 = 0 := by
    have hud : u ≫ I.cocomplex.d 1 2 = 0 := by
      have h : S.g ≫ (u ≫ I.cocomplex.d 1 2) = S.g ≫ 0 := by
        rw [← Category.assoc, huπ]
        simp [Preadditive.neg_comp, Category.assoc]
      exact (cancel_epi S.g).1 h
    simp [c1', hud]
  have hc1coc : c1 ≫ I.cocomplex.d 1 2 = 0 := by
    have hvd : v ≫ I.cocomplex.d 1 2 = 0 := by
      have h : S.g ≫ (v ≫ I.cocomplex.d 1 2) = S.g ≫ 0 := by
        rw [← Category.assoc, hv]
        simp
      exact (cancel_epi S.g).1 h
    simp [c1, hvd]
  have hc1 : c1' ≫ fI.hom.f 1 = c2 ≫ (I.horseshoe R3 hS).cocomplex.d 0 1 := by
    have hfst : c1' = c2 ≫ (Limits.biprod.fst ≫ I.cocomplex.d 0 1 +
        Limits.biprod.snd ≫ I.horseshoeTwist R3 hS 0) := by
      simp [c1', c2, u, c3]
    have hsnd : (0 : Z ⟶ R3.cocomplex.X 1) =
        c2 ≫ (Limits.biprod.snd ≫ R3.cocomplex.d 0 1) := by
      simp [c2, hc3]
    rw [I.horseshoeCocomplex_d R3 hS 0, Stacks.CategoryTheory.Limits.biprod.comp_lift, ← hfst, ← hsnd]
    simp only [fI, InjectiveResolution.horseshoeInl_f]
    apply Limits.biprod.hom_ext <;> simp
  have hsum : c1' = c1 + (φs ≫ β) ≫ I.cocomplex.d 0 1 := by
    rw [Category.assoc, hβd]
    simp [c1, c1', Preadditive.comp_sub]
  let cob : Z ⟶ I.cocomplex.X 1 := (φs ≫ β) ≫ I.cocomplex.d 0 1
  have hcob : cob ≫ I.cocomplex.d 1 2 = 0 := by
    simp [cob]
  have hzero : I.extMk cob 2 rfl hcob = 0 :=
    (I.extMk_eq_zero_iff _ 2 rfl _ 0 rfl).2 ⟨φs ≫ β, rfl⟩
  have hcobadd : (c1 + cob) ≫ I.cocomplex.d 1 2 = 0 := by
    have hcc : c1 + cob = c1' := hsum.symm
    rw [hcc]
    exact hc1'coc
  have hadd : I.extMk c1' 2 rfl hc1'coc = I.extMk c1 2 rfl hc1coc := by
    calc I.extMk c1' 2 rfl hc1'coc = I.extMk (c1 + cob) 2 rfl hcobadd := by
          congr 1
      _ = I.extMk c1 2 rfl hc1coc + I.extMk cob 2 rfl hcob :=
          (I.add_extMk c1 cob 2 rfl hc1coc hcob).symm
      _ = I.extMk c1 2 rfl hc1coc := by rw [hzero, add_zero]
  have hchase := extMk_comp_extClass_of_chase hS 0 I (I.horseshoe R3 hS) R3 fI gI hwI c3 hc3 c2 hc2 c1' hc1
    hc1'coc
  have hδ : TopCat.Sheaf.H.δSections hS s = I.extMk c1 2 rfl hc1coc := by
    rw [TopCat.Sheaf.H.δSections_apply, hequiv, TopCat.Sheaf.H.δ_apply]
    exact hchase.trans hadd
  exact ⟨φs, c1, hc1coc, hφs.symm, rfl, hδ⟩


/-- Connecting representative for the cokernel sequence of an injective resolution:
for `S = (F → I⁰ → Q)` with `Q` the cokernel of the augmentation and `v : Q → I¹`
descending `-d_I` (so `π ≫ v = -d_I⁰¹`, the sign forced by
`InjectiveResolution.extClass_comp_extMk` at `n = 0`, `m = 1`), the comparison from
`mathlib_sheaf_h_derived_sections` sends the connecting class
`TopCat.Sheaf.H.δSections hS s` of a global section `s` of `Q` to the homology class
of the transported global section `v(s)` in the global-sections complex of `I`. -/
theorem sheafConnecting_cokernel_representative {X : TopCat.{0}} {F : X.AbSheaf}
    (I : InjectiveResolution F) :
    let S : ShortComplex X.AbSheaf :=
      ShortComplex.mk I.ι₀ (Limits.cokernel.π I.ι₀) (Limits.cokernel.condition I.ι₀)
    ∀ (hS : S.ShortExact) (v : S.X₃ ⟶ I.cocomplex.X 1),
      S.g ≫ v = -I.cocomplex.d 0 1 →
      ∀ (comp : ∀ (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
          (R : InjectiveResolution G) (j : ℕ),
          Sheaf.H.{0} G j ≃+
            ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (op (⊤ : TopologicalSpace.Opens X))).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ))),
        ∀ (η : preadditiveCoyoneda.obj (op ((constantSheaf (Opens.grothendieckTopology X)
              AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ)))) ≅
            (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (op (⊤ : TopologicalSpace.Opens X))),
        (∀ (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
          (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of (ULift ℤ)) ⟶ G),
          η.hom.app G φ =
            ConcreteCategory.hom
              ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0}
                Limits.isTerminalTop).homEquiv
                  (AddCommGrpCat.of (ULift ℤ)) G φ) (ULift.up 1)) →
        (∀ (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
          (R : InjectiveResolution G) (j : ℕ),
          comp G R j =
            R.extAddEquivCohomologyClass.trans
              ((CochainComplex.HomComplex.homologyAddEquiv
                ((CochainComplex.singleFunctor _ 0).obj
                  ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
                    (AddCommGrpCat.of (ULift ℤ)))) R.cochainComplex (j : ℤ)).symm.trans
                ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                    (j : ℤ)).mapIso
                  ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
                      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
                        (AddCommGrpCat.of (ULift ℤ))) R.cochainComplex) ≪≫
                    (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
                      R.cochainComplex)).addCommGroupIsoToAddEquiv)) →
        ∀ s : S.X₃.obj.obj (op ⊤),
        ∃ c : ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (op (⊤ : TopologicalSpace.Opens X))).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj I.cochainComplex).cycles (1 : ℤ),
          ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (op (⊤ : TopologicalSpace.Opens X))).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj I.cochainComplex).iCycles (1 : ℤ) c =
            ConcreteCategory.hom
              ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
                (op (⊤ : TopologicalSpace.Opens X))).map
                  (I.cochainComplexXIso (1 : ℤ) 1 rfl).inv))
                (ConcreteCategory.hom (v.hom.app (op ⊤)) s) ∧
          comp F I 1 (TopCat.Sheaf.H.δSections hS s) =
            ConcreteCategory.hom
              (((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
                (op (⊤ : TopologicalSpace.Opens X))).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj I.cochainComplex).homologyπ (1 : ℤ)) c := by
  intro S hS v hv comp η hηeval hcomp s
  obtain ⟨φs, c1, hc1coc, hequivφ, rfl, hδ⟩ :=
    sheafConnecting_cokernel_extMk I hS v hv s
  classical
  let Z : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ))
  let ΓI : CochainComplex AddCommGrpCat.{0} ℤ :=
    (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (op (⊤ : TopologicalSpace.Opens X))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex
  -- Evaluation of the representing morphism at the terminal open gives `s`.
  have hevalφ : ConcreteCategory.hom
        ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0}
          Limits.isTerminalTop).homEquiv (AddCommGrpCat.of (ULift ℤ)) S.X₃ φs) (ULift.up 1)
      = s := by
    have h1 : (TopCat.Sheaf.H.equiv₀ S.X₃) (Abelian.Ext.mk₀ φs) = s := by
      have h := AddEquiv.apply_symm_apply (TopCat.Sheaf.H.equiv₀ S.X₃) s
      rwa [hequivφ] at h
    rw [TopCat.Sheaf.H.equiv₀_apply, Abelian.Ext.addEquiv₀_mk₀,
      AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq] at h1
    exact h1
  -- The Hom-complex cocycle representing `extMk (φs ≫ v)`.
  let coc : CochainComplex.HomComplex.Cocycle
      ((CochainComplex.singleFunctor _ 0).obj Z) I.cochainComplex (1 : ℤ) :=
    CochainComplex.HomComplex.Cocycle.fromSingleMk
      ((φs ≫ v) ≫ (I.cochainComplexXIso (1 : ℤ) 1 rfl).inv) (zero_add _) 2 (by lia) (by
        rw [I.cochainComplex_d (1 : ℤ) (2 : ℤ) 1 2 rfl (by lia)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
        rw [← Category.assoc, ← Category.assoc, hc1coc]
        simp)
  have step1 : I.extAddEquivCohomologyClass (I.extMk (φs ≫ v) 2 rfl hc1coc)
      = CochainComplex.HomComplex.CohomologyClass.mk coc := by
    rw [I.extAddEquivCohomologyClass_apply, I.extEquivCohomologyClass_extMk]
    rfl
  -- The corresponding cycle in the Hom complex.
  let w0 : (CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
      I.cochainComplex).cycles (1 : ℤ) :=
    ConcreteCategory.hom
      ((CochainComplex.HomComplex.leftHomologyData _ _ (1 : ℤ)).cyclesIso.inv) coc
  have hw0π : CochainComplex.HomComplex.homologyAddEquiv _ _ (1 : ℤ)
        ((CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
          I.cochainComplex).homologyπ (1 : ℤ) w0)
      = CochainComplex.HomComplex.CohomologyClass.mk coc := by
    have h1 := ConcreteCategory.congr_hom
      ((CochainComplex.HomComplex.leftHomologyData _ _ (1 : ℤ)).homologyπ_comp_homologyIso_hom) w0
    simp only [ConcreteCategory.comp_apply, w0, Iso.inv_hom_id_apply] at h1
    exact h1
  have hw0i : (CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
        I.cochainComplex).iCycles (1 : ℤ) w0 = coc.val := by
    have h2 : ConcreteCategory.hom
          ((CochainComplex.HomComplex.leftHomologyData _ _ (1 : ℤ)).cyclesIso.hom ≫
            (CochainComplex.HomComplex.leftHomologyData _ _ (1 : ℤ)).i) w0
        = ConcreteCategory.hom
          ((CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
            I.cochainComplex).iCycles (1 : ℤ)) w0 := by
      rw [(CochainComplex.HomComplex.leftHomologyData _ _ (1 : ℤ)).cyclesIso_hom_comp_i]
      rfl
    simp only [ConcreteCategory.comp_apply, w0, Iso.inv_hom_id_apply] at h2
    exact h2.symm
  have hsymm : (CochainComplex.HomComplex.homologyAddEquiv _ _ (1 : ℤ)).symm
        (CochainComplex.HomComplex.CohomologyClass.mk coc)
      = (CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
          I.cochainComplex).homologyπ (1 : ℤ) w0 := by
    rw [AddEquiv.symm_apply_eq]
    exact hw0π.symm
  -- The comparison isomorphism of complexes in the `comp` formula.
  let φiso : CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj Z)
        I.cochainComplex ≅ ΓI :=
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda Z I.cochainComplex) ≪≫
      (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app I.cochainComplex
  refine ⟨ConcreteCategory.hom (HomologicalComplex.cyclesMap φiso.hom (1 : ℤ)) w0, ?_, ?_⟩
  · -- Underlying element: `φiso` sends `coc` first to `φs ≫ v` transported, then by `η` to
    -- the evaluation at `1`, which is `v(s)` transported along the term isomorphism.
    have hi : ΓI.iCycles (1 : ℤ)
          (ConcreteCategory.hom (HomologicalComplex.cyclesMap φiso.hom (1 : ℤ)) w0)
        = ConcreteCategory.hom (φiso.hom.f (1 : ℤ)) coc.val := by
      rw [← hw0i]
      simp
    rw [hi]
    simp only [φiso, HomologicalComplex.comp_f, Iso.trans_hom, ConcreteCategory.comp_apply,
      show ((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
          I.cochainComplex).hom.f (1 : ℤ)
        = η.hom.app (I.cochainComplex.X (1 : ℤ)) from rfl]
    simp only [coc, HomologicalComplex.Hom.isoOfComponents_hom_f,
      CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda,
      CochainComplex.HomComplex.Cocycle.fromSingleMk_coe]
    change ConcreteCategory.hom (η.hom.app (I.cochainComplex.X (1 : ℤ)))
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (1 : ℤ)))
          (CochainComplex.HomComplex.Cochain.fromSingleMk
            ((φs ≫ v) ≫ (I.cochainComplexXIso (1 : ℤ) 1 rfl).inv) (zero_add (1 : ℤ)))) = _
    rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk, hηeval]
    simp only [Adjunction.homEquiv_naturality_right, ConcreteCategory.comp_apply]
    congr 1
    congr 1
  · rw [hδ, hcomp F I 1]
    simp only [AddEquiv.trans_apply, step1, hsymm]
    exact HomologicalComplex.addCommGrpCat_homologyMap_homologyπ_apply _ (1 : ℤ) φiso.hom w0


end HodgeAtoms
