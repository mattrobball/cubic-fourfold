module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions.injective_horseshoe_step.injective_horseshoe_of
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism_public.rightDerivedConnectingMorphism
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.NoetherianSpace
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.ext_mk_comp_ext_class
import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v w

namespace HodgeAtoms

/-- The comparison witness sends the Ext class of a cocycle to the homology class of the
corresponding section of the sections complex. -/
theorem compW_extMk_cyclesMk
    (X : TopCat.{u})
    (compW : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (R : InjectiveResolution F) (j : ℕ),
        Sheaf.H F j ≃+
          ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)))
    (η : preadditiveCoyoneda.obj (Opposite.op
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) ≅
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (Opposite.op (⊤ : Opens X)))
    (hcompW : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (R : InjectiveResolution F) (j : ℕ),
        compW F R j =
          R.extAddEquivCohomologyClass.trans
            ((CochainComplex.HomComplex.homologyAddEquiv
              ((CochainComplex.singleFunctor
                (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
                ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                  (AddCommGrpCat.of (ULift.{u} ℤ))))
              R.cochainComplex (j : ℤ)).symm.trans
              ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                  (j : ℤ)).mapIso
                ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
                  ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                    (AddCommGrpCat.of (ULift.{u} ℤ))) R.cochainComplex) ≪≫
                  (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
                    R.cochainComplex)).addCommGroupIsoToAddEquiv))
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (R : InjectiveResolution F) (j : ℕ)
    (c : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ R.cocomplex.X j)
    (hc : c ≫ R.cocomplex.d j (j + 1) = 0) :
    ∃ z : ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj R.cochainComplex).cycles (j : ℤ),
      ConcreteCategory.hom
          (((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex).iCycles (j : ℤ)) z =
        η.hom.app (R.cochainComplex.X (j : ℤ))
          (c ≫ (R.cochainComplexXIso (j : ℤ) j rfl).inv) ∧
      compW F R j (R.extMk c (j + 1) rfl hc) =
        ConcreteCategory.hom
          (((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex).homologyπ (j : ℤ)) z := by
  classical
  let n : ℤ := j
  let Zsh : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let K := (CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj Zsh
  let HC := CochainComplex.HomComplex K R.cochainComplex
  let D := CochainComplex.HomComplex.leftHomologyData K R.cochainComplex n
  let SecK := (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj R.cochainComplex
  let Φ : HC ⟶ SecK :=
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda Zsh
      R.cochainComplex).hom ≫
      ((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app R.cochainComplex).hom
  let coc : CochainComplex.HomComplex.Cocycle K R.cochainComplex n :=
    CochainComplex.HomComplex.Cocycle.fromSingleMk
      (c ≫ (R.cochainComplexXIso (j : ℤ) j rfl).inv) (zero_add (j : ℤ)) (↑(j + 1 : ℕ))
      (by omega)
      (by
        simp only [R.cochainComplex_d (j : ℤ) (↑(j + 1 : ℕ)) j (j + 1) rfl rfl,
          Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc, Limits.zero_comp])
  let w := ConcreteCategory.hom D.cyclesIso.inv coc
  let z := ConcreteCategory.hom (HomologicalComplex.cyclesMap Φ n) w
  have hcoc_rfl : R.extEquivCohomologyClass (R.extMk c (j + 1) rfl hc) =
      CochainComplex.HomComplex.CohomologyClass.mk coc := by
    simpa only [coc] using
      InjectiveResolution.extEquivCohomologyClass_extMk R c (j + 1) rfl hc
  have hB1 : (CochainComplex.HomComplex.homologyAddEquiv K R.cochainComplex n).symm
      (CochainComplex.HomComplex.CohomologyClass.mk coc) =
      ConcreteCategory.hom (HomologicalComplex.homologyπ HC n) w := by
    rw [CochainComplex.HomComplex.homologyAddEquiv, Iso.addCommGroupIsoToAddEquiv_symm_apply,
      HomologicalComplex.homologyπ]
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
        (c ≫ (R.cochainComplexXIso n j rfl).inv) := by
    have hcocval : coc.1 =
        CochainComplex.HomComplex.Cochain.fromSingleMk
          (c ≫ (R.cochainComplexXIso (j : ℤ) j rfl).inv) (zero_add (j : ℤ)) := by
      rfl
    have hηf : ((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
          R.cochainComplex).hom.f n =
        η.hom.app (R.cochainComplex.X n) :=
      CategoryTheory.NatIso.mapHomologicalComplex_hom_app_f η _ _ _
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hcocval, hηf]
    congr 1
    simp only [CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda,
      HomologicalComplex.Hom.isoOfComponents_hom_f]
    exact CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk _ _
  have hmap : ConcreteCategory.hom (HomologicalComplex.iCycles SecK n) z =
      ConcreteCategory.hom (Φ.f n)
        (ConcreteCategory.hom (HomologicalComplex.iCycles HC n) w) := by
    simpa only [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Φ n) w
  have hsec : ConcreteCategory.hom (HomologicalComplex.iCycles SecK n) z =
      η.hom.app (R.cochainComplex.X n)
        (c ≫ (R.cochainComplexXIso n j rfl).inv) :=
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
  rw [hcompW F R j, AddEquiv.trans_apply, AddEquiv.trans_apply,
    InjectiveResolution.extAddEquivCohomologyClass_apply, hcoc_rfl,
    Iso.addCommGroupIsoToAddEquiv_apply, Functor.mapIso_hom, Iso.trans_hom,
    HomologicalComplex.homologyFunctor_map]
  exact hclass

/-- The comparison witness intertwines the Ext connecting morphism with the connecting
morphism of the sections complex, by the cocycle chase. -/
private theorem compW_δ_apply_chase
    (X : TopCat.{u})
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact) (q : ℕ)
    (I₂ : InjectiveResolution S.X₂)
    (fI : (injectiveResolution S.X₁).Hom I₂ S.f)
    (gI : I₂.Hom (injectiveResolution S.X₃) S.g)
    (wI : fI.hom ≫ gI.hom = 0)
    (compW : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (R : InjectiveResolution F) (j : ℕ),
        Sheaf.H F j ≃+
          ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (Opposite.op (⊤ : Opens X))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)))
    (η : preadditiveCoyoneda.obj (Opposite.op
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) ≅
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (Opposite.op (⊤ : Opens X)))
    (hcompW : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (R : InjectiveResolution F) (j : ℕ),
        compW F R j =
          R.extAddEquivCohomologyClass.trans
            ((CochainComplex.HomComplex.homologyAddEquiv
              ((CochainComplex.singleFunctor
                (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
                ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                  (AddCommGrpCat.of (ULift.{u} ℤ))))
              R.cochainComplex (j : ℤ)).symm.trans
              ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                  (j : ℤ)).mapIso
                ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
                  ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
                    (AddCommGrpCat.of (ULift.{u} ℤ))) R.cochainComplex) ≪≫
                  (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
                    R.cochainComplex)).addCommGroupIsoToAddEquiv))
    (hCore : ∀ (c₃ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (injectiveResolution S.X₃).cocomplex.X q)
        (hc₃ : c₃ ≫ (injectiveResolution S.X₃).cocomplex.d q (q + 1) = 0)
        (c₂ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ I₂.cocomplex.X q) (hc₂ : c₂ ≫ gI.hom.f q = c₃)
        (c₁ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (injectiveResolution S.X₁).cocomplex.X (q + 1))
        (hc₁ : c₁ ≫ fI.hom.f (q + 1) = c₂ ≫ I₂.cocomplex.d q (q + 1))
        (hc₁coc : c₁ ≫ (injectiveResolution S.X₁).cocomplex.d (q + 1) (q + 1 + 1) = 0),
        ((injectiveResolution S.X₃).extMk c₃ (q + 1) rfl hc₃).comp hS.extClass rfl =
          (injectiveResolution S.X₁).extMk c₁ (q + 1 + 1) rfl hc₁coc)
    (hexEpi : ∀ (n : ℕ) (c₃ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (injectiveResolution S.X₃).cocomplex.X n),
        ∃ c₂ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ I₂.cocomplex.X n, c₂ ≫ gI.hom.f n = c₃)
    (hexExact : ∀ (n : ℕ) (c₂ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ I₂.cocomplex.X n),
        c₂ ≫ gI.hom.f n = 0 →
        ∃ c₁ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (injectiveResolution S.X₁).cocomplex.X n, c₁ ≫ fI.hom.f n = c₂)
    (hexMono : ∀ (n : ℕ) {c₁ c₁' : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (injectiveResolution S.X₁).cocomplex.X n},
        c₁ ≫ fI.hom.f n = c₁' ≫ fI.hom.f n → c₁ = c₁')
    (hwSec : (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom' ≫ (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom' = 0)
    (hSec : (ShortComplex.mk ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom') ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom') hwSec).ShortExact) :
    ∀ x : Sheaf.H S.X₃ q,
      compW S.X₁ (injectiveResolution S.X₁) (q + 1)
          (Sheaf.H.δ hS q (q + 1) rfl x) =
        hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ)
          (show (ComplexShape.up ℤ).Rel (q : ℤ) ((q + 1 : ℕ) : ℤ) from by
            show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ); omega)
          (compW S.X₃ (injectiveResolution S.X₃) q x) := by
  classical
  let J := Opens.grothendieckTopology X
  let Zsh : Sheaf J AddCommGrpCat.{u} :=
    (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let R₁ : InjectiveResolution S.X₁ := injectiveResolution S.X₁
  let R₂ : InjectiveResolution S.X₂ := I₂
  let R₃ : InjectiveResolution S.X₃ := injectiveResolution S.X₃
  let SecF := (sheafSections J AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))
  let SecSES : ShortComplex (HomologicalComplex AddCommGrpCat (ComplexShape.up ℤ)) :=
    ShortComplex.mk ((SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom')
      ((SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom') hwSec
  have hrel : (ComplexShape.up ℤ).Rel (q : ℤ) ((q + 1 : ℕ) : ℤ) := by
    show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ)
    omega
  letI : HasForget₂ AddCommGrpCat.{u} Ab.{u} := ⟨𝟭 _, rfl⟩
  haveI : (forget₂ AddCommGrpCat.{u} Ab.{u}).Additive :=
    inferInstanceAs ((𝟭 AddCommGrpCat.{u}).Additive)
  haveI : (forget₂ AddCommGrpCat.{u} Ab.{u}).PreservesHomology :=
    inferInstanceAs ((𝟭 AddCommGrpCat.{u}).PreservesHomology)
  intro x
  obtain ⟨c₃, hc₃, hx⟩ := R₃.extMk_surjective x (q + 1) rfl
  obtain ⟨c₂, hc₂⟩ := hexEpi q c₃
  have hb₂ : (c₂ ≫ R₂.cocomplex.d q (q + 1)) ≫ gI.hom.f (q + 1) = 0 := by
    calc (c₂ ≫ R₂.cocomplex.d q (q + 1)) ≫ gI.hom.f (q + 1) =
        c₂ ≫ gI.hom.f q ≫ R₃.cocomplex.d q (q + 1) := by
          rw [Category.assoc, gI.hom.comm, ← Category.assoc]
      _ = c₃ ≫ R₃.cocomplex.d q (q + 1) := by
          rw [← Category.assoc c₂ (gI.hom.f q) (R₃.cocomplex.d q (q + 1)), hc₂]
      _ = 0 := hc₃
  obtain ⟨c₁, hc₁⟩ := hexExact (q + 1) (c₂ ≫ R₂.cocomplex.d q (q + 1)) hb₂
  have hc₁coc : c₁ ≫ R₁.cocomplex.d (q + 1) (q + 1 + 1) = 0 := by
    have h0 : (c₁ ≫ R₁.cocomplex.d (q + 1) (q + 1 + 1)) ≫
          fI.hom.f (q + 1 + 1) =
        (0 : Zsh ⟶ R₁.cocomplex.X (q + 1 + 1)) ≫ fI.hom.f (q + 1 + 1) := by
      simp only [Limits.zero_comp]
      calc (c₁ ≫ R₁.cocomplex.d (q + 1) (q + 1 + 1)) ≫
            fI.hom.f (q + 1 + 1) =
          c₁ ≫ fI.hom.f (q + 1) ≫ R₂.cocomplex.d (q + 1) (q + 1 + 1) := by
            rw [Category.assoc, fI.hom.comm, ← Category.assoc]
        _ = (c₂ ≫ R₂.cocomplex.d q (q + 1)) ≫
              R₂.cocomplex.d (q + 1) (q + 1 + 1) := by
            rw [← Category.assoc c₁ (fI.hom.f (q + 1))
              (R₂.cocomplex.d (q + 1) (q + 1 + 1)), hc₁]
        _ = 0 := by
            rw [Category.assoc, HomologicalComplex.d_comp_d, Limits.comp_zero]
    exact hexMono (q + 1 + 1) h0
  have hδx : Sheaf.H.δ hS q (q + 1) rfl x =
      R₁.extMk c₁ (q + 1 + 1) rfl hc₁coc := by
    have h1 : Sheaf.H.δ hS q (q + 1) rfl x = x.comp hS.extClass rfl := by
      simp [Sheaf.H.δ]
    rw [h1, ← hx]
    exact hCore c₃ hc₃ c₂ hc₂ c₁ hc₁ hc₁coc
  -- Sections in the sections complex obtained from the chase cocycles.
  let c₃Z : Zsh ⟶ R₃.cochainComplex.X (q : ℤ) :=
    c₃ ≫ (R₃.cochainComplexXIso (q : ℤ) q rfl).inv
  let c₂Z : Zsh ⟶ R₂.cochainComplex.X (q : ℤ) :=
    c₂ ≫ (R₂.cochainComplexXIso (q : ℤ) q rfl).inv
  let c₁Z : Zsh ⟶ R₁.cochainComplex.X ((q + 1 : ℕ) : ℤ) :=
    c₁ ≫ (R₁.cochainComplexXIso ((q + 1 : ℕ) : ℤ) (q + 1) rfl).inv
  have hηnat : ∀ {F G : Sheaf J AddCommGrpCat.{u}} (t : F ⟶ G) (c : Zsh ⟶ F),
      η.hom.app G (c ≫ t) =
        ConcreteCategory.hom (SecF.map t) (η.hom.app F c) :=
    fun t c => ConcreteCategory.congr_hom (η.hom.naturality t) c
  have hc₃Z : c₃Z ≫ R₃.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ) = 0 := by
    have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    show (c₃ ≫ (R₃.cochainComplexXIso (q : ℤ) q rfl).inv) ≫
        R₃.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ) = 0
    rw [hcast, R₃.cochainComplex_d (q : ℤ) ((q : ℤ) + 1) q (q + 1) rfl (by lia),
      Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc₃, Limits.zero_comp]
  have hc₁Zcoc : c₁Z ≫ R₁.cochainComplex.d ((q + 1 : ℕ) : ℤ)
      ((q + 1 + 1 : ℕ) : ℤ) = 0 := by
    have hcast : ((q + 1 + 1 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    show (c₁ ≫ (R₁.cochainComplexXIso ((q + 1 : ℕ) : ℤ) (q + 1) rfl).inv) ≫
        R₁.cochainComplex.d ((q + 1 : ℕ) : ℤ) ((q + 1 + 1 : ℕ) : ℤ) = 0
    rw [hcast, R₁.cochainComplex_d ((q + 1 : ℕ) : ℤ) (((q + 1 : ℕ) : ℤ) + 1)
      (q + 1) (q + 1 + 1) rfl (by lia),
      Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc₁coc, Limits.zero_comp]
  have hc₂Z : c₂Z ≫ gI.hom'.f (q : ℤ) = c₃Z := by
    show (c₂ ≫ (R₂.cochainComplexXIso (q : ℤ) q rfl).inv) ≫ gI.hom'.f (q : ℤ) =
      c₃ ≫ (R₃.cochainComplexXIso (q : ℤ) q rfl).inv
    rw [gI.hom'_f (q : ℤ) q rfl, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hc₂]
  have hc₁Z : c₁Z ≫ fI.hom'.f ((q + 1 : ℕ) : ℤ) =
      c₂Z ≫ R₂.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ) := by
    show (c₁ ≫ (R₁.cochainComplexXIso ((q + 1 : ℕ) : ℤ) (q + 1) rfl).inv) ≫
        fI.hom'.f ((q + 1 : ℕ) : ℤ) =
      (c₂ ≫ (R₂.cochainComplexXIso (q : ℤ) q rfl).inv) ≫
        R₂.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ)
    rw [fI.hom'_f ((q + 1 : ℕ) : ℤ) (q + 1) rfl,
      R₂.cochainComplex_d (q : ℤ) ((q + 1 : ℕ) : ℤ) q (q + 1) rfl rfl,
      Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hc₁]
  let s₃ := η.hom.app (R₃.cochainComplex.X (q : ℤ)) c₃Z
  let s₂ := η.hom.app (R₂.cochainComplex.X (q : ℤ)) c₂Z
  let s₁ := η.hom.app (R₁.cochainComplex.X ((q + 1 : ℕ) : ℤ)) c₁Z
  have hs₃ : ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
      (SecSES.X₃.d (q : ℤ) ((q + 1 : ℕ) : ℤ))) s₃ = 0 := by
    show ConcreteCategory.hom (SecF.map (R₃.cochainComplex.d (q : ℤ)
      ((q + 1 : ℕ) : ℤ))) s₃ = 0
    rw [← hηnat, hc₃Z]
    exact map_zero _
  have hs₁ : ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
      (SecSES.X₁.d ((q + 1 : ℕ) : ℤ) ((q + 1 + 1 : ℕ) : ℤ))) s₁ = 0 := by
    show ConcreteCategory.hom (SecF.map (R₁.cochainComplex.d ((q + 1 : ℕ) : ℤ)
      ((q + 1 + 1 : ℕ) : ℤ))) s₁ = 0
    rw [← hηnat, hc₁Zcoc]
    exact map_zero _
  have hs₂ : ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
      (SecSES.g.f (q : ℤ))) s₂ = s₃ := by
    show ConcreteCategory.hom (SecF.map (gI.hom'.f (q : ℤ))) s₂ = s₃
    rw [← hηnat, hc₂Z]
  have hs₁cond : ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
      (SecSES.f.f ((q + 1 : ℕ) : ℤ))) s₁ =
    ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
      (SecSES.X₂.d (q : ℤ) ((q + 1 : ℕ) : ℤ))) s₂ := by
    show ConcreteCategory.hom (SecF.map (fI.hom'.f ((q + 1 : ℕ) : ℤ))) s₁ =
      ConcreteCategory.hom (SecF.map (R₂.cochainComplex.d (q : ℤ)
        ((q + 1 : ℕ) : ℤ))) s₂
    rw [← hηnat, ← hηnat, hc₁Z]
  have hclass₃ : compW S.X₃ (injectiveResolution S.X₃) q x =
      ConcreteCategory.hom (SecSES.X₃.homologyπ (q : ℤ))
        (SecSES.X₃.cyclesMk s₃ ((q + 1 : ℕ) : ℤ) ((ComplexShape.up ℤ).next_eq' hrel)
          hs₃) := by
    rw [← hx]
    obtain ⟨z, hz1, hz2⟩ := compW_extMk_cyclesMk X compW η hcompW S.X₃
      (injectiveResolution S.X₃) q c₃ hc₃
    rw [hz2]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective (SecSES.X₃.iCycles (q : ℤ))).1 inferInstance
    rw [hz1]
    exact (SecSES.X₃.i_cyclesMk s₃ ((q + 1 : ℕ) : ℤ)
      ((ComplexShape.up ℤ).next_eq' hrel) hs₃).symm
  have hclass₁ : compW S.X₁ (injectiveResolution S.X₁) (q + 1)
        (Sheaf.H.δ hS q (q + 1) rfl x) =
      ConcreteCategory.hom (SecSES.X₁.homologyπ ((q + 1 : ℕ) : ℤ))
        (SecSES.X₁.cyclesMk s₁ ((q + 1 + 1 : ℕ) : ℤ)
          ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel
            ((q + 1 : ℕ) : ℤ) ((q + 1 + 1 : ℕ) : ℤ) from by
              show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 1 + 1 : ℕ) : ℤ); push_cast; ring))
          hs₁) := by
    rw [hδx]
    obtain ⟨z, hz1, hz2⟩ := compW_extMk_cyclesMk X compW η hcompW S.X₁
      (injectiveResolution S.X₁) (q + 1) c₁ hc₁coc
    rw [hz2]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective
      (SecSES.X₁.iCycles ((q + 1 : ℕ) : ℤ))).1 inferInstance
    rw [hz1]
    exact (SecSES.X₁.i_cyclesMk s₁ ((q + 1 + 1 : ℕ) : ℤ)
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel
        ((q + 1 : ℕ) : ℤ) ((q + 1 + 1 : ℕ) : ℤ) from by
          show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 1 + 1 : ℕ) : ℤ); push_cast; ring))
      hs₁).symm
  rw [hclass₁, hclass₃]
  exact (hSec.δ_apply (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel s₃ hs₃ s₂ hs₂ s₁ hs₁cond
    ((q + 1 + 1 : ℕ) : ℤ)
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel
      ((q + 1 : ℕ) : ℤ) ((q + 1 + 1 : ℕ) : ℤ) from by
        show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 1 + 1 : ℕ) : ℤ); push_cast; ring))).symm

/-- For one chosen compatible injective-resolution sequence, the Ext comparison carries the
sheaf-cohomology boundary to the boundary of the termwise global-sections complex. -/
private theorem sheafCohomologyComparisonComponents_connecting_compatibleBoundary
    (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact) (q : ℕ)
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (fI : I₁.Hom I₂ S.f) (gI : I₂.Hom I₃ S.g)
    (wI : fI.hom ≫ gI.hom = 0)
    (hT : ((ShortComplex.mk fI.hom gI.hom wI).map
      ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ))).ShortExact)
    (hI₁ : I₁ = injectiveResolution S.X₁)
    (hI₃ : I₃ = injectiveResolution S.X₃) :
    AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (sheafCohomologyComparisonComponents X (q + 1) S.X₁).hom =
      (sheafCohomologyComparisonComponents X q S.X₃).hom ≫
        (I₃.isoRightDerivedObj (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) q).hom ≫
        hT.δ q (q + 1) rfl ≫
        (I₁.isoRightDerivedObj (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (q + 1)).inv := by
  classical
  subst hI₁
  subst hI₃
  let J := Opens.grothendieckTopology X
  let Γf := Sheaf.Γ J AddCommGrpCat.{u}
  letI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  letI : Abelian (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : Γf.Additive := instΓ
  letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
  obtain ⟨compW, ⟨η, hηapp, hcompW⟩, hcompEq⟩ :=
    sheafCohomologyComparisonComponents_eq X
  let Zsh : Sheaf J AddCommGrpCat.{u} :=
    (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let R₁ : InjectiveResolution S.X₁ := injectiveResolution S.X₁
  let R₂ : InjectiveResolution S.X₂ := I₂
  let R₃ : InjectiveResolution S.X₃ := injectiveResolution S.X₃
  have hrel : (ComplexShape.up ℤ).Rel (q : ℤ) ((q + 1 : ℕ) : ℤ) := by
    show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ)
    omega
  -- The signed Ext boundary calculation: postcomposition with the extension class of `S`
  -- is represented, in the canonical resolution of `S.X₁`, by the lift-cocycle chase.
  have hCore : ∀ (c₃ : Zsh ⟶ R₃.cocomplex.X q)
      (hc₃ : c₃ ≫ R₃.cocomplex.d q (q + 1) = 0)
      (c₂ : Zsh ⟶ R₂.cocomplex.X q) (hc₂ : c₂ ≫ gI.hom.f q = c₃)
      (c₁ : Zsh ⟶ R₁.cocomplex.X (q + 1))
      (hc₁ : c₁ ≫ fI.hom.f (q + 1) = c₂ ≫ R₂.cocomplex.d q (q + 1))
      (hc₁coc : c₁ ≫ R₁.cocomplex.d (q + 1) (q + 1 + 1) = 0),
      (R₃.extMk c₃ (q + 1) rfl hc₃).comp hS.extClass rfl =
        R₁.extMk c₁ (q + 1 + 1) rfl hc₁coc :=
    fun c₃ hc₃ c₂ hc₂ c₁ hc₁ hc₁coc =>
      extMk_comp_extClass_of_chase hS q R₁ R₂ R₃ fI gI wI c₃ hc₃ c₂ hc₂ c₁ hc₁ hc₁coc
  -- Transport of Hom(Zsh, -) through the Γ isomorphism `αIso`.
  let γNat : Γf ≅ (sheafSections J AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X)) :=
    Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} Limits.isTerminalTop
  let αIso : preadditiveCoyoneda.obj (Opposite.op Zsh) ≅ Γf := η ≪≫ γNat.symm
  have hαnat : ∀ {F G : Sheaf J AddCommGrpCat.{u}} (t : F ⟶ G) (c : Zsh ⟶ F),
      ConcreteCategory.hom (αIso.hom.app G) (c ≫ t) =
        ConcreteCategory.hom (Γf.map t) (ConcreteCategory.hom (αIso.hom.app F) c) := by
    intro F G t c
    have happ := ConcreteCategory.congr_hom (αIso.hom.naturality t) c
    exact happ
  have hαinv : ∀ (F : Sheaf J AddCommGrpCat.{u}) (y : Γf.obj F),
      ConcreteCategory.hom (αIso.hom.app F)
          (ConcreteCategory.hom (αIso.inv.app F) y) = y := by
    intro F y
    have happ := ConcreteCategory.congr_hom
      (NatTrans.congr_app αIso.inv_hom_id F) y
    exact happ
  have hαinj : ∀ (F : Sheaf J AddCommGrpCat.{u}) {c₁ c₂ : Zsh ⟶ F},
      ConcreteCategory.hom (αIso.hom.app F) c₁ =
        ConcreteCategory.hom (αIso.hom.app F) c₂ → c₁ = c₂ := by
    intro F c₁ c₂ h
    haveI : IsIso (αIso.hom.app F) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance h
  -- Degreewise exactness after Γ, from `hT`.
  let T := (ShortComplex.mk fI.hom gI.hom wI).map
    (Γf.mapHomologicalComplex (ComplexShape.up ℕ))
  have hΓexact : ∀ n : ℕ,
      Function.Exact (ConcreteCategory.hom (Γf.map (fI.hom.f n)))
        (ConcreteCategory.hom (Γf.map (gI.hom.f n))) := by
    intro n
    have hdeg : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).ShortExact :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT n
    have hfId : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).f =
        Γf.map (fI.hom.f n) := by simp [T]
    have hgId : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).g =
        Γf.map (gI.hom.f n) := by simp [T]
    have h := (ShortComplex.ab_exact_iff_function_exact _).1 hdeg.exact
    rwa [hfId, hgId] at h
  have hΓmono : ∀ n : ℕ, Function.Injective (ConcreteCategory.hom (Γf.map (fI.hom.f n))) := by
    intro n
    have hdeg : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).ShortExact :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT n
    have hfId : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).f =
        Γf.map (fI.hom.f n) := by simp [T]
    have hmono : Mono (Γf.map (fI.hom.f n)) := hfId ▸ hdeg.mono_f
    exact (AddCommGrpCat.mono_iff_injective _).1 hmono
  have hΓepi : ∀ n : ℕ, Function.Surjective (ConcreteCategory.hom (Γf.map (gI.hom.f n))) := by
    intro n
    have hdeg : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).ShortExact :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT n
    have hgId : (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) n)).g =
        Γf.map (gI.hom.f n) := by simp [T]
    have hepi : Epi (Γf.map (gI.hom.f n)) := hgId ▸ hdeg.epi_g
    exact (AddCommGrpCat.epi_iff_surjective _).1 hepi
  have hexEpi : ∀ (n : ℕ) (c₃ : Zsh ⟶ R₃.cocomplex.X n),
      ∃ c₂ : Zsh ⟶ R₂.cocomplex.X n, c₂ ≫ gI.hom.f n = c₃ := by
    intro n c₃
    obtain ⟨y, hy⟩ := hΓepi n (ConcreteCategory.hom (αIso.hom.app _) c₃)
    refine ⟨ConcreteCategory.hom (αIso.inv.app _) y, ?_⟩
    apply hαinj
    calc ConcreteCategory.hom (αIso.hom.app _)
          (ConcreteCategory.hom (αIso.inv.app _) y ≫ gI.hom.f n)
        = ConcreteCategory.hom (Γf.map (gI.hom.f n))
            (ConcreteCategory.hom (αIso.hom.app _)
              (ConcreteCategory.hom (αIso.inv.app _) y)) := hαnat _ _
      _ = ConcreteCategory.hom (Γf.map (gI.hom.f n)) y := by rw [hαinv]
      _ = ConcreteCategory.hom (αIso.hom.app _) c₃ := hy
  have hexExact : ∀ (n : ℕ) (c₂ : Zsh ⟶ R₂.cocomplex.X n),
      c₂ ≫ gI.hom.f n = 0 → ∃ c₁ : Zsh ⟶ R₁.cocomplex.X n, c₁ ≫ fI.hom.f n = c₂ := by
    intro n c₂ hc₂
    have hker : ConcreteCategory.hom (Γf.map (gI.hom.f n))
        (ConcreteCategory.hom (αIso.hom.app _) c₂) = 0 := by
      calc ConcreteCategory.hom (Γf.map (gI.hom.f n))
            (ConcreteCategory.hom (αIso.hom.app _) c₂)
          = ConcreteCategory.hom (αIso.hom.app _) (c₂ ≫ gI.hom.f n) :=
            (hαnat _ _).symm
        _ = ConcreteCategory.hom (αIso.hom.app _) 0 :=
            congrArg (ConcreteCategory.hom (αIso.hom.app _)) hc₂
        _ = 0 := by simp
    obtain ⟨y, hy⟩ := (hΓexact n _).1 hker
    refine ⟨ConcreteCategory.hom (αIso.inv.app _) y, ?_⟩
    apply hαinj
    calc ConcreteCategory.hom (αIso.hom.app _)
          (ConcreteCategory.hom (αIso.inv.app _) y ≫ fI.hom.f n)
        = ConcreteCategory.hom (Γf.map (fI.hom.f n))
            (ConcreteCategory.hom (αIso.hom.app _)
              (ConcreteCategory.hom (αIso.inv.app _) y)) := hαnat _ _
      _ = ConcreteCategory.hom (Γf.map (fI.hom.f n)) y := by rw [hαinv]
      _ = ConcreteCategory.hom (αIso.hom.app _) c₂ := hy
  have hexMono : ∀ (n : ℕ) {c₁ c₁' : Zsh ⟶ R₁.cocomplex.X n},
      c₁ ≫ fI.hom.f n = c₁' ≫ fI.hom.f n → c₁ = c₁' := by
    intro n c₁ c₁' h
    apply hαinj (F := R₁.cocomplex.X n)
    apply hΓmono n
    calc ConcreteCategory.hom (Γf.map (fI.hom.f n))
          (ConcreteCategory.hom (αIso.hom.app _) c₁)
        = ConcreteCategory.hom (αIso.hom.app _) (c₁ ≫ fI.hom.f n) :=
          (hαnat _ _).symm
      _ = ConcreteCategory.hom (αIso.hom.app _) (c₁' ≫ fI.hom.f n) := by rw [h]
      _ = ConcreteCategory.hom (Γf.map (fI.hom.f n))
            (ConcreteCategory.hom (αIso.hom.app _) c₁') := hαnat _ _
  -- The sections complex over ℤ and its short exact sequence.
  let SecF := (sheafSections J AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens X))
  let eEmb := ComplexShape.embeddingUpNat
  have hwSec : (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom' ≫
      (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom' = 0 := by
    rw [← Functor.map_comp]
    have hcomp : fI.hom' ≫ gI.hom' =
        HomologicalComplex.extendMap (fI.hom ≫ gI.hom) eEmb := by
      simp only [InjectiveResolution.Hom.hom']
      exact (HomologicalComplex.extendMap_comp (e := eEmb) (φ := fI.hom)
        (φ' := gI.hom)).symm
    rw [hcomp, wI, HomologicalComplex.extendMap_zero]
    exact Functor.map_zero _ _ _
  let SecSES : ShortComplex (HomologicalComplex AddCommGrpCat (ComplexShape.up ℤ)) :=
    ShortComplex.mk ((SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom')
      ((SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom') hwSec
  let comp₁ : ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution S.X₁).cocomplex).extend
      ComplexShape.embeddingUpNat ≅ SecSES.X₁ :=
    (HomologicalComplex.mapExtendCanonicalIso Γf
      (injectiveResolution S.X₁).cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      ((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
        (injectiveResolution S.X₁).cochainComplex)
  let comp₂ : ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I₂.cocomplex).extend ComplexShape.embeddingUpNat ≅ SecSES.X₂ :=
    (HomologicalComplex.mapExtendCanonicalIso Γf
      I₂.cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      ((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
        I₂.cochainComplex)
  let comp₃ : ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution S.X₃).cocomplex).extend
      ComplexShape.embeddingUpNat ≅ SecSES.X₃ :=
    (HomologicalComplex.mapExtendCanonicalIso Γf
      (injectiveResolution S.X₃).cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      ((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
        (injectiveResolution S.X₃).cochainComplex)
  have hcanonφ := HomologicalComplex.mapExtendCanonicalIso_naturality Γf
    (injectiveResolution S.X₁).cocomplex ComplexShape.embeddingUpNat fI.hom
  have hcanonψ := HomologicalComplex.mapExtendCanonicalIso_naturality Γf
    I₂.cocomplex ComplexShape.embeddingUpNat gI.hom
  have hγφ := (NatIso.mapHomologicalComplex γNat
    (ComplexShape.up ℤ)).hom.naturality fI.hom'
  have hγψ := (NatIso.mapHomologicalComplex γNat
    (ComplexShape.up ℤ)).hom.naturality gI.hom'
  have keyφ : HomologicalComplex.extendMap
        ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
        ComplexShape.embeddingUpNat ≫ comp₂.hom =
      comp₁.hom ≫ (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map
        fI.hom' := by
    have h1 : HomologicalComplex.extendMap
          ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
          ComplexShape.embeddingUpNat ≫
          (HomologicalComplex.mapExtendCanonicalIso Γf
            I₂.cocomplex ComplexShape.embeddingUpNat).inv =
        (HomologicalComplex.mapExtendCanonicalIso Γf
          (injectiveResolution S.X₁).cocomplex
          ComplexShape.embeddingUpNat).inv ≫
          (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom' := by
      apply (cancel_mono
        (HomologicalComplex.mapExtendCanonicalIso Γf
          I₂.cocomplex ComplexShape.embeddingUpNat).hom).mp
      simp only [InjectiveResolution.Hom.hom'] at hcanonφ ⊢
      exact ((Category.assoc _ _ _).trans
        (by rw [Iso.inv_hom_id, Category.comp_id] :
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
            ComplexShape.embeddingUpNat ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              I₂.cocomplex ComplexShape.embeddingUpNat).hom =
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
            ComplexShape.embeddingUpNat)).trans
        ((by rw [Iso.inv_hom_id, Category.id_comp] :
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
            ComplexShape.embeddingUpNat =
          ((HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat).hom) ≫
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
            ComplexShape.embeddingUpNat).trans
        ((Category.assoc _ _ _).trans
        ((congrArg
          ((HomologicalComplex.mapExtendCanonicalIso Γf
            (injectiveResolution S.X₁).cocomplex
            ComplexShape.embeddingUpNat).inv ≫ ·) hcanonφ.symm).trans
        (Category.assoc _ _ _).symm)))
    calc HomologicalComplex.extendMap
          ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
          ComplexShape.embeddingUpNat ≫ comp₂.hom =
        HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
            ComplexShape.embeddingUpNat ≫
          (HomologicalComplex.mapExtendCanonicalIso Γf
            I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
          (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).hom.app
            I₂.cochainComplex := rfl
      _ = (HomologicalComplex.mapExtendCanonicalIso Γf
            (injectiveResolution S.X₁).cocomplex
            ComplexShape.embeddingUpNat).inv ≫
            (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map fI.hom' ≫
            (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).hom.app
              I₂.cochainComplex := by
          calc HomologicalComplex.extendMap
                ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map fI.hom)
                ComplexShape.embeddingUpNat ≫
                (HomologicalComplex.mapExtendCanonicalIso Γf
                  I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  I₂.cochainComplex =
              (HomologicalComplex.extendMap
                  ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map
                    fI.hom) ComplexShape.embeddingUpNat ≫
                (HomologicalComplex.mapExtendCanonicalIso Γf
                  I₂.cocomplex ComplexShape.embeddingUpNat).inv) ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  I₂.cochainComplex :=
              (Category.assoc _ _ _).symm
            _ = ((HomologicalComplex.mapExtendCanonicalIso Γf
                  (injectiveResolution S.X₁).cocomplex
                  ComplexShape.embeddingUpNat).inv ≫
                (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map
                  fI.hom') ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  I₂.cochainComplex :=
              congrArg (· ≫ (NatIso.mapHomologicalComplex γNat
                (ComplexShape.up ℤ)).hom.app I₂.cochainComplex) h1
            _ = (HomologicalComplex.mapExtendCanonicalIso Γf
                  (injectiveResolution S.X₁).cocomplex
                  ComplexShape.embeddingUpNat).inv ≫
                (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map
                  fI.hom' ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  I₂.cochainComplex :=
              Category.assoc _ _ _
      _ = comp₁.hom ≫ (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map
            fI.hom' := by
          exact (congrArg
            ((HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat).inv ≫ ·) hγφ).trans
            (Category.assoc _ _ _).symm
  have keyψ : HomologicalComplex.extendMap
        ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
        ComplexShape.embeddingUpNat ≫ comp₃.hom =
      comp₂.hom ≫ (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map
        gI.hom' := by
    have h1 : HomologicalComplex.extendMap
          ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
          ComplexShape.embeddingUpNat ≫
          (HomologicalComplex.mapExtendCanonicalIso Γf
            (injectiveResolution S.X₃).cocomplex
            ComplexShape.embeddingUpNat).inv =
        (HomologicalComplex.mapExtendCanonicalIso Γf
          I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
          (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom' := by
      apply (cancel_mono
        (HomologicalComplex.mapExtendCanonicalIso Γf
          (injectiveResolution S.X₃).cocomplex
          ComplexShape.embeddingUpNat).hom).mp
      simp only [InjectiveResolution.Hom.hom'] at hcanonψ ⊢
      exact ((Category.assoc _ _ _).trans
        (by rw [Iso.inv_hom_id, Category.comp_id] :
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
            ComplexShape.embeddingUpNat ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₃).cocomplex
              ComplexShape.embeddingUpNat).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₃).cocomplex
              ComplexShape.embeddingUpNat).hom =
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
            ComplexShape.embeddingUpNat)).trans
        ((by rw [Iso.inv_hom_id, Category.id_comp] :
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
            ComplexShape.embeddingUpNat =
          ((HomologicalComplex.mapExtendCanonicalIso Γf
              I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              I₂.cocomplex ComplexShape.embeddingUpNat).hom) ≫
          HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
            ComplexShape.embeddingUpNat).trans
        ((Category.assoc _ _ _).trans
        ((congrArg
          ((HomologicalComplex.mapExtendCanonicalIso Γf
            I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫ ·)
          hcanonψ.symm).trans
        (Category.assoc _ _ _).symm)))
    calc HomologicalComplex.extendMap
          ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
          ComplexShape.embeddingUpNat ≫ comp₃.hom =
        HomologicalComplex.extendMap
            ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
            ComplexShape.embeddingUpNat ≫
          (HomologicalComplex.mapExtendCanonicalIso Γf
            (injectiveResolution S.X₃).cocomplex
            ComplexShape.embeddingUpNat).inv ≫
          (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).hom.app
            (injectiveResolution S.X₃).cochainComplex := rfl
      _ = (HomologicalComplex.mapExtendCanonicalIso Γf
            I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
            (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map gI.hom' ≫
            (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).hom.app
              (injectiveResolution S.X₃).cochainComplex := by
          calc HomologicalComplex.extendMap
                ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map gI.hom)
                ComplexShape.embeddingUpNat ≫
                (HomologicalComplex.mapExtendCanonicalIso Γf
                  (injectiveResolution S.X₃).cocomplex
                  ComplexShape.embeddingUpNat).inv ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  (injectiveResolution S.X₃).cochainComplex =
              (HomologicalComplex.extendMap
                  ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map
                    gI.hom) ComplexShape.embeddingUpNat ≫
                (HomologicalComplex.mapExtendCanonicalIso Γf
                  (injectiveResolution S.X₃).cocomplex
                  ComplexShape.embeddingUpNat).inv) ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  (injectiveResolution S.X₃).cochainComplex :=
              (Category.assoc _ _ _).symm
            _ = ((HomologicalComplex.mapExtendCanonicalIso Γf
                  I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
                (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map
                  gI.hom') ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  (injectiveResolution S.X₃).cochainComplex :=
              congrArg (· ≫ (NatIso.mapHomologicalComplex γNat
                (ComplexShape.up ℤ)).hom.app
                (injectiveResolution S.X₃).cochainComplex) h1
            _ = (HomologicalComplex.mapExtendCanonicalIso Γf
                  I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫
                (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map
                  gI.hom' ≫
                (NatIso.mapHomologicalComplex γNat
                  (ComplexShape.up ℤ)).hom.app
                  (injectiveResolution S.X₃).cochainComplex :=
              Category.assoc _ _ _
      _ = comp₂.hom ≫ (SecF.mapHomologicalComplex (ComplexShape.up ℤ)).map
            gI.hom' := by
          exact (congrArg
            ((HomologicalComplex.mapExtendCanonicalIso Γf
              I₂.cocomplex ComplexShape.embeddingUpNat).inv ≫ ·) hγψ).trans
            (Category.assoc _ _ _).symm
  let SecIso : T.map (eEmb.extendFunctor AddCommGrpCat) ≅ SecSES :=
    ShortComplex.isoMk comp₁ comp₂ comp₃ keyφ.symm keyψ.symm
  have hSec : SecSES.ShortExact :=
    ShortComplex.shortExact_of_iso SecIso (hT.extend eEmb)
  -- Bridge components (abbreviations for the three isos in `hcompEq`).
  let B1₃ := (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
      (q : ℤ)).map
    (((NatIso.mapHomologicalComplex
        (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
          AddCommGrpCat Limits.isTerminalTop)
        (ComplexShape.up ℤ)).app (injectiveResolution S.X₃).cochainComplex).inv)
  let B2₃ := ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
      (q : ℤ)).mapIso
    (HomologicalComplex.mapExtendCanonicalIso
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (injectiveResolution S.X₃).cocomplex ComplexShape.embeddingUpNat)).hom
  let E₃ := ((((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
      (injectiveResolution S.X₃).cocomplex).extendHomologyIso (j := q)
    (j' := (q : ℤ)) ComplexShape.embeddingUpNat rfl).hom
  let B1₁ := (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
      ((q + 1 : ℕ) : ℤ)).map
    (((NatIso.mapHomologicalComplex
        (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
          AddCommGrpCat Limits.isTerminalTop)
        (ComplexShape.up ℤ)).app (injectiveResolution S.X₁).cochainComplex).inv)
  let B2₁ := ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
      ((q + 1 : ℕ) : ℤ)).mapIso
    (HomologicalComplex.mapExtendCanonicalIso
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (injectiveResolution S.X₁).cocomplex ComplexShape.embeddingUpNat)).hom
  let E₁ := ((((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
      (injectiveResolution S.X₁).cocomplex).extendHomologyIso (j := q + 1)
    (j' := ((q + 1 : ℕ) : ℤ)) ComplexShape.embeddingUpNat rfl).hom
  -- The bridge isos intertwine the two connecting morphisms.
  have hbridge : B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl =
      hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ (B1₁ ≫ B2₁ ≫ E₁) := by
    have hδext := hT.extend_δ_comp_extendHomologyIso_hom eEmb rfl rfl rfl hrel
    have hδnat := HomologicalComplex.HomologySequence.δ_naturality SecIso.hom
      (hT.extend eEmb) hSec (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel
    have hδnat' : (hT.extend eEmb).δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫
          HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) =
        HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
          hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel := hδnat
    have hB₁ : B1₁ ≫ B2₁ =
        HomologicalComplex.homologyMap comp₁.inv ((q + 1 : ℕ) : ℤ) := by
      show (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
            ((q + 1 : ℕ) : ℤ)).map
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₁).cochainComplex).inv) ≫
          ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((q + 1 : ℕ) : ℤ)).mapIso
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat)).hom =
        HomologicalComplex.homologyMap comp₁.inv ((q + 1 : ℕ) : ℤ)
      simp only [comp₁, Iso.trans_inv, Iso.symm_inv,
        HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyFunctor_map,
        Functor.mapIso_hom]
      show HomologicalComplex.homologyMap
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₁).cochainComplex).inv) ((q + 1 : ℕ) : ℤ) ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat).hom ((q + 1 : ℕ) : ℤ) =
        HomologicalComplex.homologyMap
          (((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₁).cochainComplex).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₁).cocomplex
              ComplexShape.embeddingUpNat).hom) ((q + 1 : ℕ) : ℤ)
      exact (HomologicalComplex.homologyMap_comp _ _ _).symm
    have hB₃ : B1₃ ≫ B2₃ =
        HomologicalComplex.homologyMap comp₃.inv (q : ℤ) := by
      show (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
            (q : ℤ)).map
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₃).cochainComplex).inv) ≫
          ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              (q : ℤ)).mapIso
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₃).cocomplex
              ComplexShape.embeddingUpNat)).hom =
        HomologicalComplex.homologyMap comp₃.inv (q : ℤ)
      simp only [comp₃, Iso.trans_inv, Iso.symm_inv,
        HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyFunctor_map,
        Functor.mapIso_hom]
      show HomologicalComplex.homologyMap
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₃).cochainComplex).inv) (q : ℤ) ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₃).cocomplex
              ComplexShape.embeddingUpNat).hom (q : ℤ) =
        HomologicalComplex.homologyMap
          (((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
              (injectiveResolution S.X₃).cochainComplex).inv ≫
            (HomologicalComplex.mapExtendCanonicalIso Γf
              (injectiveResolution S.X₃).cocomplex
              ComplexShape.embeddingUpNat).hom) (q : ℤ)
      exact (HomologicalComplex.homologyMap_comp _ _ _).symm
    have hB₁hom : HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) ≫
          (B1₁ ≫ B2₁) = 𝟙 _ := by
      rw [hB₁, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    have hB₃hom : HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
          (B1₃ ≫ B2₃) = 𝟙 _ := by
      rw [hB₃, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    have hB₁inv : B1₁ ≫ B2₁ ≫ HomologicalComplex.homologyMap comp₁.hom
          ((q + 1 : ℕ) : ℤ) = 𝟙 _ :=
      calc B1₁ ≫ B2₁ ≫ HomologicalComplex.homologyMap comp₁.hom
            ((q + 1 : ℕ) : ℤ) =
          (B1₁ ≫ B2₁) ≫ HomologicalComplex.homologyMap comp₁.hom
            ((q + 1 : ℕ) : ℤ) := (Category.assoc _ _ _).symm
        _ = HomologicalComplex.homologyMap comp₁.inv ((q + 1 : ℕ) : ℤ) ≫
              HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) := by
            rw [hB₁]
        _ = HomologicalComplex.homologyMap (comp₁.inv ≫ comp₁.hom)
              ((q + 1 : ℕ) : ℤ) :=
            (HomologicalComplex.homologyMap_comp ..).symm
        _ = 𝟙 _ := by
            rw [Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
    have key : (B1₃ ≫ B2₃) ≫ (hT.extend eEmb).δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel =
        hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ (B1₁ ≫ B2₁) := by
      apply (cancel_epi (HomologicalComplex.homologyMap comp₃.hom (q : ℤ))).mp
      apply (cancel_mono (HomologicalComplex.homologyMap comp₁.hom
        ((q + 1 : ℕ) : ℤ))).mp
      calc HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
            ((B1₃ ≫ B2₃) ≫ (hT.extend eEmb).δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel) ≫
            HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) =
          (hT.extend eEmb).δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫
            HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) := by
            rw [← Category.assoc, ← Category.assoc, hB₃hom, Category.id_comp]
        _ = HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
              hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel := hδnat'
        _ = HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
              (hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ (B1₁ ≫ B2₁)) ≫
              HomologicalComplex.homologyMap comp₁.hom ((q + 1 : ℕ) : ℤ) :=
            ((Category.comp_id _).symm.trans
              (congrArg ((HomologicalComplex.homologyMap comp₃.hom (q : ℤ) ≫
                hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel) ≫ ·) hB₁inv.symm)).trans
              (Category.assoc _ _ _)
    calc B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl =
        (B1₃ ≫ B2₃) ≫ (hT.extend eEmb).δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ E₁ :=
          (Category.assoc _ _ _).symm.trans
          ((congrArg ((B1₃ ≫ B2₃) ≫ ·) hδext.symm).trans (Category.assoc _ _ _).symm)
      _ = (hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ (B1₁ ≫ B2₁)) ≫ E₁ :=
          congrArg (· ≫ E₁) key
      _ = hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ (B1₁ ≫ B2₁ ≫ E₁) :=
          Category.assoc _ _ _
    
  -- The comparison intertwines the Ext connecting morphism with `δ` for `SecSES`.
  have hcompδ : ∀ x : Sheaf.H S.X₃ q,
      compW S.X₁ (injectiveResolution S.X₁) (q + 1)
          (Sheaf.H.δ hS q (q + 1) rfl x) =
        hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel
          (compW S.X₃ (injectiveResolution S.X₃) q x) :=
    compW_δ_apply_chase X S hS q I₂ fI gI wI compW η hcompW hCore hexEpi hexExact
      hexMono hwSec hSec
  -- Final assembly.
  have hδmap : AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (compW S.X₁ (injectiveResolution S.X₁) (q + 1)).toAddCommGrpIso.hom =
      (compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
        hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel := by
    ext x
    simpa using hcompδ x
  rw [hcompEq (q + 1) S.X₁, hcompEq q S.X₃]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  have hred : AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (compW S.X₁ (injectiveResolution S.X₁) (q + 1)).toAddCommGrpIso.hom ≫
        B1₁ ≫ B2₁ ≫ E₁ =
      (compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
        B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl := by
    calc AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
          (compW S.X₁ (injectiveResolution S.X₁) (q + 1)).toAddCommGrpIso.hom ≫
          B1₁ ≫ B2₁ ≫ E₁ =
        (compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
          hSec.δ (q : ℤ) ((q + 1 : ℕ) : ℤ) hrel ≫ B1₁ ≫ B2₁ ≫ E₁ := by
          rw [← Category.assoc, hδmap, Category.assoc]
      _ = (compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
            B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl := by
          rw [← hbridge]
  calc AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (compW S.X₁ (injectiveResolution S.X₁) (q + 1)).toAddCommGrpIso.hom ≫
        B1₁ ≫ B2₁ ≫ E₁ ≫
        ((injectiveResolution S.X₁).isoRightDerivedObj
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (q + 1)).inv =
      (AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (compW S.X₁ (injectiveResolution S.X₁) (q + 1)).toAddCommGrpIso.hom ≫
        B1₁ ≫ B2₁ ≫ E₁) ≫
        ((injectiveResolution S.X₁).isoRightDerivedObj
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (q + 1)).inv := by
        cat_disch
    _ = ((compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
          B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl) ≫
        ((injectiveResolution S.X₁).isoRightDerivedObj
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (q + 1)).inv := by
        rw [hred]
    _ = (compW S.X₃ (injectiveResolution S.X₃) q).toAddCommGrpIso.hom ≫
          B1₃ ≫ B2₃ ≫ E₃ ≫ hT.δ q (q + 1) rfl ≫
          ((injectiveResolution S.X₁).isoRightDerivedObj
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
            (q + 1)).inv := by
        cat_disch

/-- The derived connecting map is unchanged when the compatible resolution sequence is changed. -/
private theorem rightDerivedBoundaryMorphism_resolution_transport
    (X : TopCat.{u})
    [hΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
    (I₃ : InjectiveResolution S.X₃)
    (fI : I₁.Hom I₂ S.f) (gI : I₂.Hom I₃ S.g)
    (wI : fI.hom ≫ gI.hom = 0)
    (splitI : ∀ n : ℕ, Nonempty (((ShortComplex.mk fI.hom gI.hom wI).map
      (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (ComplexShape.up ℕ) n)).Splitting))
    (hT : ((ShortComplex.mk fI.hom gI.hom wI).map
      ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ))).ShortExact)
    (q : ℕ) :
    (I₃.isoRightDerivedObj (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) q).hom ≫
        hT.δ q (q + 1) rfl ≫
        (I₁.isoRightDerivedObj (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (q + 1)).inv =
      HodgeAtoms.rightDerivedConnectingMorphism X S hS q := by
  obtain ⟨J₁, J₂, J₃, fJ, gJ, wJ, splitJ, hJ⟩ :=
    HodgeAtoms.rightDerivedConnectingMorphism_eq_transport X S hS q
  have hIndep := HodgeAtoms.rightDerived_boundary_resolution_independence X S
    I₁ I₂ I₃ fI gI wI (fun n => Classical.choice (splitI n))
    J₁ J₂ J₃ fJ gJ wJ splitJ q
  exact hIndep.trans hJ.symm

/-- The comparison preserves the connecting maps of short exact sequences. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_connecting"]
theorem sheafCohomologyComparisonComponents_connecting (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact) (q : ℕ) :
    AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫
        (sheafCohomologyComparisonComponents X (q + 1) S.X₁).hom =
      (sheafCohomologyComparisonComponents X q S.X₃).hom ≫
        HodgeAtoms.rightDerivedConnectingMorphism X S hS q := by
  classical
  let J := Opens.grothendieckTopology X
  let Γ := Sheaf.Γ J AddCommGrpCat.{u}
  letI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  letI : Abelian (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : Γ.Additive := instΓ
  letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let I₁ : InjectiveResolution S.X₁ := injectiveResolution S.X₁
  let I₃ : InjectiveResolution S.X₃ := injectiveResolution S.X₃
  obtain ⟨I₂, fI, gI, wI, splitI⟩ :=
    HodgeAtoms.injectiveHorseshoeOf (Sheaf J AddCommGrpCat.{u}) S hS I₁ I₃
  let T := (ShortComplex.mk fI.hom gI.hom wI).map
    (Γ.mapHomologicalComplex (ComplexShape.up ℕ))
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact ((Classical.choice (splitI n)).map Γ).shortExact
  have hCore := sheafCohomologyComparisonComponents_connecting_compatibleBoundary
    X S hS q I₁ I₂ I₃ fI gI wI hT rfl rfl
  have hTransport := rightDerivedBoundaryMorphism_resolution_transport
    X S hS I₁ I₂ I₃ fI gI wI splitI hT q
  rw [hTransport] at hCore
  exact hCore

end HodgeAtoms
