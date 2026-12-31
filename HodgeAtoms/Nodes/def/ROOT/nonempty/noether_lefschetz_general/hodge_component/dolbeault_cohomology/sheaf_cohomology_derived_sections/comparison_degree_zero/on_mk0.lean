module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Minimal
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components.api
public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- Bridge step in degree zero: the comparison components composed with the
injective-resolution identification equal the chosen Ext-to-sections comparison followed by
the bridge from sections homology to global-sections homology. The comparison `comp` and
the defining equation `heq0` are passed in from
`sheafCohomologyComparisonComponents_eq`. -/
private theorem comparisonDegreeZero_on_mk0_bridge (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (comp : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (R : InjectiveResolution F) (j : ℕ),
          Sheaf.H F j ≃+
            ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
              (op (⊤ : Opens X))).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)))
    (heq0 : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
        sheafCohomologyComparisonComponents X 0 F =
          (comp F (injectiveResolution F) 0).toAddCommGrpIso ≪≫
            ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((0 : ℕ) : ℤ)).mapIso
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat.{u} Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution F).cochainComplex).symm) ≪≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((0 : ℕ) : ℤ)).mapIso
              (HomologicalComplex.mapExtendCanonicalIso
                (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
                (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat) ≪≫
            (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
                (ComplexShape.up ℕ)).obj
                (injectiveResolution F).cocomplex).extendHomologyIso
              ComplexShape.embeddingUpNat rfl) ≪≫
            ((injectiveResolution F).isoRightDerivedObj
              (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).symm)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (sheafCohomologyComparisonComponents X 0 F).hom ≫
        ((injectiveResolution F).isoRightDerivedObj
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).hom =
      (comp F (injectiveResolution F) 0).toAddCommGrpIso.hom ≫
        ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((0 : ℕ) : ℤ)).mapIso
            (((NatIso.mapHomologicalComplex
                (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
                  AddCommGrpCat.{u} Limits.isTerminalTop)
                (ComplexShape.up ℤ)).app
              (injectiveResolution F).cochainComplex).symm) ≪≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((0 : ℕ) : ℤ)).mapIso
              (HomologicalComplex.mapExtendCanonicalIso
                (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
                (injectiveResolution F).cocomplex ComplexShape.embeddingUpNat) ≪≫
            (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
                (ComplexShape.up ℕ)).obj
                (injectiveResolution F).cocomplex).extendHomologyIso
              ComplexShape.embeddingUpNat rfl).hom := by
  rw [heq0 F]
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id,
    Category.comp_id]

/-- Element step in degree zero: the chosen comparison sends the Ext class represented
by `φ` composed with the resolution augmentation to the homology class of the cycle obtained
by applying the from-single and `η` transport to a cycle representing the same class. The
comparison `comp`, the isomorphism `η`, and the transport formula `hcompEq0` are passed in
from `sheafCohomologyComparisonComponents_eq`. -/
private theorem comparisonDegreeZero_on_mk0_hcomp0 (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (φ : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ F)
    (comp : ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (R : InjectiveResolution F) (j : ℕ),
          Sheaf.H F j ≃+
            ↥((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
              (op (⊤ : Opens X))).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj R.cochainComplex |>.homology (j : ℤ)))
    (η : preadditiveCoyoneda.obj (op ((constantSheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) ≅
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (op (⊤ : Opens X)))
    (hcompEq0 : comp F (injectiveResolution F) 0 =
        (injectiveResolution F).extAddEquivCohomologyClass.trans
          ((CochainComplex.HomComplex.homologyAddEquiv
              ((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) (injectiveResolution F).cochainComplex
              ((0 : ℕ) : ℤ)).symm.trans
            ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
                ((0 : ℕ) : ℤ)).mapIso
              ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (injectiveResolution F).cochainComplex) ≪≫
          (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            (injectiveResolution F).cochainComplex)).addCommGroupIsoToAddEquiv)) :
    ∀ w : (((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))).HomComplex (injectiveResolution F).cochainComplex).cycles (0 : ℤ),
      ((((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))).HomComplex (injectiveResolution F).cochainComplex).homologyπ
          (0 : ℤ)).hom w =
        (CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) (injectiveResolution F).cochainComplex (0 : ℤ)).symm
          ((injectiveResolution F).extAddEquivCohomologyClass
            ((injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
              (by norm_num) (by simp))) →
      (comp F (injectiveResolution F) 0)
          ((injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
            (by norm_num) (by simp)) =
        (((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (injectiveResolution F).cochainComplex).homologyπ (0 : ℤ)).hom
          ((HomologicalComplex.cyclesMap ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (injectiveResolution F).cochainComplex) ≪≫
          (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            (injectiveResolution F).cochainComplex).hom (0 : ℤ)).hom w) := by
  intro w hw
  have natπ : ∀ {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φc : K ⟶ L) (i : ℤ)
      (w : K.cycles i),
      (HomologicalComplex.homologyMap φc i).hom ((K.homologyπ i).hom w) =
        (L.homologyπ i).hom ((HomologicalComplex.cyclesMap φc i).hom w) := by
    intro K L φc i w
    calc (HomologicalComplex.homologyMap φc i).hom ((K.homologyπ i).hom w)
        = ((K.homologyπ i ≫ HomologicalComplex.homologyMap φc i).hom w) := rfl
      _ = ((HomologicalComplex.cyclesMap φc i ≫ L.homologyπ i).hom w) := by
          rw [HomologicalComplex.homologyπ_naturality]
      _ = (L.homologyπ i).hom ((HomologicalComplex.cyclesMap φc i).hom w) := rfl
  calc (comp F (injectiveResolution F) 0)
        ((injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
          (by norm_num) (by simp))
      = (((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
            (0 : ℤ)).mapIso ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (injectiveResolution F).cochainComplex) ≪≫
          (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            (injectiveResolution F).cochainComplex)).addCommGroupIsoToAddEquiv)
          ((CochainComplex.HomComplex.homologyAddEquiv
            ((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) (injectiveResolution F).cochainComplex (0 : ℤ)).symm
          ((injectiveResolution F).extAddEquivCohomologyClass
            ((injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
              (by norm_num) (by simp)))) := by
        rw [hcompEq0]
        rfl
    _ = (HomologicalComplex.homologyMap ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (injectiveResolution F).cochainComplex) ≪≫
          (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            (injectiveResolution F).cochainComplex).hom (0 : ℤ)).hom
          (((((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))).HomComplex (injectiveResolution F).cochainComplex).homologyπ
            (0 : ℤ)).hom w) := by
        rw [← hw, Iso.addCommGroupIsoToAddEquiv_apply, Functor.mapIso_hom,
          HomologicalComplex.homologyFunctor_map]
    _ = (((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op (⊤ : Opens X))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (injectiveResolution F).cochainComplex).homologyπ (0 : ℤ)).hom
        ((HomologicalComplex.cyclesMap ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (injectiveResolution F).cochainComplex) ≪≫
          (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app
            (injectiveResolution F).cochainComplex).hom (0 : ℤ)).hom w) :=
      natπ _ _ _

/-- On a degree-zero Ext class represented by a morphism from the constant integer sheaf, the
comparison returns the corresponding section at the terminal open. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_degree_zero.on_mk0"]
theorem comparisonDegreeZero_on_mk0 (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F)
    (hExt : (injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
      (by norm_num) (by simp) = Ext.mk₀ φ) :
    ((((sheafCohomologyComparisonComponents X 0 F).hom ≫
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedZeroIsoSelf.hom.app F) ≫
      (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}
        (T := (⊤ : Opens X)) Limits.isTerminalTop).hom.app F).hom (Ext.mk₀ φ)) =
      ConcreteCategory.hom
        ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          Limits.isTerminalTop).homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) F φ)
        (ULift.up 1) := by
  classical
  obtain ⟨comp, ⟨η, hηeval, hcomp⟩, heq⟩ :=
    sheafCohomologyComparisonComponents_eq X
  let J := Opens.grothendieckTopology X
  let Γf := Sheaf.Γ J AddCommGrpCat.{u}
  letI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  letI : Abelian (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : Γf.Additive := instΓ
  letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let R : InjectiveResolution F := injectiveResolution F
  let γNat : Γf ≅ (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens X)) :=
    Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} Limits.isTerminalTop
  let eNat : preadditiveCoyoneda.obj
        (op ((constantSheaf J AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) ≅ Γf :=
    η ≪≫ γNat.symm
  have hmorphEq := comparisonDegreeZero_on_mk0_bridge X comp (fun F => heq 0 F) F
  have hcomp0hyp := comparisonDegreeZero_on_mk0_hcomp0 X F φ comp η
    (hcomp F (injectiveResolution F) 0)
  have hB : (sheafCohomologyComparisonComponents X 0 F).hom.hom
          ((injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
            (by norm_num) (by simp)) =
        ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).toRightDerivedZero.app
          F).hom
          (((η ≪≫ (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
              AddCommGrpCat.{u} Limits.isTerminalTop).symm).hom.app F).hom φ) := by
    classical
    let J := Opens.grothendieckTopology X
    let Γf := Sheaf.Γ J AddCommGrpCat.{u}
    letI : HasSheafify J AddCommGrpCat.{u} := inferInstance
    letI : Abelian (Sheaf J AddCommGrpCat.{u}) := inferInstance
    letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
    letI : Γf.Additive := instΓ
    letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
    let R : InjectiveResolution F := injectiveResolution F
    let Kobj := (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    let sections := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens X))
    let γNat : Γf ≅ sections := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} Limits.isTerminalTop
    let eNat : preadditiveCoyoneda.obj (op Kobj) ≅ Γf := η ≪≫ γNat.symm
    -- Generic elementwise naturality lemmas for cycles/homology in `AddCommGrpCat`.
    have natπ : ∀ {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φc : K ⟶ L) (i : ℤ)
        (w : K.cycles i),
        (HomologicalComplex.homologyMap φc i).hom ((K.homologyπ i).hom w) =
          (L.homologyπ i).hom ((HomologicalComplex.cyclesMap φc i).hom w) := by
      intro K L φc i w
      calc (HomologicalComplex.homologyMap φc i).hom ((K.homologyπ i).hom w)
          = ((K.homologyπ i ≫ HomologicalComplex.homologyMap φc i).hom w) := rfl
        _ = ((HomologicalComplex.cyclesMap φc i ≫ L.homologyπ i).hom w) := by
            rw [HomologicalComplex.homologyπ_naturality]
        _ = (L.homologyπ i).hom ((HomologicalComplex.cyclesMap φc i).hom w) := rfl
    have cyc_i : ∀ {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φc : K ⟶ L) (i : ℤ)
        (w : K.cycles i),
        (L.iCycles i).hom ((HomologicalComplex.cyclesMap φc i).hom w) =
          (φc.f i).hom ((K.iCycles i).hom w) := by
      intro K L φc i w
      calc (L.iCycles i).hom ((HomologicalComplex.cyclesMap φc i).hom w)
          = ((HomologicalComplex.cyclesMap φc i ≫ L.iCycles i).hom w) := rfl
        _ = ((K.iCycles i ≫ φc.f i).hom w) := by
            rw [HomologicalComplex.cyclesMap_i]
        _ = (φc.f i).hom ((K.iCycles i).hom w) := rfl
    -- The cocycle representing the class, in the from-single description.
    let a : Kobj ⟶ R.cocomplex.X 0 := φ ≫ R.ι₀
    have ha0 : a ≫ R.cocomplex.d 0 1 = 0 := by
      show (φ ≫ R.ι₀) ≫ R.cocomplex.d 0 1 = 0
      rw [Category.assoc, R.ι₀_comp_d]
      simp
    let b : Kobj ⟶ R.cochainComplex.X (0 : ℤ) :=
      a ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv
    have hb0 : b ≫ R.cochainComplex.d (0 : ℤ) 1 = 0 := by
      show (a ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv) ≫
        R.cochainComplex.d (0 : ℤ) 1 = 0
      calc (a ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv) ≫
            R.cochainComplex.d (0 : ℤ) 1
          = ((a ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv) ≫
              (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom) ≫
              (R.cocomplex.d 0 1 ≫ (R.cochainComplexXIso (1 : ℤ) 1 rfl).inv) := by
            rw [InjectiveResolution.cochainComplex_d R (0 : ℤ) (1 : ℤ) 0 1 rfl rfl]
            simp only [Category.assoc]
        _ = a ≫ (R.cocomplex.d 0 1 ≫ (R.cochainComplexXIso (1 : ℤ) 1 rfl).inv) := by
            rw [Category.assoc a (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv
              (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom, Iso.inv_hom_id, Category.comp_id]
        _ = 0 := by
            rw [← Category.assoc, ha0]
            simp
    let coc : CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj) R.cochainComplex (0 : ℤ) :=
      CochainComplex.HomComplex.Cocycle.fromSingleMk b (zero_add _) 1 (by norm_num) hb0
    let hLD := CochainComplex.HomComplex.leftHomologyData
      ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj) R.cochainComplex (0 : ℤ)
    let w : (((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
        R.cochainComplex).cycles (0 : ℤ) :=
      (hLD.cyclesIso.inv).hom coc
    have hw_i : ((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
          R.cochainComplex).iCycles (0 : ℤ)).hom w =
        CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add (0 : ℤ)) := by
      have happ := congrArg (fun f => f.hom coc)
        (ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles hLD)
      calc ((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
              R.cochainComplex).iCycles (0 : ℤ)).hom w
          = (hLD.i).hom coc := happ
        _ = CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add (0 : ℤ)) := by
            exact CochainComplex.HomComplex.Cocycle.fromSingleMk_coe b (zero_add (0 : ℤ)) 1
              (by norm_num) hb0
    have hExtClass :
        R.extAddEquivCohomologyClass (R.extMk a 1 (by norm_num) ha0) =
          CochainComplex.HomComplex.CohomologyClass.mk coc := by
      rw [InjectiveResolution.extAddEquivCohomologyClass_apply,
        InjectiveResolution.extEquivCohomologyClass_extMk]
      congr 1
    have hw : ((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
          R.cochainComplex).homologyπ (0 : ℤ)).hom w =
        (CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj)
          R.cochainComplex (0 : ℤ)).symm
          (CochainComplex.HomComplex.CohomologyClass.mk coc) := by
      have h1 : (CochainComplex.HomComplex.homologyAddEquiv
            ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj)
            R.cochainComplex (0 : ℤ))
          (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
            R.cochainComplex).homologyπ (0 : ℤ)).hom w) =
          CochainComplex.HomComplex.CohomologyClass.mk coc := by
        have step1 : (hLD.homologyIso.hom).hom
            (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
              R.cochainComplex).homologyπ (0 : ℤ)).hom w) = (hLD.π).hom coc := by
          calc (hLD.homologyIso.hom).hom
                (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
                  R.cochainComplex).homologyπ (0 : ℤ)).hom w)
              = (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
                  R.cochainComplex).sc (0 : ℤ)).homologyπ ≫
                  hLD.homologyIso.hom).hom w := rfl
            _ = ((hLD.cyclesIso.hom ≫ hLD.π).hom w) := by
                rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
            _ = (hLD.π).hom ((hLD.cyclesIso.hom).hom w) := rfl
            _ = (hLD.π).hom coc := by
                congr 1
                calc (hLD.cyclesIso.hom).hom w
                    = ((hLD.cyclesIso.inv ≫ hLD.cyclesIso.hom).hom coc) := rfl
                  _ = coc := by
                      rw [Iso.inv_hom_id]
                      simp
        calc ((CochainComplex.HomComplex.homologyAddEquiv
              ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj)
              R.cochainComplex (0 : ℤ))
            (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
              R.cochainComplex).homologyπ (0 : ℤ)).hom w))
            = (hLD.homologyIso.hom).hom
              (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
                R.cochainComplex).homologyπ (0 : ℤ)).hom w) :=
              Iso.addCommGroupIsoToAddEquiv_apply hLD.homologyIso _
          _ = (hLD.π).hom coc := step1
          _ = CochainComplex.HomComplex.CohomologyClass.mk coc :=
              CochainComplex.HomComplex.leftHomologyData_π_hom_apply _ _ _ _
      rw [← h1, AddEquiv.symm_apply_apply]
    have hw' : ((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
          R.cochainComplex).homologyπ (0 : ℤ)).hom w =
        (CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj)
          R.cochainComplex (0 : ℤ)).symm
          (R.extAddEquivCohomologyClass
            (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))) := by
      rw [hw, ← hExtClass]
    let ψIso := (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
        Kobj R.cochainComplex) ≪≫
      (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).app R.cochainComplex
    have hψ_i :
        (((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            R.cochainComplex).iCycles (0 : ℤ)).hom
          ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w) =
        (η.hom.app (R.cochainComplex.X (0 : ℤ))).hom b := by
      have h1 : ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
            Kobj R.cochainComplex).hom.f (0 : ℤ)).hom
          (CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add (0 : ℤ))) = b := by
        simp only [CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda,
          HomologicalComplex.Hom.isoOfComponents_hom_f]
        exact CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk b _
      calc (((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              R.cochainComplex).iCycles (0 : ℤ)).hom
            ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)
          = (ψIso.hom.f (0 : ℤ)).hom
            (((((CochainComplex.singleFunctor _ (0 : ℤ)).obj Kobj).HomComplex
              R.cochainComplex).iCycles (0 : ℤ)).hom w) :=
            cyc_i ψIso.hom (0 : ℤ) w
        _ = (ψIso.hom.f (0 : ℤ)).hom
            (CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add (0 : ℤ))) := by
            rw [hw_i]
        _ = (((NatIso.mapHomologicalComplex η (ComplexShape.up ℤ)).hom.app
              R.cochainComplex).f (0 : ℤ)).hom
            (((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
              Kobj R.cochainComplex).hom.f (0 : ℤ)).hom
              (CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add (0 : ℤ)))) := rfl
        _ = (η.hom.app (R.cochainComplex.X (0 : ℤ))).hom b := by
            rw [NatIso.mapHomologicalComplex_hom_app_f, h1]
    let eφ : Γf.obj F := (eNat.hom.app F).hom φ
    let ea : Γf.obj (R.cocomplex.X 0) := (eNat.hom.app (R.cocomplex.X 0)).hom a
    have hea : ea = (Γf.map R.ι₀).hom eφ := by
      calc ea = (((preadditiveCoyoneda.obj (op Kobj)).map R.ι₀ ≫
              eNat.hom.app (R.cocomplex.X 0)).hom φ) := rfl
        _ = ((eNat.hom.app F ≫ Γf.map R.ι₀).hom φ) := by
            rw [eNat.hom.naturality R.ι₀]
        _ = (Γf.map R.ι₀).hom eφ := rfl
    have hcycle_i : (((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          R.cocomplex).iCycles 0).hom ((R.toRightDerivedZero' Γf).hom eφ) = ea := by
      calc (((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj
              R.cocomplex).iCycles 0).hom ((R.toRightDerivedZero' Γf).hom eφ)
          = ((R.toRightDerivedZero' Γf ≫ ((Γf.mapHomologicalComplex
              (ComplexShape.up ℕ)).obj R.cocomplex).iCycles 0).hom eφ) := rfl
        _ = ((Γf.map (R.ι.f 0)).hom eφ) := by
            rw [InjectiveResolution.toRightDerivedZero'_comp_iCycles]
        _ = ((Γf.map R.ι₀).hom eφ) := by
            rw [InjectiveResolution.ι_f_zero]
        _ = ea := hea.symm
    have hcomp0 := hcomp0hyp w hw'
    let γZiso := (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
      R.cochainComplex
    have hγ_i : (((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          R.cochainComplex).iCycles (0 : ℤ)).hom
        ((HomologicalComplex.cyclesMap γZiso.inv (0 : ℤ)).hom
          ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)) =
        (eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b := by
      calc (((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              R.cochainComplex).iCycles (0 : ℤ)).hom
            ((HomologicalComplex.cyclesMap γZiso.inv (0 : ℤ)).hom
              ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w))
          = (γZiso.inv.f (0 : ℤ)).hom
            ((((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              R.cochainComplex).iCycles (0 : ℤ)).hom
              ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)) :=
            cyc_i γZiso.inv (0 : ℤ) _
        _ = (γZiso.inv.f (0 : ℤ)).hom ((η.hom.app (R.cochainComplex.X (0 : ℤ))).hom b) := by
            rw [hψ_i]
        _ = (((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).inv.app
              R.cochainComplex).f (0 : ℤ)).hom
            ((η.hom.app (R.cochainComplex.X (0 : ℤ))).hom b) := rfl
        _ = (γNat.inv.app (R.cochainComplex.X (0 : ℤ))).hom
            ((η.hom.app (R.cochainComplex.X (0 : ℤ))).hom b) := by
            rw [NatIso.mapHomologicalComplex_inv_app_f]
        _ = (eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b := rfl
    let Γc : CochainComplex AddCommGrpCat.{u} ℕ :=
      (Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    let eEmb := ComplexShape.embeddingUpNat
    have heEmb0 : eEmb.f (0 : ℕ) = (0 : ℤ) := rfl
    let cmapIso := HomologicalComplex.mapExtendCanonicalIso Γf R.cocomplex eEmb
    let γcycle : (((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (R.cocomplex.extend eEmb)).cycles (0 : ℤ)) :=
      (HomologicalComplex.cyclesMap γZiso.inv (0 : ℤ)).hom
        ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)
    let extCycle : ((Γc.extend eEmb).cycles (0 : ℤ)) :=
      (HomologicalComplex.cyclesMap cmapIso.hom (0 : ℤ)).hom γcycle
    let c3 : (Γc.cycles 0) := ((Γc.extendCyclesIso eEmb heEmb0).hom).hom extCycle
    have hc3_i : ((Γc.iCycles 0).hom c3) = ea := by
      have hnat2 : ((Γc.extendXIso eEmb heEmb0).hom).hom
            (((Γc.extend eEmb).iCycles (0 : ℤ)).hom extCycle) =
          ((Γc.extendXIso eEmb heEmb0).hom).hom
            ((cmapIso.hom.f (0 : ℤ)).hom
              ((((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (R.cocomplex.extend eEmb)).iCycles (0 : ℤ)).hom γcycle)) :=
        congrArg ((Γc.extendXIso eEmb heEmb0).hom).hom (cyc_i cmapIso.hom (0 : ℤ) γcycle)
      have hnat3 : ((Γc.extendXIso eEmb heEmb0).hom).hom
            ((cmapIso.hom.f (0 : ℤ)).hom
              ((((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (R.cocomplex.extend eEmb)).iCycles (0 : ℤ)).hom γcycle)) =
          ((Γc.extendXIso eEmb heEmb0).hom).hom
            ((cmapIso.hom.f (0 : ℤ)).hom ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b)) :=
        congrArg (fun y => ((Γc.extendXIso eEmb heEmb0).hom).hom
          ((cmapIso.hom.f (0 : ℤ)).hom y)) hγ_i
      have hmapf : cmapIso.hom.f (0 : ℤ) =
          Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom ≫
            (Γc.extendXIso eEmb heEmb0).inv :=
        HomologicalComplex.mapExtendCanonicalIso_hom_f Γf R.cocomplex eEmb heEmb0
      calc ((Γc.iCycles 0).hom c3)
          = (((Γc.extendCyclesIso eEmb heEmb0).hom ≫ Γc.iCycles 0).hom extCycle) := rfl
        _ = (((Γc.extend eEmb).iCycles (0 : ℤ) ≫
              (Γc.extendXIso eEmb heEmb0).hom).hom extCycle) := by
            rw [HomologicalComplex.extendCyclesIso_hom_iCycles]
        _ = ((Γc.extendXIso eEmb heEmb0).hom).hom
            (((Γc.extend eEmb).iCycles (0 : ℤ)).hom extCycle) := rfl
        _ = ((Γc.extendXIso eEmb heEmb0).hom).hom
            ((cmapIso.hom.f (0 : ℤ)).hom
              ((((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (R.cocomplex.extend eEmb)).iCycles (0 : ℤ)).hom γcycle)) := hnat2
        _ = ((Γc.extendXIso eEmb heEmb0).hom).hom
            ((cmapIso.hom.f (0 : ℤ)).hom ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b)) := hnat3
        _ = ((Γc.extendXIso eEmb heEmb0).hom).hom
            (((Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom ≫
              (Γc.extendXIso eEmb heEmb0).inv).hom)
              ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b)) := by
            rw [hmapf]
        _ = ((Γc.extendXIso eEmb heEmb0).hom).hom
            (((Γc.extendXIso eEmb heEmb0).inv).hom
              ((Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
                ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b))) := rfl
        _ = (Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
            ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b) := by
            calc ((Γc.extendXIso eEmb heEmb0).hom).hom
                  (((Γc.extendXIso eEmb heEmb0).inv).hom
                    ((Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
                      ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b)))
                = (((Γc.extendXIso eEmb heEmb0).inv ≫
                    (Γc.extendXIso eEmb heEmb0).hom).hom
                    ((Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
                      ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b))) := rfl
              _ = (Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
                    ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b) := by
                  rw [Iso.inv_hom_id]
                  simp
        _ = (eNat.hom.app (R.cocomplex.X 0)).hom
            (b ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom) := by
            calc (Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom
                  ((eNat.hom.app (R.cochainComplex.X (0 : ℤ))).hom b)
                = ((eNat.hom.app (R.cochainComplex.X (0 : ℤ)) ≫
                    Γf.map (R.cocomplex.extendXIso eEmb heEmb0).hom).hom b) := rfl
              _ = (((preadditiveCoyoneda.obj (op Kobj)).map
                    (R.cocomplex.extendXIso eEmb heEmb0).hom ≫
                    eNat.hom.app (R.cocomplex.X 0)).hom b) := by
                  rw [eNat.hom.naturality (R.cocomplex.extendXIso eEmb heEmb0).hom]
                  rfl
              _ = (eNat.hom.app (R.cocomplex.X 0)).hom
                    (b ≫ (R.cocomplex.extendXIso eEmb heEmb0).hom) := rfl
              _ = (eNat.hom.app (R.cocomplex.X 0)).hom
                    (b ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom) := rfl
        _ = ea := by
            congr 1
            calc b ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom
                = (a ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv) ≫
                    (R.cochainComplexXIso (0 : ℤ) 0 rfl).hom := rfl
              _ = a := by
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hc3 : c3 = (R.toRightDerivedZero' Γf).hom eφ := by
      apply (AddCommGrpCat.mono_iff_injective (Γc.iCycles 0)).mp inferInstance
      show ((Γc.iCycles 0).hom c3) =
        ((Γc.iCycles 0).hom ((R.toRightDerivedZero' Γf).hom eφ))
      rw [hc3_i, hcycle_i]
    have hbridge : (((HomologicalComplex.homologyFunctor AddCommGrpCat
          (ComplexShape.up ℤ) (0 : ℤ)).mapIso γZiso.symm ≪≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (0 : ℤ)).mapIso
          cmapIso ≪≫ Γc.extendHomologyIso eEmb heEmb0).hom).hom
        ((((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            R.cochainComplex).homologyπ (0 : ℤ)).hom
          ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)) =
      ((Γc.homologyπ 0).hom c3) := by
      calc (((HomologicalComplex.homologyFunctor AddCommGrpCat
              (ComplexShape.up ℤ) (0 : ℤ)).mapIso γZiso.symm ≪≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              (0 : ℤ)).mapIso cmapIso ≪≫ Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                R.cochainComplex).homologyπ (0 : ℤ)).hom
              ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w))
          = ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((HomologicalComplex.homologyMap cmapIso.hom (0 : ℤ)).hom
              ((HomologicalComplex.homologyMap γZiso.inv (0 : ℤ)).hom
                ((((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  R.cochainComplex).homologyπ (0 : ℤ)).hom
                  ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)))) := rfl
        _ = ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((HomologicalComplex.homologyMap cmapIso.hom (0 : ℤ)).hom
              ((((Γf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (R.cocomplex.extend eEmb)).homologyπ (0 : ℤ)).hom γcycle)) :=
            congrArg ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
              (congrArg (HomologicalComplex.homologyMap cmapIso.hom (0 : ℤ)).hom
                (natπ γZiso.inv (0 : ℤ) _))
        _ = ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((((Γc.extend eEmb).homologyπ (0 : ℤ)).hom extCycle)) :=
            congrArg ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
              (natπ cmapIso.hom (0 : ℤ) γcycle)
        _ = ((Γc.homologyπ 0).hom c3) := by
            calc ((Γc.extendHomologyIso eEmb heEmb0).hom).hom
                  (((Γc.extend eEmb).homologyπ (0 : ℤ)).hom extCycle)
                = (((Γc.extend eEmb).homologyπ (0 : ℤ) ≫
                    (Γc.extendHomologyIso eEmb heEmb0).hom).hom extCycle) := rfl
              _ = (((Γc.extendCyclesIso eEmb heEmb0).hom ≫ Γc.homologyπ 0).hom extCycle) := by
                  rw [HomologicalComplex.homologyπ_extendHomologyIso_hom]
              _ = ((Γc.homologyπ 0).hom c3) := rfl
    have hB1 : ((sheafCohomologyComparisonComponents X 0 F).hom ≫
          (R.isoRightDerivedObj Γf 0).hom).hom
        (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)) =
      ((Γc.homologyπ 0).hom ((R.toRightDerivedZero' Γf).hom eφ)) := by
      calc ((sheafCohomologyComparisonComponents X 0 F).hom ≫
            (R.isoRightDerivedObj Γf 0).hom).hom
            (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))
        = (((HomologicalComplex.homologyFunctor AddCommGrpCat
              (ComplexShape.up ℤ) (0 : ℤ)).mapIso γZiso.symm ≪≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              (0 : ℤ)).mapIso cmapIso ≪≫ Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((comp F R 0) (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))) :=
          congrArg (fun f => f.hom (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)))
            hmorphEq
        _ = (((HomologicalComplex.homologyFunctor AddCommGrpCat
              (ComplexShape.up ℤ) (0 : ℤ)).mapIso γZiso.symm ≪≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              (0 : ℤ)).mapIso cmapIso ≪≫ Γc.extendHomologyIso eEmb heEmb0).hom).hom
            ((((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              R.cochainComplex).homologyπ (0 : ℤ)).hom
              ((HomologicalComplex.cyclesMap ψIso.hom (0 : ℤ)).hom w)) :=
            congrArg _ hcomp0
        _ = ((Γc.homologyπ 0).hom c3) := hbridge
        _ = ((Γc.homologyπ 0).hom ((R.toRightDerivedZero' Γf).hom eφ)) := by
            rw [hc3]
    have htoRD : (Γf.toRightDerivedZero.app F).hom eφ =
        ((R.isoRightDerivedObj Γf 0).inv).hom
          (((Γc.homologyπ 0).hom ((R.toRightDerivedZero' Γf).hom eφ))) := by
      calc (Γf.toRightDerivedZero.app F).hom eφ
          = ((R.toRightDerivedZero' Γf ≫ (CochainComplex.isoHomologyπ₀ Γc).hom ≫
              (R.isoRightDerivedObj Γf 0).inv).hom eφ) := by
            rw [InjectiveResolution.toRightDerivedZero_eq]
        _ = ((R.isoRightDerivedObj Γf 0).inv).hom
            (((CochainComplex.isoHomologyπ₀ Γc).hom).hom
              ((R.toRightDerivedZero' Γf).hom eφ)) := rfl
        _ = ((R.isoRightDerivedObj Γf 0).inv).hom
            (((Γc.homologyπ 0).hom ((R.toRightDerivedZero' Γf).hom eφ))) := by
            congr 1
    calc (sheafCohomologyComparisonComponents X 0 F).hom.hom
          (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))
        = ((R.isoRightDerivedObj Γf 0).inv).hom
            (((R.isoRightDerivedObj Γf 0).hom).hom
              ((sheafCohomologyComparisonComponents X 0 F).hom.hom
                (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)))) := by
          calc (sheafCohomologyComparisonComponents X 0 F).hom.hom
                (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))
              = (((R.isoRightDerivedObj Γf 0).hom ≫
                  (R.isoRightDerivedObj Γf 0).inv).hom
                ((sheafCohomologyComparisonComponents X 0 F).hom.hom
                  (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)))) := by
                rw [Iso.hom_inv_id]
                rfl
            _ = ((R.isoRightDerivedObj Γf 0).inv).hom
                (((R.isoRightDerivedObj Γf 0).hom).hom
                  ((sheafCohomologyComparisonComponents X 0 F).hom.hom
                    (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)))) := rfl
      _ = ((R.isoRightDerivedObj Γf 0).inv).hom
            (((Γc.homologyπ 0).hom ((R.toRightDerivedZero' Γf).hom eφ))) :=
          congrArg _ hB1
      _ = (Γf.toRightDerivedZero.app F).hom eφ := htoRD.symm

  rw [← hExt]
  have hId1 :
      (Γf.rightDerivedZeroIsoSelf.hom.app F).hom
          ((Γf.toRightDerivedZero.app F).hom ((eNat.hom.app F).hom φ)) =
        (eNat.hom.app F).hom φ := by
    calc (Γf.rightDerivedZeroIsoSelf.hom.app F).hom
            ((Γf.toRightDerivedZero.app F).hom ((eNat.hom.app F).hom φ))
        = ((Γf.toRightDerivedZero.app F ≫
            Γf.rightDerivedZeroIsoSelf.hom.app F).hom) ((eNat.hom.app F).hom φ) := rfl
      _ = (eNat.hom.app F).hom φ := by
          rw [Γf.rightDerivedZeroIsoSelf_inv_hom_id_app F]; simp
  have hId2 :
      (γNat.hom.app F).hom ((eNat.hom.app F).hom φ) = (η.hom.app F).hom φ := by
    calc (γNat.hom.app F).hom ((eNat.hom.app F).hom φ)
        = ((γNat.inv.app F ≫ γNat.hom.app F).hom) ((η.hom.app F).hom φ) := rfl
      _ = (η.hom.app F).hom φ := by
          rw [γNat.inv_hom_id_app F]; simp
  show (γNat.hom.app F).hom ((Γf.rightDerivedZeroIsoSelf.hom.app F).hom
        ((sheafCohomologyComparisonComponents X 0 F).hom.hom
          (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp)))) =
      ConcreteCategory.hom ((constantSheafAdj J AddCommGrpCat.{u}
        Limits.isTerminalTop).homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) F φ)
        (ULift.up 1)
  calc (γNat.hom.app F).hom ((Γf.rightDerivedZeroIsoSelf.hom.app F).hom
        ((sheafCohomologyComparisonComponents X 0 F).hom.hom
          (R.extMk (φ ≫ R.ι₀) 1 (by norm_num) (by simp))))
      = (γNat.hom.app F).hom ((eNat.hom.app F).hom φ) :=
        congrArg (γNat.hom.app F).hom
          ((congrArg (Γf.rightDerivedZeroIsoSelf.hom.app F).hom hB).trans hId1)
    _ = ConcreteCategory.hom ((constantSheafAdj J AddCommGrpCat.{u}
          Limits.isTerminalTop).homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) F φ)
          (ULift.up 1) :=
        hId2.trans (hηeval F φ)

end HodgeAtoms
