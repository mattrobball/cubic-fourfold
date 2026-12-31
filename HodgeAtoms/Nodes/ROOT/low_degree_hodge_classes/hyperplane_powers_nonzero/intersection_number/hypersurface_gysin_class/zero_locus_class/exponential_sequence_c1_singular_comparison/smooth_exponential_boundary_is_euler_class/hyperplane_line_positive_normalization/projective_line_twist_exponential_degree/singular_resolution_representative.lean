module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Oka.Topology.Sheaves.Cohomology.MayerVietorisNatural
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_connecting
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_kappa
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.raw_value
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2.api
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction

public section

open CategoryTheory TopologicalSpace Opposite TopCat.Sheaf TopCat.Sheaf.MayerVietoris
open scoped Manifold ContDiff MonoidalCategory

namespace HodgeAtoms

attribute [-instance] Linear.preadditiveIntLinear

local notation "𝒵" => (ModuleCat.of ℤ ℤ)
local notation "SC" => TopCat.singularCochainComplex 𝒵 ℤ 𝒵
local notation "pullC" => TopCat.singularCochainComplexMap (R := 𝒵) (k := ℤ) (M := 𝒵)

open AlgebraicTopology.Singular CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
private lemma pullZeroConstant (X : TopCat.{0}) (U : Opens X) (T : TopCat.{0})
    (f : TopCat.of U ⟶ T) (z : (SC T).cycles 0) (m : ℤ)
    (hm : ∀ x : U, TauCeti.singularCohomologyZeroEval (f x) ((SC T).homologyπ 0 z) = m) :
    ModuleCat.Hom.hom ((pullC f).f 0 ((SC T).iCycles 0 z)) =
      constantSingularZeroCochain ℤ X (op U) m := by
  let S := TopCat.toSSet.obj (TopCat.of U)
  let a : (S.chainComplex 𝒵).X 0 ⟶ 𝒵 := (pullC f).f 0 ((SC T).iCycles 0 z)
  let b : (S.chainComplex 𝒵).X 0 ⟶ 𝒵 := ModuleCat.ofHom (constantSingularZeroCochain ℤ X (op U) m)
  suffices a = b from congrArg ModuleCat.Hom.hom this
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let z' := HomologicalComplex.cyclesMap (pullC f) 0 z
  let x : TopCat.of U := TopCat.toSSetObj₀Equiv σ
  have hv : TauCeti.singularCohomologyZeroEval x ((SC (TopCat.of U)).homologyπ 0 z') = m := by
    have e := HomologicalComplex.moduleCat_homologyMap_homologyπ (pullC f) 0 z
    exact (congrArg (TauCeti.singularCohomologyZeroEval x) e.symm).trans
      ((TauCeti.singularCohomologyZeroEval_naturality f x ((SC T).homologyπ 0 z)).trans (hm _))
  have he := (TauCeti.singularCohomologyZeroEval_homologyπ x z').symm.trans hv
  dsimp only [x] at he
  rw [Equiv.symm_apply_apply] at he
  have hcz : (SC (TopCat.of U)).iCycles 0 z' = a :=
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (SC T) 0 (pullC f) z
  erw [hcz] at he
  refine he.trans ?_
  have hι : (openZeroAugmentation ℤ X (op U)).hom
      ((S.ιChainComplex (R := 𝒵) σ).hom 1) = 1 :=
    ConcreteCategory.congr_hom
      (ιChainComplex_comp_simplicialZeroAugmentation ℤ S σ) (1 : ℤ)
  change m = m * (openZeroAugmentation ℤ X (op U)).hom ((S.ιChainComplex (R := 𝒵) σ).hom 1)
  rw [hι, mul_one]

set_option backward.isDefEq.respectTransparency false in
private lemma constantGerm (X : TopCat.{0}) (U : Opens X) (m : ℤ) :
    let ι : constZ X ⟶ TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let J := Opens.grothendieckTopology X
    (toSheafify J (singularCochainPresheaf ℤ X 0)).app (op U)
      (constantSingularZeroCochain ℤ X (op U) m) =
      (ι ≫ constantsToSingularCochainZeroSheaf ℤ X).hom.app (op U)
        ((toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op U) (ULift.up m)) := by
  intro ι J
  let f : AddCommGrpCat.of (ULift.{0} ℤ) ⟶ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let g := (Functor.const (Opens X)ᵒᵖ).map f
  have e := congrArg (fun t => NatTrans.app t (op U))
    (toSheafify_naturality J (g ≫ constantsToSingularCochainZero ℤ X))
  rw [NatTrans.comp_app, NatTrans.comp_app (toSheafify J _)] at e
  have h := ConcreteCategory.congr_hom e (ULift.up m)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  change _ = (sheafifyMap J g ≫ sheafifyMap J (constantsToSingularCochainZero ℤ X)).app
    (op U) _
  change _ = ((presheafToSheaf J AddCommGrpCat).map g ≫
    (presheafToSheaf J AddCommGrpCat).map (constantsToSingularCochainZero ℤ X)).hom.app (op U) _
  rw [← Functor.map_comp]
  exact h

private lemma fy_add {X : TopCat.{0}} (U : Opens X) (F : X.AbSheaf)
    (a b : freeYoneda U ⟶ F) :
    freeYonedaHomEquiv U F (a + b) = freeYonedaHomEquiv U F a + freeYonedaHomEquiv U F b := by
  rw [freeYonedaHomEquiv_eq_app (a+b), freeYonedaHomEquiv_eq_app a,
    freeYonedaHomEquiv_eq_app b, CategoryTheory.Sheaf.Hom.add_app]
  rfl

open HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
private lemma globalRepresentative {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (R : InjectiveResolution (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)))
    (β : singularCochainSheafComplex ℤ (TopCat.of Y) ⟶ R.cocomplex)
    (hβ : constantsToSingularCochainSheafComplex ℤ (TopCat.of Y) ≫ β = R.ι)
    (z : (SC (TopCat.of Y)).cycles 2)
    (a : constZ (TopCat.of Y) ⟶ R.cocomplex.X 2)
    (ha : a ≫ R.cocomplex.d 2 3 = 0)
    (hs : let X := TopCat.of Y
          let i := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))
          constZHomEquiv _ a = (β.f 2).hom.app (op ⊤)
            ((toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X 2)).app
              (op ⊤) (ModuleCat.Hom.hom ((pullC i).f 2 ((SC X).iCycles 2 z))))) :
    SheafSingular.singularToConstantSheafCohomology n Y 2
      ((cochainModelComparison ℤ (TopCat.of Y) 2).inv ((SC (TopCat.of Y)).homologyπ 2 z)) =
      R.extMk a 3 rfl ha := by
  let X := TopCat.of Y
  let e := bettiHcCochainIso ℤ X
  let c := cyclesMap e.hom 2 z
  have hc : (cochainModelComparison ℤ X 2).inv ((SC X).homologyπ 2 z) =
      (SingularCochainComplex ℤ X).homologyπ 2 c := by
    rw [cochainModelComparison_eq_homologyMapIso]
    exact moduleCat_homologyMap_homologyπ e.hom 2 z
  obtain ⟨w, hw, hw'⟩ := cechDeRham_rawClass X 2 c
  let i := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))
  have hwc : (globalRawSingularCochainComplex ℤ X).iCycles 2 w =
      ModuleCat.Hom.hom ((pullC i).f 2 ((SC X).iCycles 2 z)) := by
    refine hw'.trans ?_
    have he : (SingularCochainComplex ℤ X).iCycles 2 c =
        ModuleCat.Hom.hom ((SC X).iCycles 2 z) :=
      (moduleCat_iCycles_cyclesMap_apply (SC X) 2 e.hom z).trans
        (bettiHcCochainIso_hom_f_apply ℤ X 2 _)
    rw [he]
    rfl
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  have : Γ.Additive := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive (X := X)
  let g := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).map β
  let t := topOpenToGlobalSingularCochainSheafComplex ℤ X
  let y := cyclesMap g 2 (cyclesMap t 2 w)
  have hy : ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).iCycles 2 y =
      constZHomEquiv _ a := by
    refine (ConcreteCategory.congr_hom (cyclesMap_i g 2) (cyclesMap t 2 w)).trans ?_
    rw [ConcreteCategory.comp_apply]
    have h := ConcreteCategory.congr_hom (cyclesMap_i t 2) w
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hwc] at h
    refine (congrArg (g.f 2) h).trans ?_
    have ht : t.f 2 =
        (toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X 2)).app (op ⊤) :=
      topOpenToGlobalSingularCochainSheafComplex_f ℤ (X := X) 2
    rw [ht]
    exact hs.symm
  obtain ⟨η, hη, hκ⟩ := (Classical.choose_spec
    (mathlib_sheaf_h_derived_sections.{0,0,0} (Opens.grothendieckTopology X) isTerminalTop)).1
  obtain ⟨v, hv, hext⟩ := compW_extMk_cyclesMk X _ η hκ _ R 2 a ha
  have hsing := cechDeRham_total_sheafKappa (n := n) Y R β hβ c
  erw [hc]
  refine AddEquiv.injective _ (hsing.trans (Eq.trans ?_ hext.symm))
  have hn : homologyMap g 2 (homologyMap t 2
      (ordinarySingularCohomologyEquivGlobalRaw ℤ X 2
        ((SingularCochainComplex ℤ X).homologyπ 2 c))) =
      ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).homologyπ 2 y := by
    rw [hw]
    exact (congrArg (homologyMap g 2)
      (ConcreteCategory.congr_hom (homologyπ_naturality t 2) w)).trans
        (ConcreteCategory.congr_hom (homologyπ_naturality g 2) (cyclesMap t 2 w))
  refine (congrArg (cechToSheafCohomologyComparison_globalSections_homology_iso X R 2).hom
    hn).trans ?_
  apply cechToSheafCohomologyComparison_globalSections_homology_iso_hom_homologyπ X R 2 y v
  refine hv.trans ?_
  rw [hη, hy]
  exact constZHomEquiv_comp a (R.cochainComplexXIso (2 : ℤ) 2 rfl).inv

set_option backward.isDefEq.respectTransparency false in
/-- A cochain realization of the singular comparison with values in an injective
resolution. A cochain on a space T can be pulled back along any map from an open to T. -/
@[blueprint "singular_resolution_representative"]
theorem singularResolutionRepresentative (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (R : InjectiveResolution (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ))) :
    let X := TopCat.of Y
    let ι : constZ X ⟶ TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) := (TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    ∃ Φ : ∀ (U : Opens X) (T : TopCat.{0}), (TopCat.of U ⟶ T) → ∀ k : ℕ,
        ((SC T).X k) →+ (freeYoneda U ⟶ R.cocomplex.X k),
      (∀ (U V : Opens X) (h : U ≤ V) (T T' : TopCat.{0}) (f : TopCat.of U ⟶ T)
        (g : TopCat.of V ⟶ T') (i : T ⟶ T'),
        f ≫ i = (Opens.toTopCat X).map (homOfLE h) ≫ g →
        ∀ (k : ℕ) (c : (SC T').X k),
          incl h ≫ Φ V T' g k c = Φ U T f k ((pullC i).f k c)) ∧
      (∀ (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (k : ℕ) (c : (SC T).X k),
        Φ U T f k c ≫ R.cocomplex.d k (k+1) = Φ U T f (k+1) ((SC T).d k (k+1) c)) ∧
      (∀ (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (z : (SC T).cycles 0) (m : ℤ),
        (∀ x : U, TauCeti.singularCohomologyZeroEval (f x) ((SC T).homologyπ 0 z) = m) →
        Φ U T f 0 ((SC T).iCycles 0 z) =
          (freeYonedaHomEquiv U (constZ X)).symm
            ((toSheafify (Opens.grothendieckTopology X)
              ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
                (op U) (ULift.up m)) ≫ ι ≫ R.ι₀) ∧
      (∀ (z : (SC X).cycles 2),
        let a := freeYonedaTopUnit (X := X) ≫
          Φ ⊤ X (TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)))
            2 ((SC X).iCycles 2 z)
        ∃ ha : a ≫ R.cocomplex.d 2 (2+1) = 0,
          SheafSingular.singularToConstantSheafCohomology n Y 2
            ((cochainModelComparison ℤ X 2).inv ((SC X).homologyπ 2 z)) =
            R.extMk a (2+1) rfl ha) := by
  intro X ι
  let J := Opens.grothendieckTopology X
  let K := singularCochainSheafComplex ℤ X
  let ε := constantsToSingularCochainSheafComplex ℤ X
  have hX := cechDeRham_total_sheafKappa_contractibleBasis (n := n) Y
  have hε : QuasiIso ε :=
    constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
  let β : K ⟶ R.cocomplex := InjectiveResolution.descOfQuasiIso (𝟙 _) R ε
  have hβ : ε ≫ β = R.ι := by
    refine (InjectiveResolution.ι_comp_descOfQuasiIso (𝟙 _) R ε).trans ?_
    exact (congrArg (· ≫ R.ι) ((CochainComplex.single₀ X.AbSheaf).map_id
      (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)))).trans (Category.id_comp _)
  let η (k : ℕ) := toSheafify J (singularCochainPresheaf ℤ X k)
  let Φ (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (k : ℕ) :
      ((SC T).X k) →+ (freeYoneda U ⟶ R.cocomplex.X k) :=
    AddMonoidHom.mk'
      (fun c => (freeYonedaHomEquiv U (K.X k)).symm
        ((η k).app (op U) (ModuleCat.Hom.hom ((pullC f).f k c))) ≫ β.f k)
      (by
        intro c c'
        rw [map_add]
        apply (freeYonedaHomEquiv U _).injective
        rw [fy_add]
        simp only [freeYonedaHomEquiv_comp, Equiv.apply_symm_apply]
        let b := ConcreteCategory.hom ((β.f k).hom.app (op U))
        let e := ConcreteCategory.hom ((η k).app (op U))
        let l (x : (SC T).X k) := ModuleCat.Hom.hom ((pullC f).f k x)
        exact (congrArg b (map_add e (l c) (l c'))).trans (map_add b _ _))
  have hΦ (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (k : ℕ) (c : (SC T).X k) :
      Φ U T f k c = (freeYonedaHomEquiv U (K.X k)).symm
        ((η k).app (op U) (ModuleCat.Hom.hom ((pullC f).f k c))) ≫ β.f k := rfl
  have hd (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (k : ℕ) (c : (SC T).X k) :
      Φ U T f k c ≫ R.cocomplex.d k (k+1) = Φ U T f (k+1) ((SC T).d k (k+1) c) := by
    rw [hΦ, hΦ, Category.assoc, β.comm, ← Category.assoc]
    apply congrArg (· ≫ β.f (k+1))
    apply (freeYonedaHomEquiv U _).injective
    rw [freeYonedaHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← HomologicalComplex.Hom.comm_apply]
    have e := congrArg (fun t => NatTrans.app t (op U))
      (toSheafify_naturality J (singularCochainCoboundary ℤ X k))
    rw [NatTrans.comp_app, NatTrans.comp_app] at e
    have ec := ConcreteCategory.congr_hom e (ModuleCat.Hom.hom ((pullC f).f k c))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at ec
    dsimp only [K]
    rw [singularCochainSheafComplex_d]
    exact ec.symm
  refine ⟨Φ, ?_, hd, ?_, ?_⟩
  · intro U V h T T' f g i hi k c
    rw [hΦ, hΦ, ← Category.assoc]
    apply congrArg (· ≫ β.f k)
    apply (freeYonedaHomEquiv U _).injective
    rw [freeYonedaHomEquiv_incl_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have he := ConcreteCategory.congr_hom
      ((η k).naturality (homOfLE h).op) (ModuleCat.Hom.hom ((pullC g).f k c))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
    refine he.symm.trans ?_
    have e := congrArg (fun j => (pullC j).f k c) hi
    simp only [TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply] at e
    rw [e]
    rfl
  · intro U T f z m hm
    have e : constantsToSingularCochainZeroSheaf ℤ X ≫ β.f 0 = R.ι₀ := by
      have e := congrArg (fun t => HomologicalComplex.Hom.f t 0) hβ
      dsimp only [ε, constantsToSingularCochainSheafComplex] at e
      rw [HomologicalComplex.comp_f, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
        R.ι_f_zero] at e
      exact e
    rw [hΦ, pullZeroConstant X U T f z m hm, ← e, ← Category.assoc ι, ← Category.assoc]
    apply congrArg (· ≫ β.f 0)
    apply (freeYonedaHomEquiv U _).injective
    rw [Equiv.apply_symm_apply, freeYonedaHomEquiv_comp, Equiv.apply_symm_apply]
    exact constantGerm X U m
  · intro z a
    have ha : a ≫ R.cocomplex.d 2 (2+1) = 0 := by
      dsimp only [a]
      rw [Category.assoc, hd, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero, comp_zero]
    refine ⟨ha, ?_⟩
    apply globalRepresentative (n := n) Y R β hβ z a ha
    dsimp only [a]
    rw [constZHomEquiv_comp, freeYonedaTopUnit, Equiv.apply_symm_apply,
      ← freeYonedaHomEquiv_comp, Category.id_comp, hΦ, freeYonedaHomEquiv_comp,
      Equiv.apply_symm_apply]
    rfl

end HodgeAtoms
