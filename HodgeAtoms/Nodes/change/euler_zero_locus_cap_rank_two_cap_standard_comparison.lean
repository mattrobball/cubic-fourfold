module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Other.AlgebraicTopology.Singular.Cap.Naturality
import HodgeAtoms.Nodes.def.concept.poincare_dual.cap_coefficient_comparison
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import Other.AlgebraicTopology.Singular.CochainCohomologyEquiv
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.Int

@[expose] public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits MonoidalCategory Bundle

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- The strong cap-coefficient comparison isomorphism `A` agrees with the cochain model
comparison on the class transported from the lifted integral cochain model: applying `A` to
the inverse cochain-model transport of the homology-map transport of a lifted integral
class gives that transported class. -/
theorem capStdAId (X : TopCat.{0}) (p : ℕ) (a : X.singularCohomology ZZ ℤ ZZ p)
    (A : Cohomology ℤ X p ≃+ X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) p)
    (cochainScIso : (ModuleCat.restrictScalars (Int.castRingHom ℤ)).mapShortComplex.obj
        (((SingularChainComplex ℤ X).sc p).linearDual) ≅
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ)).sc p))
    (hsimplex : ∀ (g : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).X p)
        (σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk p))),
      (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          ModuleCat.ofHom (cochainScIso.inv.τ₂.hom g)).hom 1) =
        g.hom (((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1))
    (hA : ∀ α : Cohomology ℤ X p,
      A α = ((((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).symm ≪≫
        ShortComplex.homologyMapIso cochainScIso).hom.hom
        ((cochainCohomologyEquiv ℤ X p).symm α))) :
    A ((cochainModelComparison ℤ X p).inv
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a := by
  let α : Cohomology ℤ X p := (cochainModelComparison ℤ X p).inv
    ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)
  let T : ShortComplex (ModuleCat.{0} ℤ) :=
    ((SingularChainComplex ℤ X).sc p).linearDual
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
    ModuleCat.restrictScalars (Int.castRingHom ℤ)
  obtain ⟨φ, hφ⟩ :=
    ((SingularCochainComplex ℤ X).sc p).moduleCatHomologyClass_surjective α
  let φcyc : ((SingularCochainComplex ℤ X).sc p).cycles :=
    ((SingularCochainComplex ℤ X).sc p).moduleCatCyclesIso.inv.hom φ
  have hφπ : ((SingularCochainComplex ℤ X).sc p).homologyπ.hom φcyc = α := by
    have h1 := ((SingularCochainComplex ℤ X).sc p).moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
    have h2 : ((SingularCochainComplex ℤ X).sc p).moduleCatCyclesIso.inv ≫
          ((SingularCochainComplex ℤ X).sc p).homologyπ =
        ((SingularCochainComplex ℤ X).sc p).moduleCatLeftHomologyData.π ≫
          ((SingularCochainComplex ℤ X).sc p).moduleCatHomologyIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h1
    have h3 := ConcreteCategory.congr_hom h2 φ
    change ((SingularCochainComplex ℤ X).sc p).homologyπ.hom φcyc =
      ((SingularCochainComplex ℤ X).sc p).moduleCatHomologyClass φ at h3
    exact h3.trans hφ
  have hdualπ : (T).homologyπ.hom
      ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
        (SingularChainComplex ℤ X) p).hom).hom φcyc) =
      (cochainCohomologyEquiv ℤ X p).symm α := by
    have heq : (cochainCohomologyEquiv ℤ X p).symm α =
        (ShortComplex.homologyMapIso (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p)).hom.hom α := rfl
    rw [heq, ← hφπ, ShortComplex.homologyMapIso_hom]
    exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality _) φcyc).symm
  have hpi_map : (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
    let hh := T.leftHomologyData
    exact (congrArg ((T.map F).homologyπ ≫ ·)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq hh F))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ F.map hh.homologyIso.inv) (hh.map F).homologyπ_comp_homologyIso_hom).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((hh.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
        ((congrArg F.map hh.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ F.map T.homologyπ)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq hh F)).symm
  let φτ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).sc p).cycles :=
    (ShortComplex.cyclesMap cochainScIso.hom).hom
      (((T).mapCyclesIso
          F).inv.hom
        ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p).hom).hom φcyc))
  have hAπ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).sc p).homologyπ.hom φτ = A α := by
    have hcomp :
        (T.mapCyclesIso F).inv ≫
          ShortComplex.cyclesMap cochainScIso.hom ≫
          ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℤ)).sc p).homologyπ =
        F.map
            (T).homologyπ ≫
          ((T.mapHomologyIso F).symm ≪≫
            ShortComplex.homologyMapIso cochainScIso).hom := by
      rw [← ShortComplex.homologyπ_naturality cochainScIso.hom, ← Category.assoc]
      have h2 : (T.mapCyclesIso F).inv ≫
            ((T).map
              F).homologyπ =
          F.map
              (T).homologyπ ≫
            (T.mapHomologyIso F).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hpi_map
      change ((T.mapCyclesIso F).inv ≫
            ((T).map
              F).homologyπ) ≫
          ShortComplex.homologyMap cochainScIso.hom =
        F.map
            (T).homologyπ ≫
          ((T.mapHomologyIso F).symm ≪≫
            ShortComplex.homologyMapIso cochainScIso).hom
      rw [h2, Category.assoc]
      rfl
    have h3 := ConcreteCategory.congr_hom hcomp
      ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
        (SingularChainComplex ℤ X) p).hom).hom φcyc)
    change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℤ)).sc p).homologyπ.hom φτ =
        ((T.mapHomologyIso F).symm ≪≫
          ShortComplex.homologyMapIso cochainScIso).hom.hom
        ((T).homologyπ.hom
          ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).hom).hom φcyc)) at h3
    rw [h3, hdualπ, hA α]
  have hAi : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).sc p).iCycles.hom φτ =
      cochainScIso.hom.τ₂.hom
        ((F.map
          (T).iCycles).hom
          ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).hom).hom φcyc)) := by
    have hcomp2 :
        (T.mapCyclesIso F).inv ≫
          ShortComplex.cyclesMap cochainScIso.hom ≫
          ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℤ)).sc p).iCycles =
        F.map
            (T).iCycles ≫
          cochainScIso.hom.τ₂ := by
      rw [ShortComplex.cyclesMap_i, ← Category.assoc]
      have h2 : (T.mapCyclesIso F).inv ≫
            ((T).map
              F).iCycles =
          F.map
            (T).iCycles := by
        rw [Iso.inv_comp_eq]
        exact ((T).mapCyclesIso_hom_iCycles
          F).symm
      rw [h2]
    have h3 := ConcreteCategory.congr_hom hcomp2
      ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
        (SingularChainComplex ℤ X) p).hom).hom φcyc)
    exact h3
  let ψ : (SingularCochainComplex ℤ X).X p :=
    ((SingularCochainComplex ℤ X).sc p).iCycles.hom φcyc
  have h1betti : (bettiHcCochainIso ℤ X).hom.f p
      ((bettiHcCochainIso ℤ X).symm.hom.f p ψ) = ψ := by
    have hh := ConcreteCategory.congr_hom
      (congrArg (fun f : AlgebraicTopology.Singular.SingularCochainComplex ℤ X ⟶
          AlgebraicTopology.Singular.SingularCochainComplex ℤ X => f.f p)
        (bettiHcCochainIso ℤ X).inv_hom_id) ψ
    exact hh
  let ψmor : (SingularChainComplex ℤ X).X p ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (X := (SingularChainComplex ℤ X).X p) (Y := ModuleCat.of ℤ ℤ) ψ
  have hψmor : ψmor = (bettiHcCochainIso ℤ X).symm.hom.f p ψ := by
    have e1 : (bettiHcCochainIso ℤ X).hom.f p ψmor = ψ :=
      bettiHcCochainIso_hom_f_apply ℤ X p _
    have hinj : Function.Injective ((bettiHcCochainIso ℤ X).hom.f p) :=
      (ModuleCat.homLinearEquiv (S := ℤ)
        (M := (SingularChainComplex ℤ X).X p) (N := ModuleCat.of ℤ ℤ)).injective
    exact hinj (e1.trans h1betti.symm)
  have hMπ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).sc p).homologyπ.hom
      ((HomologicalComplex.cyclesMap (bettiHcCochainIso ℤ X).symm.hom p).hom φcyc) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a := by
    have hmodel : (cochainModelComparison ℤ X p).hom α =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a := by
      exact ConcreteCategory.congr_hom (cochainModelComparison ℤ X p).inv_hom_id _
    rw [← hmodel, ← hφπ, cochainModelComparison_eq_homologyMapIso,
      HomologicalComplex.homologyMapIso_hom]
    exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality _) φcyc).symm
  have hcycle : φτ =
      (HomologicalComplex.cyclesMap (bettiHcCochainIso ℤ X).symm.hom p).hom φcyc := by
    refine HomologicalComplex.moduleCat_iCycles_injective (K := X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ)) (n := p) ?_
    erw [ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (bettiHcCochainIso ℤ X).symm.hom p) φcyc]
    erw [hAi]
    have hΨ : cochainScIso.inv.τ₂.hom
        (cochainScIso.hom.τ₂.hom
          ((F.map
            (T).iCycles).hom
            ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
              (SingularChainComplex ℤ X) p).hom).hom φcyc))) =
        (F.map
          (T).iCycles).hom
          ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).hom).hom φcyc) :=
      ConcreteCategory.congr_hom
        (congrArg (fun f => f.τ₂) cochainScIso.hom_inv_id) _
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have hr : r = r • (1 : ℤ) := by simp
    rw [hr, map_smul, map_smul]
    congr 1
    erw [← hsimplex _ σ]
    erw [hΨ]
    erw [← hψmor]
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    have hφψ : ((F.map T.iCycles).hom
        ((ShortComplex.cyclesMap (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p).hom).hom φcyc)) = ψ := by
      have hFmap : ∀ {M N : ModuleCat.{0} ℤ} (f : M ⟶ N), (F.map f).hom = f.hom :=
        fun f => rfl
      rw [hFmap]
      erw [ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i _) φcyc]
      exact rfl
    rw [hφψ]
    rw [show ψmor = ModuleCat.ofHom ψ from rfl]
    congr 1
  rw [← hAπ, hcycle, hMπ]

/-- The general change of chain coefficients at the identity ring homomorphism on ℤ is
the identity on integral singular homology. -/
theorem capStdGenChainId (X : TopCat.{0}) (j : ℕ) (y : Homology ℤ X j) :
    (generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 X j y = y := by
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
    ModuleCat.restrictScalars (Int.castRingHom ℤ)
  have h1 := (generalChainCoefficientChange.2.1 (Int.castRingHom ℤ)).2.2.2.2.2.2.2.2.2.2.1 X j
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h1
  rw [h1]
  let Tj : ShortComplex (ModuleCat.{0} ℤ) :=
    ((SingularChainComplex ℤ X).sc j)
  obtain ⟨φ, hφ⟩ :=
    Tj.moduleCatHomologyClass_surjective y
  let cyc : Tj.cycles :=
    Tj.moduleCatCyclesIso.inv.hom φ
  have hcycπ : Tj.homologyπ.hom cyc = y := by
    have hh1 := Tj.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
    have hh2 : Tj.moduleCatCyclesIso.inv ≫
          Tj.homologyπ =
        Tj.moduleCatLeftHomologyData.π ≫
          Tj.moduleCatHomologyIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hh1
    have hh3 := ConcreteCategory.congr_hom hh2 φ
    change Tj.homologyπ.hom cyc =
      Tj.moduleCatHomologyClass φ at hh3
    exact hh3.trans hφ
  rw [← hcycπ]
  have hcf : ∀ x : ((SingularChainComplex ℤ X).X j),
      (((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X).f j).hom x = x := by
    intro x
    have hmor : ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X).f j =
        𝟙 ((SingularChainComplex ℤ X).X j) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X).f j).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom r) =
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom r
      rw [(generalChainCoefficientChange.2.1 (Int.castRingHom ℤ)).2.2.2.1 X j σ r]
      rfl
    rw [hmor]
    rfl
  have hpi_map_j : (Tj.map F).homologyπ ≫ (Tj.mapHomologyIso F).hom =
      (Tj.mapCyclesIso F).hom ≫ F.map Tj.homologyπ := by
    let hh := Tj.leftHomologyData
    exact (congrArg ((Tj.map F).homologyπ ≫ ·)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq hh F))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ F.map hh.homologyIso.inv) (hh.map F).homologyπ_comp_homologyIso_hom).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((hh.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
        ((congrArg F.map hh.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ F.map Tj.homologyπ)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq hh F)).symm
  have hmap : (HomologicalComplex.homologyMap
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) j).hom
      (Tj.homologyπ.hom cyc) =
      (Tj.map F).homologyπ.hom
        ((ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc) :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality _) cyc
  have hmap2 : (Tj.mapHomologyIso F).hom.hom
      (((Tj.map F).homologyπ).hom
        ((ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc)) =
      Tj.homologyπ.hom
        ((Tj.mapCyclesIso F).hom.hom
          ((ShortComplex.cyclesMap
            ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
              ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc)) :=
    ConcreteCategory.congr_hom hpi_map_j
      ((ShortComplex.cyclesMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc)
  have hcycEq : ((Tj.mapCyclesIso F).hom.hom
        ((ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc)) = cyc := by
    refine HomologicalComplex.moduleCat_iCycles_injective (K := SingularChainComplex ℤ X) (n := j) ?_
    erw [ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (S := Tj) (F := F))
      ((ShortComplex.cyclesMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j).map
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X))).hom cyc)]
    erw [ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i _) cyc]
    exact hcf _
  show (Tj.mapHomologyIso F).hom.hom
      ((HomologicalComplex.homologyMap
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) j).hom
        (Tj.homologyπ.hom cyc)) = Tj.homologyπ.hom cyc
  rw [hmap, hmap2, hcycEq]

end HodgeAtoms
