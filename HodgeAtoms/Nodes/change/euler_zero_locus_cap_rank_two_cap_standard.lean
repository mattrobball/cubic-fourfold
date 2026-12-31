module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard_bridge
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard_bridge_ulift
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard_comparison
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

/-- The Tau Ceti singular cap product of a lifted integral cohomology class with a lifted
integral homology class, transported to the standard homology model in degree `q`, equals
the standard cap product of the transported classes. The outputs are taken in degrees
`k - q` and `q`, which are `p` and `q` since `p + q = k`; the transported classes are cast
through those degree identifications. This is the integral cap-product model comparison in
full generality: the parent specializes it to the Euler class and the fundamental class. -/
@[blueprint "euler_zero_locus_cap_rank_two_cap_standard"]
theorem eulerZeroLocusCapRankTwoCapStandard (X : TopCat.{0}) (p q k : ℕ) (h : p + q = k)
    (a : X.singularCohomology ZZ ℤ ZZ p)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ZZ).obj X) :
    (TauCeti.uliftIntHomologyIso X q).hom
        ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q k h a).hom z) =
      standardCapCohomologyLinear ℤ X (k - q) q
        (Eq.mp (congrArg (fun k => (Cohomology ℤ X k : Type)) (by omega : p = k - q))
          ((cochainModelComparison ℤ X p).inv
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)))
        (Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
            (congrArg (fun j => Homology ℤ X j)
              (Nat.sub_add_cancel (by omega : q ≤ k)).symm))
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 X k
            ((TauCeti.uliftIntHomologyIso X k).hom z))) := by
  subst h
  have hk : p + q - q = p := Nat.add_sub_cancel_right p q
  have key : ∀ (m : ℕ) (hm : m = p) (A' : Cohomology ℤ X m) (Z' : Homology ℤ X (m + q)),
      A' = Eq.mp (congrArg (fun k => (Cohomology ℤ X k : Type)) hm.symm)
        ((cochainModelComparison ℤ X p).inv
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)) →
      Z' = Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
          (congrArg (fun j => Homology ℤ X j) (by omega : p + q = m + q)))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 X (p + q)
          ((TauCeti.uliftIntHomologyIso X (p + q)).hom z)) →
      (TauCeti.uliftIntHomologyIso X q).hom
          ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p + q) rfl a).hom z) =
        standardCapCohomologyLinear ℤ X m q A' Z' := by
    intro m hm A' Z' hA' hZ'
    subst m
    subst hA'
    subst hZ'
    obtain ⟨A, B, cochainScIso, hsimplex, hA, hcap, hB⟩ :=
      capCoefficientComparisonStrong ℤ X p q
    let α : Cohomology ℤ X p := (cochainModelComparison ℤ X p).inv
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)
    have hAα : A α =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a :=
      capStdAId X p a A cochainScIso hsimplex hA
    have hIsoEq : TauCeti.uliftIntIso =
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso := by
      apply CategoryTheory.Iso.ext
      ext y
      rw [TauCeti.uliftIntIso_hom_apply]
      simp
    have hcap' := hcap α z
    rw [hAα, ← hIsoEq] at hcap'
    haveI := CategoryTheory.Linear.subsingletonInt (ModuleCat.{0} ℤ)
    have hInst : (@ModuleCat.instLinear ℤ Int.instCommRing) =
        (inferInstance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) := Subsingleton.elim _ _
    have hEqCap : (X.singularCap ℤ (λ_ ZZ).inv
          ((ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom)
          p q (p + q) rfl
          ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom
            (congrArg (fun L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) =>
              @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ ℤ) X p) hInst)))
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a))).hom z =
        (X.singularCap ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
          p q (p + q) rfl
          ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom
            (congrArg (fun L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) =>
              @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ ℤ) X p) hInst)))
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a))).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
            TauCeti.uliftIntIso.hom).app X).hom z) := by
      have hu : TauCeti.uliftIntIso.hom ≫ (λ_ (ModuleCat.of ℤ ℤ)).inv =
          (λ_ ZZ).inv ≫ ((𝟙 (𝟙_ (ModuleCat.{0} ℤ))) ⊗ₘ TauCeti.uliftIntIso.hom) :=
        CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality TauCeti.uliftIntIso.hom
      have hμ : ((𝟙 (ModuleCat.of ℤ ℤ)) ▷ ZZ) ≫
            ((ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom) =
          (ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom ≫
            (𝟙 _) := by
        simp
      have h := TopCat.singularCap_coefficient_naturality X ℤ
        (λ_ (ModuleCat.of ℤ ℤ)).inv (λ_ ZZ).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
        ((ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom)
        (𝟙 _) TauCeti.uliftIntIso.hom TauCeti.uliftIntIso.hom (𝟙 _) (𝟙 _) hu hμ p q (p+q) rfl
        ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom
          (congrArg (fun L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) =>
            @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ ℤ) X p) hInst)))
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a))
      rw [TopCat.singularCohomologyChainCoefficientMap_id,
        ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id] at h
      have hz := ConcreteCategory.congr_hom h z
      simpa using hz
    have hBridge := capStdBridgeULift X p q a z
    have hmid0 := TopCat.singularCap_eqToHom (@ModuleCat.instLinear ℤ Int.instCommRing)
      (inferInstance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) hInst X (λ_ ZZ).inv
      ((ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom) p q (p + q) rfl
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)
    have hmid := ConcreteCategory.congr_hom hmid0 z
    have hmid2m := TopCat.singularCap_eqToHom
      (@ModuleCat.instLinear ℤ Int.instCommRing)
      (inferInstance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) hInst X
      (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)
    have hmid2 := congrArg (fun f => f.hom
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
        TauCeti.uliftIntIso.hom).app X).hom z)) hmid2m
    have hbridge2 : (X.singularCap ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
          p q (p+q) rfl
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
            TauCeti.uliftIntIso.hom).app X).hom z) =
        ((@TopCat.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ _ _ _ _ X ℤ _
          (@ModuleCat.instLinear ℤ Int.instCommRing)
          (@MonoidalPreadditive.monoidalLinearInt (ModuleCat.{0} ℤ) _ _ _ _
            (@ModuleCat.instLinear ℤ Int.instCommRing))
          (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom p q (p+q) rfl
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
            TauCeti.uliftIntIso.hom).app X).hom z)) := by
      have h' : (@ModuleCat.instLinear ℤ Int.instCommRing) =
          (@CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.{0} ℤ) _ _) :=
        Subsingleton.elim _ _
      have h1 := TopCat.singularCap_eqToHom (@ModuleCat.instLinear ℤ Int.instCommRing)
        (@CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.{0} ℤ) _ _) h' X
        (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom p q (p+q) rfl
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)
      have h2 := congrArg (fun f => f.hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
          TauCeti.uliftIntIso.hom).app X).hom z)) h1
      rw [← h2]
      congr 1
    have hBRHS : B (standardCapCohomologyLinear ℤ X p q α
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 X (p+q)
          ((TauCeti.uliftIntHomologyIso X (p+q)).hom z))) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
          TauCeti.uliftIntIso.hom).app X).hom
          ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z) :=
      hcap'.trans (hmid.symm.trans (hEqCap.trans (hmid2.trans (hbridge2.symm.trans hBridge.symm))))
    have hBLHS : B ((TauCeti.uliftIntHomologyIso X q).hom
          ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z)) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
          TauCeti.uliftIntIso.hom).app X).hom
          ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z) := by
      have h := hB ((TauCeti.uliftIntHomologyIso X q).hom
        ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z))
      erw [capStdGenChainId X q] at h
      have hinv : (TauCeti.uliftIntHomologyIso X q).inv.hom
          ((TauCeti.uliftIntHomologyIso X q).hom.hom
            ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z)) =
          ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z) :=
        ConcreteCategory.congr_hom (TauCeti.uliftIntHomologyIso X q).hom_inv_id _
      erw [hinv] at h
      have hmapspan : ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (1 : ℤ) ∘ₗ
          (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap) =
          TauCeti.uliftIntIso.hom := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rw [TauCeti.uliftIntIso_hom_apply]
        simp
      erw [hmapspan] at h
      exact h
    exact B.injective (hBLHS.trans hBRHS.symm)
  exact key _ hk _ _ rfl rfl
end HodgeAtoms
