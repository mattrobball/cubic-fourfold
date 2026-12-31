module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_eq_ulift_int_singular_homology_iso
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open scoped Simplicial

-- Use the module linearity also used by the integral cochain comparison and the Thom class.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- A relative class admits rationalization compatible with forgetting support and
evaluation on standard complex local classes in every complex dimension. The two local
classes are the integral and rational instances
`AlgebraicTopology.Singular.standardComplexLocalClass ℤ p` and
`AlgebraicTopology.Singular.standardComplexLocalClass ℚ p`, each transported by
`relativeHomologyTauCetiIso` for its own coefficients before evaluation. -/
@[blueprint "relative_rational_pairing_complex_line"]
theorem relative_rational_pairing_complex_line (P : TopPair.{0}) (p : ℕ)
    (a : P.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * p)) :
    ∃ b : P.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p),
      P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p) b =
        (integralCoefficientMap P.fst (2 * p)).hom
          (P.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * p) a) ∧
      ∀ g : puncturedPair ℂ p ⟶ P,
        ((puncturedPair ℂ p).singularKronecker ℚ (2 * p)
            (TopPair.singularCohomologyMap g (2 * p) b)).hom
            ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (2 * p)).hom
              (standardComplexLocalClass ℚ p)) =
          (((puncturedPair ℂ p).singularKronecker ℤ (2 * p)
            (TopPair.singularCohomologyMap g (2 * p) a)).hom
            ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ p) (2 * p)).hom
              (standardComplexLocalClass ℤ p)) : ℚ) := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  let b : P.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p) :=
    ((singularRelativeCoefficientChange φ P).1.2 (2 * p)).hom
      (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a)
  -- Forgetting supports commutes with the inverse ULift comparison.
  have hπlift : P.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * p) ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) (2 * p)).mapIso
          (singularCochainULiftIso ℤ P.fst).1).inv =
      (singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv ≫
        P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * p) := by
    let L := (singularCochainPairULiftIso ℤ ℤ P).inv
    let A := (singularCochainULiftIso ℤ P.fst).1
    let π := (P.singularCochainComplexShortComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).f
    let π' := (P.singularCochainComplexShortComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).f
    have h : (L ≫ π') ≫ A.hom = π := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      let z : (P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X i ⟶
          ModuleCat.of ℤ (ULift.{0} ℤ) := (L.f i).hom f
      exact ((singularCochainULiftIso ℤ P.fst).2 i
        ((P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f i ≫ z) σ).trans
        (singularCochainPairULiftIso_inv_eval ℤ P i f σ)
    have h' : π ≫ A.inv = L ≫ π' := by
      rw [← h, Category.assoc, A.hom_inv_id, Category.comp_id]
    rw [singularCohomologyPairULiftIso_inv_eq]
    exact (HomologicalComplex.homologyMap_comp π A.inv (2 * p)).symm.trans
      ((congrArg (fun f ↦ HomologicalComplex.homologyMap f (2 * p)) h').trans
        (HomologicalComplex.homologyMap_comp L π' (2 * p)))
  -- The rationalization is compatible with forgetting supports.
  have hπ : P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p) b =
      (integralCoefficientMap P.fst (2 * p)).hom
        (P.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * p) a) := by
    have hInt : integralCoefficientMap P.fst (2 * p) =
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)
            (2 * p)).mapIso (singularCochainULiftIso ℤ P.fst).1).inv ≫
          ((singularCoefficientChange φ P.fst).1.2 (2 * p) ≫
            (ModuleCat.restrictScalars φ).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
                  (2 * p)).mapIso (singularCochainULiftIso ℚ P.fst).1).hom) := by
      have h1 : (((P.fst.singularCochainComplex (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ))).sc (2 * p)).mapHomologyIso
            (ModuleCat.restrictScalars φ)).hom ≫
          (ModuleCat.restrictScalars φ).map
            (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ P.fst).1.hom (2 * p)) =
          HomologicalComplex.homologyMap
            (((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).map
              (singularCochainULiftIso ℚ P.fst).1.hom) (2 * p) ≫
            (((P.fst.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ)).sc (2 * p)).mapHomologyIso
              (ModuleCat.restrictScalars φ)).hom :=
        (ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
            (2 * p)).map (singularCochainULiftIso ℚ P.fst).1.hom)
          (ModuleCat.restrictScalars φ)).symm
      rw [integralCoefficientMap_eq]
      simp only [HomologicalComplex.homologyMap_comp, Functor.mapIso_inv, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map]
      rw [(singularCoefficientChange φ P.fst).2.2 (2 * p)]
      simp only [Category.assoc]
      rw [← h1]
    have hrelπ := ConcreteCategory.congr_hom
      (singularRelativeCoefficientChange_singularCohomologyπ φ P (2 * p))
      (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a)
    have hlift := ConcreteCategory.congr_hom hπlift a
    simp only [ModuleCat.comp_apply] at hrelπ hlift
    have e1 : P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p) b =
        (((singularRelativeCoefficientChange φ P).1.2 (2 * p) ≫
            (ModuleCat.restrictScalars φ).map
              (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p))).hom
          (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a)) := by
      simp [b]
    have e2 : (((singularRelativeCoefficientChange φ P).1.2 (2 * p) ≫
            (ModuleCat.restrictScalars φ).map
              (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p))).hom
          (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a)) =
        (((singularCoefficientChange φ P.fst).1.2 (2 * p) ≫
            (ModuleCat.restrictScalars φ).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
                  (2 * p)).mapIso (singularCochainULiftIso ℚ P.fst).1).hom).hom
          (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * p)
            (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a))) := by
      simp only [ModuleCat.comp_apply]
      exact hrelπ.symm
    have e3 : (((singularCoefficientChange φ P.fst).1.2 (2 * p) ≫
            (ModuleCat.restrictScalars φ).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
                  (2 * p)).mapIso (singularCochainULiftIso ℚ P.fst).1).hom).hom
          (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * p)
            (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a))) =
        (integralCoefficientMap P.fst (2 * p)).hom
          (P.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * p) a) := by
      rw [hInt]
      simp only [ModuleCat.comp_apply]
      rw [← hlift]
    exact e1.trans (e2.trans e3)
  -- Kronecker evaluation commutes with the ULift comparison.
  have hKronU : ∀ (X : TopPair.{0}) (n : ℕ)
      (α : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
      (z : ↥(X.singularHomology (ModuleCat.of ℤ ℤ) n)),
      (X.singularKronecker ℤ n α).hom z =
        ((X.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ n
          (((singularCohomologyPairULiftIso ℤ ℤ X n).inv).hom α)).hom
          (((TopPair.uliftIntSingularHomologyIso X n).inv).hom z)).down := by
    intro X n α z
    let BZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : BU ≅ BZ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let b := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.hom).app
      (TopPair.toSSetPair.obj X)
    let b' := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.inv).app
      (TopPair.toSSetPair.obj X)
    obtain ⟨φc, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularCochainComplex BZ ℤ BZ).homologyπ n)).1 inferInstance α
    obtain ⟨ζc, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularChainComplex BZ).homologyπ n)).1 inferInstance z
    have hα : (((singularCohomologyPairULiftIso ℤ ℤ X n).inv).hom
          (((X.singularCochainComplex BZ ℤ BZ).homologyπ n).hom φc)) =
        (((X.singularCochainComplex BU ℤ BU).homologyπ n).hom
          ((HomologicalComplex.cyclesMap (singularCochainPairULiftIso ℤ ℤ X).inv n).hom φc)) := by
      rw [singularCohomologyPairULiftIso_inv_eq]
      have h := congrArg (fun g => g.hom φc)
        (HomologicalComplex.homologyπ_naturality (singularCochainPairULiftIso ℤ ℤ X).inv n)
      simpa only [ModuleCat.comp_apply] using h
    have hmap : ∀ w, (((TopPair.uliftIntSingularHomologyIso X n).inv).hom w) =
        (HomologicalComplex.homologyMap b' n).hom w := by
      intro w
      have heq : e = TauCeti.uliftIntIso := by
        apply Iso.ext
        ext y
        exact (TauCeti.uliftIntIso_hom_apply y).symm
      have hc1 : X.singularHomologyCoefficientMap e.inv n ≫
            (TopPair.uliftIntSingularHomologyIso X n).hom = 𝟙 _ := by
        rw [heq, TopPair.uliftIntSingularHomologyIso_hom,
          ← TopPair.singularHomologyCoefficientMap_comp,
          TauCeti.uliftIntIso.inv_hom_id, TopPair.singularHomologyCoefficientMap_id]
      rw [TopPair.singularHomologyCoefficientMap_def] at hc1
      have hc1w : ((TopPair.uliftIntSingularHomologyIso X n).hom).hom
          ((HomologicalComplex.homologyMap b' n).hom w) = w := by
        have h := congrArg (fun g => g.hom w) hc1
        simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h
      have hc2w : ((TopPair.uliftIntSingularHomologyIso X n).hom).hom
          (((TopPair.uliftIntSingularHomologyIso X n).inv).hom w) = w := by
        have h := congrArg (fun g => g.hom w)
          (Iso.inv_hom_id (TopPair.uliftIntSingularHomologyIso X n))
        simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h
      apply (TopPair.uliftIntSingularHomologyIso X n).toLinearEquiv.injective
      exact hc2w.trans hc1w.symm
    have hζ : (((TopPair.uliftIntSingularHomologyIso X n).inv).hom
          (((X.singularChainComplex BZ).homologyπ n).hom ζc)) =
        (((X.singularChainComplex BU).homologyπ n).hom
          ((HomologicalComplex.cyclesMap b' n).hom ζc)) := by
      rw [hmap]
      have h := congrArg (fun g => g.hom ζc)
        (HomologicalComplex.homologyπ_naturality b' n)
      simpa only [ModuleCat.comp_apply] using h
    rw [hα, hζ]
    have hαreg : (((X.singularCochainComplex BZ ℤ BZ).homologyπ n).hom φc) =
        ((singularCohomologyPairULiftIso ℤ ℤ X n).hom
          (((X.singularCochainComplex BU ℤ BU).homologyπ n).hom
            ((HomologicalComplex.cyclesMap (singularCochainPairULiftIso ℤ ℤ X).inv n).hom φc))) := by
      rw [← hα]
      have h := congrArg (fun g => g.hom
          (((X.singularCochainComplex BZ ℤ BZ).homologyπ n).hom φc))
        (Iso.inv_hom_id (singularCohomologyPairULiftIso ℤ ℤ X n))
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h.symm
    rw [hαreg, singularCohomologyPairULiftIso_hom_eq_value_chain]
    simp only [ModuleCat.comp_apply]
    have hchain : ∀ (β : X.singularCohomology BU ℤ BZ n) (w : ↥(X.singularHomology BZ n)),
        (X.singularKronecker ℤ n (X.singularCohomologyChainCoefficientMap ℤ BZ e.inv n β)).hom w =
          (X.singularKronecker (R := BU) (M := BZ) ℤ n β).hom
            ((HomologicalComplex.homologyMap b' n).hom w) := by
      intro β w
      have h := TauCeti.ChainComplex.kronecker_naturality (k := ℤ) (Y := BZ) b' n β
      rw [TopPair.singularKronecker_def, TopPair.singularKronecker_def]
      have h2 := congrArg (fun g => g.hom w) h
      simp only [ModuleCat.comp_apply] at h2
      exact h2
    rw [hchain, TopPair.singularKronecker_singularCohomologyValueMap]
    simp only [ModuleCat.comp_apply]
    rw [← hmap, hζ]
    have hehom : ∀ y : ULift.{0} ℤ,
        (((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom).hom y) = y.down :=
      fun y => rfl
    exact hehom _
  -- Coefficient change on homology sends the integral standard class to the rational one.
  have hstd : ((HomologicalComplex.homologyMap
        (SSetPair.restrictScalarsChainMap φ
          (ModuleCat.uliftUnitToRestrictScalars φ)
          (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (2 * p) ≫
      ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc (2 * p)).mapHomologyIso
        (ModuleCat.restrictScalars φ)).hom).hom
      (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (2 * p)).inv).hom
        (standardComplexLocalClass ℤ p))) =
      (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (2 * p)).hom
        (standardComplexLocalClass ℚ p) := by
    have hHC : ∀ (R : Type) [CommRing R], standardComplexLocalClass R p =
        (Nat.mul_comm p 2) ▸ (((relativeHomologyFunctor R (p * 2)).map
          (standardComplexRealPairIso p).inv).hom (standardLocalClass R (p * 2))) := by
      intro R _
      simp [standardComplexLocalClass, standardComplexRealRelativeHomologyIso]
    have hcastHom : ∀ {m n : ℕ} (h : m = n) {R : Type} [CommRing R] {Y : TopPair.{0}}
        (x : AlgebraicTopology.Singular.RelativeHomology R Y m),
        (relativeHomologyTauCetiIso R Y n).hom (h ▸ x) =
          h ▸ ((relativeHomologyTauCetiIso R Y m).hom x) := by
      intro m n h R _ Y x
      cases h
      rfl
    have hcastULift : ∀ {m n : ℕ} (h : m = n)
        (x : AlgebraicTopology.Singular.RelativeHomology ℤ (puncturedPair ℂ p) m),
        ((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) n).inv).hom (h ▸ x) =
          h ▸ (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) m).inv).hom x) := by
      intro m n h x
      cases h
      rfl
    have hcastCoeff : ∀ {m n : ℕ} (h : m = n)
        (x : ↥((puncturedPair ℂ p).singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) m)),
        ((HomologicalComplex.homologyMap
            (SSetPair.restrictScalarsChainMap φ
              (ModuleCat.uliftUnitToRestrictScalars φ)
              (TopPair.toSSetPair.obj (puncturedPair ℂ p))) n ≫
          ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc n).mapHomologyIso
            (ModuleCat.restrictScalars φ)).hom).hom (h ▸ x) =
          h ▸ (((HomologicalComplex.homologyMap
            (SSetPair.restrictScalarsChainMap φ
              (ModuleCat.uliftUnitToRestrictScalars φ)
              (TopPair.toSSetPair.obj (puncturedPair ℂ p))) m ≫
          ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc m).mapHomologyIso
            (ModuleCat.restrictScalars φ)).hom).hom x))) := by
      intro m n h x
      cases h
      rfl
    have hstd_d : ((HomologicalComplex.homologyMap
          (SSetPair.restrictScalarsChainMap φ
            (ModuleCat.uliftUnitToRestrictScalars φ)
            (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2) ≫
        ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc (p * 2)).mapHomologyIso
          (ModuleCat.restrictScalars φ)).hom).hom
        (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).inv).hom
          (((relativeHomologyFunctor ℤ (p * 2)).map
            (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))))) =
        (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (p * 2)).hom
          (((relativeHomologyFunctor ℚ (p * 2)).map
            (standardComplexRealPairIso p).inv).hom (standardLocalClass ℚ (p * 2))) := by
      let cocIso : ∀ (R : Type) [CommRing R] (Y : TopPair.{0}),
          (relativeChainFunctor R).obj Y ≅
            (TopPair.toSSetPair.obj Y).chainComplex (ModuleCat.of R R) :=
        fun R _ Y => IsColimit.coconePointUniqueUpToIso
          (cokernelIsCokernel
            (SSet.chainComplexMap (TopPair.toSSetPair.obj Y).hom (ModuleCat.of R R)))
          (Y.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R))
      have hrelTau : ∀ (R : Type) [CommRing R] (Y : TopPair.{0}) (m : ℕ),
          (relativeHomologyTauCetiIso R Y m).hom =
            HomologicalComplex.homologyMap (cocIso R Y).hom m :=
        fun R _ Y m => rfl
      let σC : (TopCat.toSSet.obj (puncturedPair ℂ p).fst) _⦋p * 2⦌ :=
        (TopCat.toSSet.map (TopPair.Hom.fst (standardComplexRealPairIso p).symm.hom)).app
          (Opposite.op (SimplexCategory.mk (p * 2))) (standardSingularSimplex (p * 2))
      have hζR : ∀ (R : Type) [CommRing R],
          (standardLocalCycle R (p * 2) ≫
              HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
            ((puncturedPair ℝ (p * 2)).singularChainComplex (ModuleCat.of R R)).iCycles (p * 2) =
          (TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
              (R := ModuleCat.of R R) (standardSingularSimplex (p * 2)) ≫
            ((puncturedPair ℝ (p * 2)).singularChainComplexπ (ModuleCat.of R R)).f (p * 2) := by
        intro R _
        have hcoc : relativeChainProjection R (puncturedPair ℝ (p * 2)) ≫
              (cocIso R (puncturedPair ℝ (p * 2))).hom =
            (puncturedPair ℝ (p * 2)).singularChainComplexπ (ModuleCat.of R R) :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
            ((puncturedPair ℝ (p * 2)).isColimitCokernelCoforkSingularChainComplex
              (ModuleCat.of R R)) WalkingParallelPair.one
        have hcoc_f := congrArg (fun φ => φ.f (p * 2)) hcoc
        have hlift : standardLocalCycle R (p * 2) ≫
              (standardLocalRelativeChainComplex R (p * 2)).iCycles (p * 2) =
            standardLocalChain R (p * 2) :=
          HomologicalComplex.liftCycles_i _ _ _ _ _
        calc (standardLocalCycle R (p * 2) ≫
                HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
              ((puncturedPair ℝ (p * 2)).singularChainComplex
                (ModuleCat.of R R)).iCycles (p * 2) =
            standardLocalCycle R (p * 2) ≫
              ((standardLocalRelativeChainComplex R (p * 2)).iCycles (p * 2) ≫
                (cocIso R (puncturedPair ℝ (p * 2))).hom.f (p * 2)) := by
              rw [Category.assoc, HomologicalComplex.cyclesMap_i]
          _ = standardLocalChain R (p * 2) ≫
                (cocIso R (puncturedPair ℝ (p * 2))).hom.f (p * 2) := by
              rw [← Category.assoc, hlift]
          _ = (TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
                (R := ModuleCat.of R R) (standardSingularSimplex (p * 2)) ≫
              ((puncturedPair ℝ (p * 2)).singularChainComplexπ
                (ModuleCat.of R R)).f (p * 2) := by
              simp only [standardLocalChain, standardLocalProjection,
                standardAmbientSimplexChain]
              exact (Category.assoc _ _ _).trans
                (congrArg ((TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
                  (standardSingularSimplex (p * 2)) ≫ ·) hcoc_f)
      have hζC : ∀ (R : Type) [CommRing R],
          ((standardLocalCycle R (p * 2) ≫
              HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
            HomologicalComplex.cyclesMap
              (SSetPair.chainComplexMap (TopPair.toSSetPair.map
                (standardComplexRealPairIso p).inv) (ModuleCat.of R R)) (p * 2)) ≫
            ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of R R)).iCycles (p * 2) =
          (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
              (R := ModuleCat.of R R) σC ≫
            ((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of R R)).f (p * 2) := by
        intro R _
        have hπnat : ((puncturedPair ℝ (p * 2)).singularChainComplexπ
              (ModuleCat.of R R)).f (p * 2) ≫
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of R R)).f (p * 2) =
          (SSet.chainComplexMap (TopCat.toSSet.map
              (TopPair.Hom.fst (standardComplexRealPairIso p).inv))
            (ModuleCat.of R R)).f (p * 2) ≫
            ((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of R R)).f (p * 2) :=
          (congrArg (fun φ => φ.f (p * 2))
            (TopPair.singularChainComplexπ_pair_naturality
              (standardComplexRealPairIso p).inv (ModuleCat.of R R))).symm
        have hι : (TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
              (R := ModuleCat.of R R) (standardSingularSimplex (p * 2)) ≫
            (SSet.chainComplexMap (TopCat.toSSet.map
              (TopPair.Hom.fst (standardComplexRealPairIso p).inv))
              (ModuleCat.of R R)).f (p * 2) =
          (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
            (R := ModuleCat.of R R) σC :=
          SSet.ι_chainComplexMap_f _ _ _ _ _
        calc ((standardLocalCycle R (p * 2) ≫
                HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
              HomologicalComplex.cyclesMap
                (SSetPair.chainComplexMap (TopPair.toSSetPair.map
                  (standardComplexRealPairIso p).inv) (ModuleCat.of R R)) (p * 2)) ≫
            ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of R R)).iCycles (p * 2) =
          ((standardLocalCycle R (p * 2) ≫
                HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
              ((puncturedPair ℝ (p * 2)).singularChainComplex
                (ModuleCat.of R R)).iCycles (p * 2)) ≫
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of R R)).f (p * 2) := by
              rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i,
                ← Category.assoc]
              rfl
          _ = ((TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
                (R := ModuleCat.of R R) (standardSingularSimplex (p * 2)) ≫
              ((puncturedPair ℝ (p * 2)).singularChainComplexπ
                (ModuleCat.of R R)).f (p * 2)) ≫
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of R R)).f (p * 2) :=
              congrArg (· ≫ (SSetPair.chainComplexMap (TopPair.toSSetPair.map
                (standardComplexRealPairIso p).inv) (ModuleCat.of R R)).f (p * 2)) (hζR R)
          _ = (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                (R := ModuleCat.of R R) σC ≫
              ((puncturedPair ℂ p).singularChainComplexπ
                (ModuleCat.of R R)).f (p * 2) :=
              (Category.assoc _ _ _).trans
                ((congrArg ((TopCat.toSSet.obj (puncturedPair ℝ (p * 2)).fst).ιChainComplex
                    (R := ModuleCat.of R R) (standardSingularSimplex (p * 2)) ≫ ·) hπnat).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ ((puncturedPair ℂ p).singularChainComplexπ
                      (ModuleCat.of R R)).f (p * 2)) hι)))
      have hτR : ∀ (R : Type) [CommRing R],
          (relativeHomologyTauCetiIso R (puncturedPair ℂ p) (p * 2)).hom
              (((relativeHomologyFunctor R (p * 2)).map
                (standardComplexRealPairIso p).inv).hom (standardLocalClass R (p * 2))) =
            (((puncturedPair ℂ p).singularChainComplex (ModuleCat.of R R)).homologyπ (p * 2)).hom
              (((standardLocalCycle R (p * 2) ≫
                  HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
                HomologicalComplex.cyclesMap
                  (SSetPair.chainComplexMap (TopPair.toSSetPair.map
                    (standardComplexRealPairIso p).inv) (ModuleCat.of R R)) (p * 2)).hom 1) := by
        intro R _
        have hnat := congrArg (fun g => g.hom (standardLocalClass R (p * 2)))
          (relativeHomologyTauCetiIso_naturality R (standardComplexRealPairIso p).inv (p * 2))
        simp only [ModuleCat.comp_apply] at hnat
        rw [hnat]
        have hreal : (relativeHomologyTauCetiIso R (puncturedPair ℝ (p * 2)) (p * 2)).hom
              (standardLocalClass R (p * 2)) =
            (((puncturedPair ℝ (p * 2)).singularChainComplex
              (ModuleCat.of R R)).homologyπ (p * 2)).hom
              (((standardLocalCycle R (p * 2) ≫
                  HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom
                    (p * 2)).hom 1)) := by
          have h := congrArg (fun g => g.hom ((standardLocalCycle R (p * 2)).hom 1))
            (HomologicalComplex.homologyπ_naturality
              (cocIso R (puncturedPair ℝ (p * 2))).hom (p * 2))
          simp only [ModuleCat.comp_apply] at h
          rw [hrelTau]
          simp only [standardLocalClass, ModuleCat.comp_apply]
          exact h
        rw [hreal]
        have hsmap : TopPair.singularHomologyMap (standardComplexRealPairIso p).inv
              (ModuleCat.of R R) (p * 2) =
            HomologicalComplex.homologyMap
              (SSetPair.chainComplexMap (TopPair.toSSetPair.map
                (standardComplexRealPairIso p).inv) (ModuleCat.of R R)) (p * 2) := rfl
        rw [hsmap]
        have h := congrArg (fun g => g.hom
            (((standardLocalCycle R (p * 2) ≫
                HomologicalComplex.cyclesMap (cocIso R (puncturedPair ℝ (p * 2))).hom
                  (p * 2)).hom 1)))
          (HomologicalComplex.homologyπ_naturality
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of R R)) (p * 2))
        simp only [ModuleCat.comp_apply] at h ⊢
        exact h
      let e : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
      let chainmap : ∀ {M N : ModuleCat.{0} ℤ} (ψ : M ⟶ N),
          (puncturedPair ℂ p).singularChainComplex M ⟶
            (puncturedPair ℂ p).singularChainComplex N :=
        fun ψ => ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map ψ).app
          (TopPair.toSSetPair.obj (puncturedPair ℂ p))
      let ζZ : ModuleCat.of ℤ ℤ ⟶
          ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℤ ℤ)).cycles (p * 2) :=
        (standardLocalCycle ℤ (p * 2) ≫
            HomologicalComplex.cyclesMap (cocIso ℤ (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
          HomologicalComplex.cyclesMap
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of ℤ ℤ)) (p * 2)
      let ζQ : ModuleCat.of ℚ ℚ ⟶
          ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).cycles (p * 2) :=
        (standardLocalCycle ℚ (p * 2) ≫
            HomologicalComplex.cyclesMap (cocIso ℚ (puncturedPair ℝ (p * 2))).hom (p * 2)) ≫
          HomologicalComplex.cyclesMap
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map
              (standardComplexRealPairIso p).inv) (ModuleCat.of ℚ ℚ)) (p * 2)
      let ζU : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶
          ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles (p * 2) :=
        e.hom ≫ ζZ ≫ HomologicalComplex.cyclesMap (chainmap e.inv) (p * 2)
      have hζU : ζU ≫
          ((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (p * 2) =
        (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
            (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σC ≫
          ((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p * 2) := by
        have h1 : ζZ ≫ ((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℤ ℤ)).iCycles (p * 2) =
            (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) σC ≫
              ((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f (p * 2) :=
          hζC ℤ
        have hπnat : ((puncturedPair ℂ p).singularChainComplexπ
              (ModuleCat.of ℤ ℤ)).f (p * 2) ≫ (chainmap e.inv).f (p * 2) =
            (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map
              e.inv).app (puncturedPair ℂ p).fst).f (p * 2) ≫
              ((puncturedPair ℂ p).singularChainComplexπ
                (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p * 2) := by
          have h := (puncturedPair ℂ p).singularChainComplexπ_coefficient_naturality e.inv
          have hf := congrArg (fun φ => φ.f (p * 2)) h
          simp only [HomologicalComplex.comp_f] at hf
          exact hf.symm
        have hι : (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) σC ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.inv).app
              (TopCat.toSSet.obj (puncturedPair ℂ p).fst)).f (p * 2) =
          e.inv ≫ (TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
            (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σC :=
          SSet.ιChainComplex_chainComplexFunctor_map_app_f e.inv σC
        show (e.hom ≫ ζZ ≫ HomologicalComplex.cyclesMap (chainmap e.inv) (p * 2)) ≫
            ((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (p * 2) = _
        rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i,
          ← Category.assoc, ← Category.assoc,
          Category.assoc e.hom ζZ
            (((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℤ ℤ)).iCycles (p * 2)), h1,
          Category.assoc e.hom
            ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) σC ≫
            ((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f (p * 2))
            ((chainmap e.inv).f (p * 2)),
          Category.assoc
            ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) σC)
            (((puncturedPair ℂ p).singularChainComplexπ (ModuleCat.of ℤ ℤ)).f (p * 2))
            ((chainmap e.inv).f (p * 2))]
        exact (congrArg (e.hom ≫ ·)
          ((congrArg ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) σC ≫ ·) hπnat).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ ((puncturedPair ℂ p).singularChainComplexπ
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p * 2)) hι).trans
                (Category.assoc _ _ _))))).trans
          (by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]; rfl)
      have hτU : ((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).inv).hom
            (((relativeHomologyFunctor ℤ (p * 2)).map
              (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))) =
          (((puncturedPair ℂ p).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p * 2)).hom
            (ζU.hom (ULift.up 1)) := by
        apply (relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).toLinearEquiv.injective
        have hULiftHom : (relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).hom =
            HomologicalComplex.homologyMap (chainmap e.hom) (p * 2) ≫
              (relativeHomologyTauCetiIso ℤ (puncturedPair ℂ p) (p * 2)).inv := by
          unfold relativeHomologyULiftIntegralIso
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
            HomologicalComplex.homologyFunctor_map]
          congr 1
          apply congrArg (HomologicalComplex.homologyMap · (p * 2))
          simp [e]
          rfl
        have h1 : ((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).hom).hom
              (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).inv).hom
                (((relativeHomologyFunctor ℤ (p * 2)).map
                  (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2)))) =
            (((relativeHomologyFunctor ℤ (p * 2)).map
              (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))) := by
          have h := congrArg (fun g => g.hom
              (((relativeHomologyFunctor ℤ (p * 2)).map
                (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))))
            (Iso.inv_hom_id (relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)))
          simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h
        have h2 : ((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (p * 2)).hom).hom
              ((((puncturedPair ℂ p).singularChainComplex
                (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p * 2)).hom (ζU.hom (ULift.up 1))) =
            (((relativeHomologyFunctor ℤ (p * 2)).map
              (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))) := by
          rw [hULiftHom]
          simp only [ModuleCat.comp_apply]
          have hnat := congrArg (fun g => g.hom (ζU.hom (ULift.up 1)))
            (HomologicalComplex.homologyπ_naturality (chainmap e.hom) (p * 2))
          simp only [ModuleCat.comp_apply] at hnat
          rw [hnat]
          have hcyc : (HomologicalComplex.cyclesMap (chainmap e.hom) (p * 2)).hom
                (ζU.hom (ULift.up 1)) = ζZ.hom 1 := by
            have hm : ζU ≫ HomologicalComplex.cyclesMap (chainmap e.hom) (p * 2) =
                e.hom ≫ ζZ := by
              show (e.hom ≫ ζZ ≫ HomologicalComplex.cyclesMap (chainmap e.inv) (p * 2)) ≫
                  HomologicalComplex.cyclesMap (chainmap e.hom) (p * 2) = e.hom ≫ ζZ
              rw [Category.assoc, Category.assoc, ← HomologicalComplex.cyclesMap_comp]
              have hch : chainmap e.inv ≫ chainmap e.hom = 𝟙 _ := by
                show ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.inv).app
                      (TopPair.toSSetPair.obj (puncturedPair ℂ p)) ≫
                    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.hom).app
                      (TopPair.toSSetPair.obj (puncturedPair ℂ p)) = _
                rw [← NatTrans.comp_app, ← Functor.map_comp, e.inv_hom_id]
                simp
              rw [hch]
              simp
            have h := congrArg (fun g => g.hom (ULift.up 1)) hm
            exact h
          rw [hcyc, ← hτR ℤ]
          have h := congrArg (fun g => g.hom
              (((relativeHomologyFunctor ℤ (p * 2)).map
                (standardComplexRealPairIso p).inv).hom (standardLocalClass ℤ (p * 2))))
            (Iso.hom_inv_id (relativeHomologyTauCetiIso ℤ (puncturedPair ℂ p) (p * 2)))
          simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h
        exact h1.trans h2.symm
      have hcoeff : ((HomologicalComplex.homologyMap
            (SSetPair.restrictScalarsChainMap φ
              (ModuleCat.uliftUnitToRestrictScalars φ)
              (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2) ≫
          ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc (p * 2)).mapHomologyIso
            (ModuleCat.restrictScalars φ)).hom).hom
          ((((puncturedPair ℂ p).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p * 2)).hom
            (ζU.hom (ULift.up 1))) =
          (((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).homologyπ (p * 2)).hom
            (ζQ.hom 1)) := by
        set cc : ↥(((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℚ ℚ)).cycles (p * 2)) :=
            ((((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℚ ℚ)).sc (p * 2)).mapCyclesIso
              (ModuleCat.restrictScalars φ)).hom.hom
              ((HomologicalComplex.cyclesMap
                (SSetPair.restrictScalarsChainMap φ
                  (ModuleCat.uliftUnitToRestrictScalars φ)
                  (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2)).hom
                (ζU.hom (ULift.up 1))) with hccdef
        have hcoeffπ : ((HomologicalComplex.homologyMap
              (SSetPair.restrictScalarsChainMap φ
                (ModuleCat.uliftUnitToRestrictScalars φ)
                (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2) ≫
            ((((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc (p * 2)).mapHomologyIso
              (ModuleCat.restrictScalars φ)).hom).hom
            ((((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p * 2)).hom (ζU.hom (ULift.up 1))) =
          (((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).homologyπ (p * 2)).hom cc) := by
          have G : ∀ S : ShortComplex (ModuleCat.{0} ℚ),
              (S.map (ModuleCat.restrictScalars φ)).homologyπ ≫
                (S.mapHomologyIso (ModuleCat.restrictScalars φ)).hom =
              (S.mapCyclesIso (ModuleCat.restrictScalars φ)).hom ≫
                (ModuleCat.restrictScalars φ).map S.homologyπ :=
            fun S => CategoryTheory.ShortComplex.homologyπ_mapHomologyIso_hom S _
          have e1 := congrArg (fun g => g.hom (ζU.hom (ULift.up 1)))
            (HomologicalComplex.homologyπ_naturality
              (SSetPair.restrictScalarsChainMap φ
                (ModuleCat.uliftUnitToRestrictScalars φ)
                (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2))
          have e2 := congrArg (fun g => g.hom
              ((HomologicalComplex.cyclesMap
                (SSetPair.restrictScalarsChainMap φ
                  (ModuleCat.uliftUnitToRestrictScalars φ)
                  (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2)).hom
                (ζU.hom (ULift.up 1))))
            (G (((puncturedPair ℂ p).singularChainComplex (ModuleCat.of ℚ ℚ)).sc (p * 2)))
          simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at e1 e2
          simp only [ModuleCat.comp_apply]
          rw [e1]
          exact e2.trans (by rw [hccdef]; rfl)
        have hcycQ : cc = ζQ.hom 1 := by
          apply (ModuleCat.mono_iff_injective
            ((((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℚ ℚ)).sc (p * 2)).iCycles)).mp inferInstance
          rw [hccdef]
          have e := congrArg (fun g => g.hom
              ((HomologicalComplex.cyclesMap
                (SSetPair.restrictScalarsChainMap φ
                  (ModuleCat.uliftUnitToRestrictScalars φ)
                  (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2)).hom
                (ζU.hom (ULift.up 1))))
            ((((puncturedPair ℂ p).singularChainComplex
              (ModuleCat.of ℚ ℚ)).sc (p * 2)).mapCyclesIso_hom_iCycles
              (ModuleCat.restrictScalars φ))
          have e' := congrArg (fun g => g.hom (ζU.hom (ULift.up 1)))
            (HomologicalComplex.cyclesMap_i
              (SSetPair.restrictScalarsChainMap φ
                (ModuleCat.uliftUnitToRestrictScalars φ)
                (TopPair.toSSetPair.obj (puncturedPair ℂ p))) (p * 2))
          simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at e e'
          rw [e.trans e']
          have hζU1 : (((puncturedPair ℂ p).singularChainComplex
                (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (p * 2)).hom
                (ζU.hom (ULift.up 1)) =
              ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                  (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σC ≫
                ((puncturedPair ℂ p).singularChainComplexπ
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p * 2)).hom (ULift.up 1) := by
            have h := congrArg (fun g => g.hom (ULift.up 1)) hζU
            simp only [ModuleCat.comp_apply] at h ⊢
            exact h
          have hζQ1 : ((((puncturedPair ℂ p).singularChainComplex
                (ModuleCat.of ℚ ℚ)).sc (p * 2)).iCycles).hom (ζQ.hom 1) =
              ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                  (R := ModuleCat.of ℚ ℚ) σC ≫
                ((puncturedPair ℂ p).singularChainComplexπ
                  (ModuleCat.of ℚ ℚ)).f (p * 2)).hom 1 := by
            have h := congrArg (fun g => g.hom 1) (hζC ℚ)
            simp only [ModuleCat.comp_apply] at h
            exact h
          rw [hζU1, hζQ1]
          have hchain : ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σC ≫
              ((puncturedPair ℂ p).singularChainComplexπ
                (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p * 2)) ≫
              (SSetPair.restrictScalarsChainMap φ
                (ModuleCat.uliftUnitToRestrictScalars φ)
                (TopPair.toSSetPair.obj (puncturedPair ℂ p))).f (p * 2) =
            (ModuleCat.uliftUnitToRestrictScalars φ) ≫
              (ModuleCat.restrictScalars φ).map
                ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                  (R := ModuleCat.of ℚ ℚ) σC ≫
                ((puncturedPair ℂ p).singularChainComplexπ
                  (ModuleCat.of ℚ ℚ)).f (p * 2)) :=
              (Category.assoc _ _ _).trans
                ((congrArg ((TopCat.toSSet.obj (puncturedPair ℂ p).fst).ιChainComplex
                      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σC ≫ ·)
                    (SSetPair.chainComplexπ_f_restrictScalarsChainMap_f φ
                      (ModuleCat.uliftUnitToRestrictScalars φ)
                      (TopPair.toSSetPair.obj (puncturedPair ℂ p)) (p * 2))).trans
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ (ModuleCat.restrictScalars φ).map
                        (((puncturedPair ℂ p).singularChainComplexπ
                          (ModuleCat.of ℚ ℚ)).f (p * 2)))
                      (SSet.ιChainComplex_restrictScalarsChainMap_f φ
                        (ModuleCat.uliftUnitToRestrictScalars φ)
                        (TopCat.toSSet.obj (puncturedPair ℂ p).fst) σC)).trans
                      ((Category.assoc _ _ _).trans
                        (congrArg ((ModuleCat.uliftUnitToRestrictScalars φ) ≫ ·)
                          (Functor.map_comp _ _ _).symm)))))
          have hch := congrArg (fun g => g.hom (ULift.up 1)) hchain
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
            ModuleCat.restrictScalars.map_apply] at hch
          have hg : (ModuleCat.uliftUnitToRestrictScalars φ).hom (ULift.up 1) = (1 : ℚ) := by
            rw [ModuleCat.uliftUnitToRestrictScalars_apply]
            rfl
          rw [hg] at hch
          exact hch
        rw [hcoeffπ, hcycQ]
      rw [hτU, hτR ℚ]
      exact hcoeff
    rw [hHC ℤ, hcastULift (Nat.mul_comm p 2), hcastCoeff (Nat.mul_comm p 2), hstd_d]
    exact (hcastHom (Nat.mul_comm p 2)
      (x := ((relativeHomologyFunctor ℚ (p * 2)).map
        (standardComplexRealPairIso p).inv).hom (standardLocalClass ℚ (p * 2)))).symm.trans
      (congrArg (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (2 * p)).hom (hHC ℚ).symm)
  refine ⟨b, hπ, fun g => ?_⟩
  have hnat : ((singularRelativeCoefficientChange φ (puncturedPair ℂ p)).1.2 (2 * p)).hom
        (TopPair.singularCohomologyMap g (2 * p)
          (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a)) =
      TopPair.singularCohomologyMap g (2 * p) b :=
    singularRelativeCoefficientChange_singularCohomologyMap_apply φ g (2 * p) _
  have h2 : TopPair.singularCohomologyMap g (2 * p)
        (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a) =
      (((singularCohomologyPairULiftIso ℤ ℤ (puncturedPair ℂ p) (2 * p)).inv).hom
        (TopPair.singularCohomologyMap g (2 * p) a)) := by
    have h := ConcreteCategory.congr_hom
      (singularCohomologyPairULiftIso_inv_naturality ℤ g (2 * p)) a
    simp only [ModuleCat.comp_apply] at h
    exact h.symm
  have hK := singularKronecker_singularRelativeCoefficientChange φ (puncturedPair ℂ p) (2 * p)
    (TopPair.singularCohomologyMap g (2 * p)
      (((singularCohomologyPairULiftIso ℤ ℤ P (2 * p)).inv).hom a))
    (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (2 * p)).inv).hom
      (standardComplexLocalClass ℤ p))
  rw [hnat, hstd] at hK
  rw [hK]
  have hU := hKronU (puncturedPair ℂ p) (2 * p)
    (TopPair.singularCohomologyMap g (2 * p) a)
    ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ p) (2 * p)).hom
      (standardComplexLocalClass ℤ p))
  rw [← h2] at hU
  have hτ : ((TopPair.uliftIntSingularHomologyIso (puncturedPair ℂ p) (2 * p)).inv).hom
        ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ p) (2 * p)).hom
          (standardComplexLocalClass ℤ p)) =
      (((relativeHomologyULiftIntegralIso (puncturedPair ℂ p) (2 * p)).inv).hom
        (standardComplexLocalClass ℤ p)) := by
    have h := congrArg Iso.inv
      (relativeHomologyULiftIntegralIso_eq_uliftIntSingularHomologyIso
        (puncturedPair ℂ p) (2 * p))
    simp only [Iso.trans_inv, Iso.symm_inv] at h
    rw [h]
    rfl
  rw [hτ] at hU
  rw [← hU]
  rfl

end HodgeAtoms
