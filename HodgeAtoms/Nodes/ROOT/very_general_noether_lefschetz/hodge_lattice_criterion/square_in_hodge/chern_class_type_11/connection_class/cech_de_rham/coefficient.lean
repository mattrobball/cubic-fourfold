module

public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

public section

open CategoryTheory HomologicalComplex Opposite AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The integer-to-complex comparison has a representative obtained by casting
the value of the original integral cocycle on each simplex. -/
theorem cechDeRham_coefficient (X : TopCat.{0}) (n : ℕ)
    (c : (SingularCochainComplex ℤ X).cycles n) :
    let K := TopCat.toSSet.obj X
    let M := ModuleCat.of ℂ ℂ
    let L := (K.chainComplex M).linearYonedaObj ℂ M
    ∃ w : L.cycles n,
      (integerToComplexCohomology X n).hom
        ((cochainModelComparison ℤ X n).hom ((SingularCochainComplex ℤ X).homologyπ n c)) =
          L.homologyπ n w ∧
      ∀ σ : K.obj (op (SimplexCategory.mk n)),
        TauCeti.cochainValuesEquiv ℂ M K n (L.iCycles n w) σ =
          ((TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) K n
            ((bettiHcCochainIso ℤ X).inv.f n
              ((SingularCochainComplex ℤ X).iCycles n c)) σ : ℤ) : ℂ) := by
  intro K M L
  let F := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
  let B := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B' := ModuleCat.of ℂ (ULift.{0} ℂ)
  let D := X.singularCochainComplex B ℤ B
  let D' := X.singularCochainComplex B' ℂ B'
  let J := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj D'
  let i := (bettiHcCochainIso ℤ X).inv
  let e := (singularCochainULiftIso ℤ X).1
  let f := (singularCoefficientChange (Int.castRingHom ℂ) X).1.1
  let g := (singularCochainULiftIso ℂ X).1.hom
  let a := cyclesMap i n c
  let b : D.cycles n := cyclesMap e.inv n a
  let u : J.cycles n := cyclesMap f n b
  let v : D'.cycles n := ((D'.sc n).mapCyclesIso F).hom u
  let w : L.cycles n := cyclesMap g n v
  refine ⟨w, ?_, ?_⟩
  · have ha : (cochainModelComparison ℤ X n).hom
        ((SingularCochainComplex ℤ X).homologyπ n c) =
        (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n a := by
      rw [cochainModelComparison_eq_homologyMapIso]
      exact ConcreteCategory.congr_hom (homologyπ_naturality i n) c
    have hb : HomologicalComplex.homologyMap e.inv n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n a) =
        D.homologyπ n b := ConcreteCategory.congr_hom (homologyπ_naturality e.inv n) a
    have hu : HomologicalComplex.homologyMap f n (D.homologyπ n b) = J.homologyπ n u :=
      ConcreteCategory.congr_hom (homologyπ_naturality f n) b
    have hv : ((D'.sc n).mapHomologyIso F).hom (J.homologyπ n u) = D'.homologyπ n v :=
      ConcreteCategory.congr_hom ((Stacks.CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom (D'.sc n)) F) u
    rw [ha, integerToComplexCohomology_apply, (singularCoefficientChange (Int.castRingHom ℂ) X).2.2]
    change HomologicalComplex.homologyMap g n (((D'.sc n).mapHomologyIso F).hom
      (HomologicalComplex.homologyMap f n (HomologicalComplex.homologyMap e.inv n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n a)))) = _
    rw [hb, hu, hv]
    exact ConcreteCategory.congr_hom (homologyπ_naturality g n) v
  · intro σ
    let z := i.f n ((SingularCochainComplex ℤ X).iCycles n c)
    let x := e.inv.f n z
    have hb : D.iCycles n b = x := by
      refine (ConcreteCategory.congr_hom (cyclesMap_i e.inv n) a).trans ?_
      exact congrArg (fun r => e.inv.f n r) (ConcreteCategory.congr_hom (cyclesMap_i i n) c)
    have hv : D'.iCycles n v = f.f n x := by
      refine (ConcreteCategory.congr_hom ((D'.sc n).mapCyclesIso_hom_iCycles F) u).trans ?_
      exact (ConcreteCategory.congr_hom (cyclesMap_i f n) b).trans
        (congrArg (fun r => f.f n r) hb)
    have hw : L.iCycles n w = g.f n (f.f n x) :=
      (ConcreteCategory.congr_hom (cyclesMap_i g n) v).trans (congrArg (fun r => g.f n r) hv)
    have hz : e.hom.f n x = z := by
      dsimp only [x]
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.inv_hom_id, id_f]
      exact ConcreteCategory.id_apply _
    rw [hw, TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
    refine ((singularCochainULiftIso ℂ X).2 n (f.f n x) σ).trans ?_
    refine ((singularCoefficientChange (Int.castRingHom ℂ) X).2.1 n x σ).trans ?_
    have h : (K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ z).hom 1 =
        ((K.ιChainComplex (R := B) σ ≫ x).hom (ULift.up 1)).down := by
      refine Eq.trans ?_ ((singularCochainULiftIso ℤ X).2 n x σ)
      exact congrArg (fun r => (K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ r).hom 1) hz.symm
    exact congrArg (Int.castRingHom ℂ) h.symm

end HodgeAtoms
