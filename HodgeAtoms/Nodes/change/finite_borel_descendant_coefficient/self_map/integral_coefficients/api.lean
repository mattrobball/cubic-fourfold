module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import Mathlib.Algebra.Category.ModuleCat.EpiMono

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class
import TauCeti.Geometry.Manifold.PullbackGroupoid

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

theorem qToCHomology_generalChainCoefficientChange
    (X : TopCat.{0}) (n : ℕ) (z : Homology ℤ X n) :
    qToCHomology X n
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X n z) =
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 X n z := by
  have aux {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k')
      (D : ChainComplex (ModuleCat.{0} k) ℕ) (D' : ChainComplex (ModuleCat.{0} k') ℕ)
      (p : D ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj D') (u : (D.sc n).cycles) :
      ∃ w : (D'.sc n).cycles, (D'.sc n).iCycles.hom w = (p.f n).hom ((D.sc n).iCycles.hom u) ∧
        (HomologicalComplex.homologyMap p n ≫
          ((D'.sc n).mapHomologyIso (ModuleCat.restrictScalars φ)).hom).hom
          ((D.sc n).homologyπ.hom u) = (D'.sc n).homologyπ.hom w := by
    let R := ModuleCat.restrictScalars φ
    refine ⟨((D'.sc n).mapCyclesIso R).hom.hom
      ((HomologicalComplex.cyclesMap p n).hom u), ?_, ?_⟩
    · have h1 : HomologicalComplex.cyclesMap p n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
          R.map (D'.sc n).iCycles = (D.sc n).iCycles ≫ p.f n :=
        (congrArg (fun g => HomologicalComplex.cyclesMap p n ≫ g)
          ((D'.sc n).mapCyclesIso_hom_iCycles R)).trans (HomologicalComplex.cyclesMap_i p n)
      exact congrArg (fun g => g.hom u) h1
    · have h2 : (D.sc n).homologyπ ≫ HomologicalComplex.homologyMap p n ≫
          ((D'.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap p n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
          R.map (D'.sc n).homologyπ :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun g => g ≫ ((D'.sc n).mapHomologyIso R).hom)
            (HomologicalComplex.homologyπ_naturality p n)).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun g => HomologicalComplex.cyclesMap p n ≫ g)
                (ShortComplex.homologyπ_mapHomologyIso_hom (D'.sc n) R))))
      exact congrArg (fun g => g.hom u) h2
  let Z := SingularChainComplex ℤ X
  let Q := SingularChainComplex ℚ X
  let C := SingularChainComplex ℂ X
  let f := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.1 X
  let g := (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 X
  have chain (a : Z.X n) : qToCChainGroup X n ((f.f n).hom a) = (g.f n).hom a := by
    let linear {A B : ModuleCat.{0} ℤ} (l : A →+ B) : A ⟶ B :=
      ModuleCat.ofHom { toFun := l
                        map_add' := map_add l
                        map_smul' := fun r x => by
                          simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul l ℤ ℤ r x }
    let h : Z.X n ⟶ ModuleCat.of ℤ (C.X n) :=
      linear ((qToCChainGroup X n).toAddMonoidHom.comp (f.f n).hom.toAddMonoidHom)
    let j : Z.X n ⟶ ModuleCat.of ℤ (C.X n) := linear (g.f n).hom.toAddMonoidHom
    have e : h = j := by
      apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X)
      intro σ
      ext
      have hq := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.1 X n σ 1
      have hc := (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1 X n σ 1
      refine (congrArg (qToCChainGroup X n) hq).trans ?_
      refine (qToCChainGroup_iota X n σ _).trans ?_
      simp only [map_one] at hc ⊢
      exact hc.symm
    exact congrArg (fun l => l.hom a) e
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (Z.sc n).homologyπ).mp inferInstance z
  obtain ⟨v, hv, hv'⟩ := aux (Int.castRingHom ℚ) Z Q f u
  obtain ⟨w, hw, hw'⟩ := aux (Int.castRingHom ℂ) Z C g u
  obtain ⟨w', hw₁, hw₁'⟩ := aux (algebraMap ℚ ℂ) Q C (qToCChainMap X) v
  have he : w' = w := by
    apply (ModuleCat.mono_iff_injective (C.sc n).iCycles).mp inferInstance
    exact hw₁.trans ((congrArg (qToCChainGroup X n) hv).trans
      ((chain _).trans hw.symm))
  have spec (R : Type) [CommRing R] :=
    (generalChainCoefficientChange.2.1 (Int.castRingHom R)).2.2.2.2.2.2.2.2.2.2.1 X n
  rw [spec ℚ, spec ℂ]
  simp only [Iso.symm_inv, Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  exact (congrArg (qToCHomology X n) hv').trans
    (hw₁'.trans ((congrArg (C.sc n).homologyπ.hom he).trans hw'.symm))

open AlgebraicGeometry TauCeti
open scoped Manifold ContDiff

theorem rationalFundamentalClass_complex_diffeomorph
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (d : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (ComplexPoint Y) M ω) :
    letI := complexChartRealCharts n M
    homologyMap ℂ (2 * n) (TopCat.ofHom d.toHomeomorph.toContinuousMap)
        (qToCHomology _ (2 * n) (rationalFundamentalClass n Y)) =
      coefficientFundamentalClass ℂ (2 * n) M (complexChartTauOrientationData n M) := by
  let := complexChartRealCharts n M
  let hY := analytic_manifold_orientation_fundamental_class n Y
  let := hY.1.2.2.1
  let z := (uliftIntHomologyIso (TopCat.of M) (2 * n)).hom
    ((complexChartTauOrientationData n M).fundamentalClass (Module.finrank_fin_fun ℝ))
  let e := d.symm.toHomeomorph
  let g := TopCat.ofHom e.toContinuousMap
  let f := TopCat.ofHom d.toHomeomorph.toContinuousMap
  have he : hY.2.2.2.exists.choose = homologyMap ℤ (2 * n) g z := by
    refine hY.2.2.2.unique hY.2.2.2.exists.choose_spec ?_
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    intro φ hφ hy
    let p : pointComplementPair x ⟶ pointComplementPair (e x) :=
      TopPair.ofSubsetHom g (fun _ hz heq => hz (e.injective heq))
    have h := congrArg (fun a => HomologicalComplex.homologyMap a (2 * n))
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) p)
    simp only [HomologicalComplex.homologyMap_comp] at h
    refine (ConcreteCategory.congr_hom h z).symm.trans ?_
    refine (congrArg (relativeHomologyMap ℤ (2 * n) p)
      (complexChartTauOrientationData_spec n _ x (e.transOpenPartialHomeomorph φ)
        (d.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hφ) hy)).trans ?_
    exact chartLocalClass_homeomorph n e φ x hy
  have hgf : g ≫ f = 𝟙 (TopCat.of M) := by
    ext x
    exact d.apply_symm_apply x
  have hpush : homologyMap ℤ (2 * n) f hY.2.2.2.exists.choose = z := by
    rw [he]
    have h := homologyMap_comp ℤ (2 * n) g f
    rw [hgf, homologyMap_id] at h
    exact DFunLike.congr_fun h.symm z
  rw [rationalFundamentalClass_eq_analytic_orientation, qToCHomology_generalChainCoefficientChange,
    coefficientFundamentalClass_value]
  have hnat := (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact (hnat _ _ f (2 * n) hY.2.2.2.exists.choose).symm.trans
    (congrArg ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 _ (2 * n)) hpush)

end HodgeAtoms
