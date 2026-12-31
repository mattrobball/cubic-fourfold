module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

private theorem coeffChange_cycle_step (T : TopCat.{0})
    {k k' : Type} [CommRing k] [CommRing k'] (ρ : k →+* k')
    (w : (T.singularCochainComplex (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k))).cycles 2) :
    let DU (R : Type) [CommRing R] :=
      T.singularCochainComplex (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R))
    ∃ w' : (DU k').cycles 2,
      ((singularCoefficientChange.{0} ρ T).1.2 2).hom
        ((HomologicalComplex.homologyπ (DU k) 2).hom w) =
        (HomologicalComplex.homologyπ (DU k') 2).hom w' ∧
      ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
        ((SSet.ιChainComplex (R := ModuleCat.of k' (ULift.{0} k')) (TopCat.toSSet.obj T) σ ≫
          (((DU k').sc 2).iCycles.hom w')).hom (ULift.up 1)).down =
        ρ ((SSet.ιChainComplex (R := ModuleCat.of k (ULift.{0} k)) (TopCat.toSSet.obj T) σ ≫
          (((DU k).sc 2).iCycles.hom w)).hom (ULift.up 1)).down := by
  intro DU
  let R := ModuleCat.restrictScalars.{0} ρ
  let φ := (singularCoefficientChange.{0} ρ T).1.1
  let w' : (DU k').cycles 2 :=
    (((DU k').sc 2).mapCyclesIso R).hom.hom ((HomologicalComplex.cyclesMap φ 2).hom w)
  refine ⟨w', ?_, ?_⟩
  · have h2 : (singularCoefficientChange.{0} ρ T).1.2 2 =
        HomologicalComplex.homologyMap φ 2 ≫ (((DU k').sc 2).mapHomologyIso R).hom :=
      (singularCoefficientChange.{0} ρ T).2.2 2
    have h1 : HomologicalComplex.homologyπ (DU k) 2 ≫
          HomologicalComplex.homologyMap φ 2 ≫ (((DU k').sc 2).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap φ 2 ≫ (((DU k').sc 2).mapCyclesIso R).hom ≫
          R.map (HomologicalComplex.homologyπ (DU k') 2) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ (((DU k').sc 2).mapHomologyIso R).hom)
          (HomologicalComplex.homologyπ_naturality φ 2)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun g => HomologicalComplex.cyclesMap φ 2 ≫ g)
              (ShortComplex.homologyπ_mapHomologyIso_hom ((DU k').sc 2) R))))
    rw [h2]
    exact congrArg (fun g => g.hom w) h1
  · intro σ
    have hw' : (((DU k').sc 2).iCycles).hom w' = (φ.f 2).hom ((((DU k).sc 2).iCycles).hom w) := by
      have h1 : (((DU k').sc 2).iCycles).hom w' =
          ((((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (DU k')).sc 2).iCycles).hom
            ((HomologicalComplex.cyclesMap φ 2).hom w) :=
        congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap φ 2).hom w))
          (((DU k').sc 2).mapCyclesIso_hom_iCycles R)
      have h2 : ((((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (DU k')).sc 2).iCycles).hom
            ((HomologicalComplex.cyclesMap φ 2).hom w) =
          (φ.f 2).hom ((((DU k).sc 2).iCycles).hom w) :=
        congrArg (fun g => g.hom w) (HomologicalComplex.cyclesMap_i φ 2)
      exact h1.trans h2
    rw [hw']
    exact (singularCoefficientChange.{0} ρ T).2.1 2 ((((DU k).sc 2).iCycles).hom w) σ

private theorem uliftCycleExtComplex (T : TopCat.{0})
    (w₁ w₂ : (T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ))).cycles 2)
    (hEq : ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
      ((SSet.ιChainComplex (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.toSSet.obj T) σ ≫
        (((T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ))).sc 2).iCycles.hom w₁)).hom (ULift.up 1)).down =
      ((SSet.ιChainComplex (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.toSSet.obj T) σ ≫
        (((T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ))).sc 2).iCycles.hom w₂)).hom (ULift.up 1)).down) :
    w₁ = w₂ := by
  let DC := T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ))
  apply (ModuleCat.mono_iff_injective ((DC.sc 2).iCycles)).1 inferInstance
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  have hu : u = u.down • (ULift.up 1 : ULift.{0} ℂ) := by
    apply ULift.ext
    exact (mul_one u.down).symm
  rw [hu, map_smul, map_smul]
  congr 1
  apply ULift.ext
  exact hEq σ

private theorem rationalToRealToComplex_eq (T : TopCat.{0})
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    let EU : ∀ (k : Type) [CommRing k],
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) 2 ≅ T.singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) 2 :=
      fun k _ => (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
      ((EU ℝ).inv ((EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2
        ((EU ℚ).inv x))))) =
      rationalToComplexCohomology T 2 x := by
  intro EU
  let DU (R : Type) [CommRing R] :=
    T.singularCochainComplex (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R))
  have hCancel : (EU ℝ).inv ((EU ℝ).hom
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2 ((EU ℚ).inv x))) =
      (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2 ((EU ℚ).inv x) :=
    congrArg (fun g => g.hom
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2 ((EU ℚ).inv x)))
      (EU ℝ).hom_inv_id
  change (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
    ((EU ℝ).inv ((EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2
      ((EU ℚ).inv x))))) =
    (EU ℂ).hom (((rationalToComplexBettiCoefficients T).1.2.1 2).hom ((EU ℚ).inv x))
  rw [hCancel, (rationalToComplexBettiCoefficients T).2.2.1 2]
  congr 1
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyπ (DU ℚ) 2)).1 inferInstance ((EU ℚ).inv x)
  rw [← hz]
  obtain ⟨wR, hwR, hwR_val⟩ := coeffChange_cycle_step T (algebraMap ℚ ℝ) z
  obtain ⟨wC1, hwC1, hwC1_val⟩ := coeffChange_cycle_step T (algebraMap ℝ ℂ) wR
  obtain ⟨wC2, hwC2, hwC2_val⟩ := coeffChange_cycle_step T (algebraMap ℚ ℂ) z
  change ((singularCoefficientChange.{0} (algebraMap ℝ ℂ) T).1.2 2).hom
      (((singularCoefficientChange.{0} (algebraMap ℚ ℝ) T).1.2 2).hom
        ((HomologicalComplex.homologyπ (DU ℚ) 2).hom z)) =
    ((singularCoefficientChange.{0} (algebraMap ℚ ℂ) T).1.2 2).hom
      ((HomologicalComplex.homologyπ (DU ℚ) 2).hom z)
  rw [hwR, hwC1, hwC2]
  congr 1
  apply uliftCycleExtComplex T
  intro σ
  rw [hwC1_val σ, hwR_val σ, hwC2_val σ]
  exact (IsScalarTower.algebraMap_apply ℚ ℝ ℂ _).symm

private theorem intToRealToComplex_eq_intToRatToComplex (T : TopCat.{0})
    (c1 : AlgebraicTopology.Singular.Cohomology ℤ T 2) :
    let EU : ∀ (k : Type) [CommRing k],
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) 2 ≅ T.singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) 2 :=
      fun k _ => (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
      ((EU ℝ).inv ((cochainModelComparison ℝ T 2).hom
        (singularCohomologyChangeOfCoefficientsIntToReal T 2 c1)))) =
      rationalToComplexCohomology T 2
        ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c1)) := by
  intro EU
  let DU (R : Type) [CommRing R] :=
    T.singularCochainComplex (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R))
  let D0 (R : Type) [CommRing R] :=
    T.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  have hULift_hom : ∀ (k : Type) [CommRing k] (w : (DU k).cycles 2),
      ∃ w' : (D0 k).cycles 2,
        (EU k).hom ((HomologicalComplex.homologyπ (DU k) 2).hom w) =
          (HomologicalComplex.homologyπ (D0 k) 2).hom w' ∧
        ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
          (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj T) σ ≫
            (((D0 k).sc 2).iCycles.hom w')).hom 1 =
          ((SSet.ιChainComplex (R := ModuleCat.of k (ULift.{0} k)) (TopCat.toSSet.obj T) σ ≫
            (((DU k).sc 2).iCycles.hom w)).hom (ULift.up 1)).down := by
    intro k _ w
    let E := singularCochainULiftIso k T
    let w' : (D0 k).cycles 2 := (HomologicalComplex.cyclesMap E.1.hom 2).hom w
    refine ⟨w', congrArg (fun g => g.hom w) (HomologicalComplex.homologyπ_naturality E.1.hom 2), ?_⟩
    intro σ
    have hw' : (((D0 k).sc 2).iCycles).hom w' =
        (E.1.hom.f 2).hom ((((DU k).sc 2).iCycles).hom w) :=
      congrArg (fun g => g.hom w) (HomologicalComplex.cyclesMap_i E.1.hom 2)
    rw [hw']
    exact E.2 2 _ σ
  have hULift_inv : ∀ (k : Type) [CommRing k] (w : (D0 k).cycles 2),
      ∃ w' : (DU k).cycles 2,
        (EU k).inv ((HomologicalComplex.homologyπ (D0 k) 2).hom w) =
          (HomologicalComplex.homologyπ (DU k) 2).hom w' ∧
        ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
          ((SSet.ιChainComplex (R := ModuleCat.of k (ULift.{0} k)) (TopCat.toSSet.obj T) σ ≫
            (((DU k).sc 2).iCycles.hom w')).hom (ULift.up 1)).down =
          (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj T) σ ≫
            (((D0 k).sc 2).iCycles.hom w)).hom 1 := by
    intro k _ w
    let E := singularCochainULiftIso k T
    let w' : (DU k).cycles 2 := (HomologicalComplex.cyclesMap E.1.inv 2).hom w
    refine ⟨w', congrArg (fun g => g.hom w) (HomologicalComplex.homologyπ_naturality E.1.inv 2), ?_⟩
    intro σ
    have hw' : (((DU k).sc 2).iCycles).hom w' =
        (E.1.inv.f 2).hom ((((D0 k).sc 2).iCycles).hom w) :=
      congrArg (fun g => g.hom w) (HomologicalComplex.cyclesMap_i E.1.inv 2)
    rw [hw']
    have hE := E.2 2 ((E.1.inv.f 2).hom ((((D0 k).sc 2).iCycles).hom w)) σ
    have hIso : (E.1.hom.f 2).hom ((E.1.inv.f 2).hom ((((D0 k).sc 2).iCycles).hom w)) =
        (((D0 k).sc 2).iCycles).hom w :=
      congrArg (fun φ => (φ.f 2).hom ((((D0 k).sc 2).iCycles).hom w)) E.1.inv_hom_id
    rw [hIso] at hE
    exact hE.symm
  let CZ := AlgebraicTopology.Singular.SingularCochainComplex ℤ T
  let CR := AlgebraicTopology.Singular.SingularCochainComplex ℝ T
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyπ CZ 2)).1
    inferInstance c1
  let Fz := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let Fr := (forget₂ (ModuleCat ℝ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let CZchain := AlgebraicTopology.Singular.SingularChainComplex ℤ T
  let CRchain := AlgebraicTopology.Singular.SingularChainComplex ℝ T
  let ιZ : ∀ {m : ℕ}, (TopCat.toSSet.obj T) _⦋m⦌ → (ModuleCat.of ℤ ℤ ⟶ CZchain.X m) :=
    fun σ => SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj T) σ
  let ιR : ∀ {m : ℕ}, (TopCat.toSSet.obj T) _⦋m⦌ → (ModuleCat.of ℝ ℝ ⟶ CRchain.X m) :=
    fun σ => SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj T) σ
  let hom0 : ∀ m : ℕ, Module.Dual ℤ (CZchain.X m) → Module.Dual ℝ (CRchain.X m) := fun m f =>
    (CategoryTheory.Limits.Sigma.desc (fun σ : (TopCat.toSSet.obj T) _⦋m⦌ =>
      ModuleCat.ofHom (LinearMap.mulRight ℝ ((f ((ιZ σ).hom 1) : ℤ) : ℝ))) :
        CRchain.X m ⟶ ModuleCat.of ℝ ℝ).hom
  have hom0_val : ∀ (m : ℕ) (f : Module.Dual ℤ (CZchain.X m)) (σ : (TopCat.toSSet.obj T) _⦋m⦌),
      hom0 m f ((ιR σ).hom 1) = ((f ((ιZ σ).hom 1) : ℤ) : ℝ) := by
    intro m f σ
    change (ιR σ ≫ CategoryTheory.Limits.Sigma.desc (fun σ : (TopCat.toSSet.obj T) _⦋m⦌ =>
      (ModuleCat.ofHom (LinearMap.mulRight ℝ ((f ((ιZ σ).hom 1) : ℤ) : ℝ)) :
        ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ))).hom (1 : ℝ) = _
    erw [CategoryTheory.Limits.Sigma.ι_comp_desc]
    simp
  have extR : ∀ (m : ℕ) (g g' : Module.Dual ℝ (CRchain.X m)),
      (∀ σ : (TopCat.toSSet.obj T) _⦋m⦌, g ((ιR σ).hom 1) = g' ((ιR σ).hom 1)) → g = g' := by
    intro m g g' H
    have : (ModuleCat.ofHom g : CRchain.X m ⟶ ModuleCat.of ℝ ℝ) = ModuleCat.ofHom g' := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact H σ
    exact congrArg ModuleCat.Hom.hom this
  let eR : ∀ m : ℕ, Module.Dual ℤ (CZchain.X m) →+ Module.Dual ℝ (CRchain.X m) := fun m =>
    { toFun := hom0 m
      map_zero' := extR m _ _ (fun σ => by rw [hom0_val]; simp)
      map_add' := fun f f' => extR m _ _ (fun σ => by
        rw [LinearMap.add_apply, hom0_val, hom0_val, hom0_val]; simp) }
  let φR : Fz.obj CZ ⟶ Fr.obj CR :=
    { f := fun m => AddCommGrpCat.ofHom (eR m)
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro f
        apply extR
        intro σ
        change hom0 i f ((CRchain.d (i + 1) i).hom ((ιR σ).hom 1)) =
          hom0 (i + 1) (f.comp (CZchain.d (i + 1) i).hom) ((ιR σ).hom 1)
        symm
        rw [hom0_val]
        have dR : ιR σ ≫ CRchain.d (i + 1) i =
            ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ιR ((TopCat.toSSet.obj T).δ j σ) :=
          SSet.ιChainComplex_d (TopCat.toSSet.obj T) (ModuleCat.of ℝ ℝ) σ
        have dZ : ιZ σ ≫ CZchain.d (i + 1) i =
            ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ιZ ((TopCat.toSSet.obj T).δ j σ) :=
          SSet.ιChainComplex_d (TopCat.toSSet.obj T) (ModuleCat.of ℤ ℤ) σ
        have hR := congrArg (fun g => g.hom (1 : ℝ)) dR
        have hZ := congrArg (fun g => g.hom (1 : ℤ)) dZ
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
          ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] at hR hZ
        rw [LinearMap.comp_apply, hZ, hR, map_sum, map_sum]
        simp only [hom0_val, map_zsmul, Int.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show ∀ (a : ℤ) (g : ℤ →ₗ[ℤ] (CZchain.X i)) (y : ℤ), (a • g) y = a • g y from
          fun _ _ _ => rfl, map_zsmul, smul_eq_mul]
        erw [Int.cast_mul]
        push_cast
        ring }
  let zF := ((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z
  let yF := (HomologicalComplex.cyclesMap φR 2).hom zF
  let wR : CR.cycles 2 :=
    ((CR.sc 2).mapCyclesIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom yF
  have hIntToReal_pi :
      singularCohomologyChangeOfCoefficientsIntToReal T 2
        ((HomologicalComplex.homologyπ CZ 2).hom z) =
        (HomologicalComplex.homologyπ CR 2).hom wR := by
    have hZint : ((CZ.sc 2).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom
        ((HomologicalComplex.homologyπ CZ 2).hom z) =
        (HomologicalComplex.homologyπ (Fz.obj CZ) 2).hom zF := by
      have h1 := congrArg (fun g => g.hom zF)
        (ShortComplex.homologyπ_mapHomologyIso_hom (CZ.sc 2)
          (forget₂ (ModuleCat ℤ) AddCommGrpCat))
      have e3 : ((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF = z := by
        show ((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
          (((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z) = z
        simp
      change ((CZ.sc 2).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
        ((HomologicalComplex.homologyπ (Fz.obj CZ) 2).hom zF) =
        (HomologicalComplex.homologyπ CZ 2).hom
          (((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF) at h1
      rw [e3] at h1
      have h2 := congrArg
        (fun u => ((CZ.sc 2).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom u) h1
      simp at h2
      exact h2.symm
    have hMid : (HomologicalComplex.homologyMap φR 2).hom
        ((HomologicalComplex.homologyπ (Fz.obj CZ) 2).hom zF) =
        (HomologicalComplex.homologyπ (Fr.obj CR) 2).hom yF :=
      congrArg (fun g => g.hom zF) (HomologicalComplex.homologyπ_naturality φR 2)
    have hRint : ((CR.sc 2).mapHomologyIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom
        ((HomologicalComplex.homologyπ (Fr.obj CR) 2).hom yF) =
        (HomologicalComplex.homologyπ CR 2).hom wR :=
      congrArg (fun g => g.hom yF)
        (ShortComplex.homologyπ_mapHomologyIso_hom (CR.sc 2)
          (forget₂ (ModuleCat ℝ) AddCommGrpCat))
    show ((CR.sc 2).mapHomologyIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom
      ((HomologicalComplex.homologyMap φR 2).hom
        (((CZ.sc 2).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom
          ((HomologicalComplex.homologyπ CZ 2).hom z))) =
      (HomologicalComplex.homologyπ CR 2).hom wR
    rw [hZint, hMid, hRint]
  let fR : Module.Dual ℝ (CRchain.X 2) := ((CR.sc 2).iCycles).hom wR
  let fZ : Module.Dual ℤ (CZchain.X 2) := ((CZ.sc 2).iCycles).hom z
  have hwR_val : ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
      fR ((ιR σ).hom 1) = ((fZ ((ιZ σ).hom 1) : ℤ) : ℝ) := by
    intro σ
    have s1 : fR = ((Fr.obj CR).sc 2).iCycles.hom yF :=
      congrArg (fun g => g.hom yF)
        ((CR.sc 2).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat ℝ) AddCommGrpCat))
    have s2 : ((Fr.obj CR).sc 2).iCycles.hom yF =
        (φR.f 2).hom (((Fz.obj CZ).sc 2).iCycles.hom zF) :=
      congrArg (fun g => g.hom zF) (HomologicalComplex.cyclesMap_i φR 2)
    have s3 : ((Fz.obj CZ).sc 2).iCycles.hom zF = fZ := by
      have h1 := congrArg (fun g => g.hom zF)
        ((CZ.sc 2).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat ℤ) AddCommGrpCat))
      have e2 : ((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF = z := by
        show ((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
          (((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z) = z
        simp
      change ((CZ.sc 2).iCycles).hom
        (((CZ.sc 2).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF) =
        ((Fz.obj CZ).sc 2).iCycles.hom zF at h1
      rw [e2] at h1
      exact h1.symm
    have hEqF : fR = hom0 2 fZ := by
      rw [s1, s2, s3]
      rfl
    rw [hEqF]
    exact hom0_val 2 fZ σ
  let tR : (D0 ℝ).cycles 2 :=
    (HomologicalComplex.cyclesMap (bettiHcCochainIso ℝ T).symm.hom 2).hom wR
  have htR_pi : (cochainModelComparison ℝ T 2).hom ((HomologicalComplex.homologyπ CR 2).hom wR) =
      (HomologicalComplex.homologyπ (D0 ℝ) 2).hom tR :=
    congrArg (fun g => g.hom wR)
      (HomologicalComplex.homologyπ_naturality (bettiHcCochainIso ℝ T).symm.hom 2)
  obtain ⟨wRU, hwRU, hwRU_val⟩ := hULift_inv ℝ tR
  obtain ⟨wCU1, hwCU1, hwCU1_val⟩ := coeffChange_cycle_step T (algebraMap ℝ ℂ) wRU
  let zTC : (D0 ℤ).cycles 2 :=
    (HomologicalComplex.cyclesMap (bettiHcCochainIso ℤ T).symm.hom 2).hom z
  have hzTC_pi : (cochainModelComparison ℤ T 2).hom ((HomologicalComplex.homologyπ CZ 2).hom z) =
      (HomologicalComplex.homologyπ (D0 ℤ) 2).hom zTC :=
    congrArg (fun g => g.hom z)
      (HomologicalComplex.homologyπ_naturality (bettiHcCochainIso ℤ T).symm.hom 2)
  obtain ⟨wZU, hwZU, hwZU_val⟩ := hULift_inv ℤ zTC
  obtain ⟨wQU, hwQU, hwQU_val⟩ := coeffChange_cycle_step T (Int.castRingHom ℚ) wZU
  obtain ⟨wQ, hwQ, hwQ_val⟩ := hULift_hom ℚ wQU
  have hAmple_pi : (integralCoefficientMap T 2).hom
      ((HomologicalComplex.homologyπ (D0 ℤ) 2).hom zTC) =
      (HomologicalComplex.homologyπ (D0 ℚ) 2).hom wQ := by
    let RZQ := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    have hEqMap : integralCoefficientMap T 2 =
        (EU ℤ).inv ≫ (singularCoefficientChange.{0} (Int.castRingHom ℚ) T).1.2 2 ≫
          RZQ.map (EU ℚ).hom := by
      unfold integralCoefficientMap
      rw [(singularCoefficientChange.{0} (Int.castRingHom ℚ) T).2.2 2]
      simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
      congr 2
      exact (ShortComplex.homologyFunctorIso RZQ).hom.naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).map
          (singularCochainULiftIso ℚ T).1.hom)
    rw [hEqMap]
    change (EU ℚ).hom (((singularCoefficientChange.{0} (Int.castRingHom ℚ) T).1.2 2).hom
      ((EU ℤ).inv ((HomologicalComplex.homologyπ (D0 ℤ) 2).hom zTC))) =
      (HomologicalComplex.homologyπ (D0 ℚ) 2).hom wQ
    rw [hwZU, hwQU, hwQ]
  obtain ⟨wQU2, hwQU2, hwQU2_val⟩ := hULift_inv ℚ wQ
  obtain ⟨wCU2, hwCU2, hwCU2_val⟩ := coeffChange_cycle_step T (algebraMap ℚ ℂ) wQU2
  change (EU ℂ).hom (((singularCoefficientChange.{0} (algebraMap ℝ ℂ) T).1.2 2).hom
      ((EU ℝ).inv ((cochainModelComparison ℝ T 2).hom
        (singularCohomologyChangeOfCoefficientsIntToReal T 2 c1)))) =
    (EU ℂ).hom (((rationalToComplexBettiCoefficients T).1.2.1 2).hom
      ((EU ℚ).inv ((integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom c1))))
  rw [← hz, hIntToReal_pi, htR_pi, hwRU, hwCU1,
    (rationalToComplexBettiCoefficients T).2.2.1 2, hzTC_pi, hAmple_pi, hwQU2]
  refine congrArg (fun u => (EU ℂ).hom u) (Eq.trans ?_ hwCU2.symm)
  congr 1
  apply uliftCycleExtComplex T
  intro σ
  rw [hwCU1_val σ, hwRU_val σ, hwCU2_val σ, hwQU2_val σ, hwQ_val σ, hwQU_val σ, hwZU_val σ]
  have htR_c : (((D0 ℝ).sc 2).iCycles).hom tR =
      ((bettiHcCochainIso ℝ T).symm.hom.f 2).hom (((CR.sc 2).iCycles).hom wR) :=
    congrArg (fun g => g.hom wR)
      (HomologicalComplex.cyclesMap_i (bettiHcCochainIso ℝ T).symm.hom 2)
  have hzTC_c : (((D0 ℤ).sc 2).iCycles).hom zTC =
      ((bettiHcCochainIso ℤ T).symm.hom.f 2).hom (((CZ.sc 2).iCycles).hom z) :=
    congrArg (fun g => g.hom z)
      (HomologicalComplex.cyclesMap_i (bettiHcCochainIso ℤ T).symm.hom 2)
  rw [htR_c, hzTC_c]
  change algebraMap ℝ ℂ (fR ((ιR σ).hom 1)) =
    algebraMap ℚ ℂ ((Int.castRingHom ℚ) (fZ ((ιZ σ).hom 1)))
  rw [hwR_val σ]
  simp

private theorem mixedKronecker_intToRat_eq_intToComplex (T : TopCat.{0}) (n : ℕ)
    (z : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
    (c0 : AlgebraicTopology.Singular.Homology ℤ T n) :
    mixedKroneckerPairing ℂ T n z
      ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n c0) =
      (T.singularKronecker ℂ n z).hom
        ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n c0) := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of ℂ ℂ) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℂ) _ _
      { toFun := algebraMap ℚ ℂ
        map_add' := (algebraMap ℚ ℂ).map_add
        map_smul' := (algebraMap ℚ ℂ).map_mul }
  let chainMap : AlgebraicTopology.Singular.SingularChainComplex ℚ T ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (AlgebraicTopology.Singular.SingularChainComplex ℂ T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app (TopCat.toSSet.obj T)
  let extend : AlgebraicTopology.Singular.Homology ℚ T n ⟶
      F.obj (AlgebraicTopology.Singular.Homology ℂ T n) :=
    HomologicalComplex.homologyMap chainMap n ≫
      (((AlgebraicTopology.Singular.SingularChainComplex ℂ T).sc n).mapHomologyIso F).hom
  change (T.singularKronecker ℂ n z).hom
      (extend.hom ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n c0)) =
    (T.singularKronecker ℂ n z).hom
      ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n c0)
  congr 1
  have hChain_simplex : ∀ (σ : (TopCat.toSSet.obj T) _⦋n⦌) (q : ℚ),
      ((chainMap.f n).hom
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom q)) =
      ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom (algebraMap ℚ ℂ q) := by
    intro σ q
    have hIso := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
      (TopCat.toSSet.obj T) F (R := ModuleCat.of ℂ ℂ) σ
    have h1 : (TopCat.toSSet.obj T).ιChainComplex (R := F.obj (ModuleCat.of ℂ ℂ)) σ ≫
        ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
          (TopCat.toSSet.obj T)).f n =
        F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
      calc _ = (F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) ≫
              ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).hom.app
                (TopCat.toSSet.obj T)).f n) ≫
              ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
                (TopCat.toSSet.obj T)).f n := by rw [hIso]
        _ = _ := by
            rw [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
            simp
    have h2 : (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
          (TopCat.toSSet.obj T)).f n =
        coeff ≫ (TopCat.toSSet.obj T).ιChainComplex (R := F.obj (ModuleCat.of ℂ ℂ)) σ := by
      simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    have h3 : (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
        chainMap.f n =
        coeff ≫ F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
      change (TopCat.toSSet.obj T).ιChainComplex σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
          (TopCat.toSSet.obj T)).f n ≫
        ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
          (TopCat.toSSet.obj T)).f n = _
      rw [← Category.assoc, h2, Category.assoc, h1]
    exact congrArg (fun m => m.hom q) h3
  let CZ := AlgebraicTopology.Singular.SingularChainComplex ℤ T
  let CQ := AlgebraicTopology.Singular.SingularChainComplex ℚ T
  let CC := AlgebraicTopology.Singular.SingularChainComplex ℂ T
  let mapsQ := generalChainCoefficientChange.1 (Int.castRingHom ℚ)
  let mapsC := generalChainCoefficientChange.1 (Int.castRingHom ℂ)
  let specQ := generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)
  let specC := generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)
  let FQ := ModuleCat.restrictScalars (Int.castRingHom ℚ)
  let FC := ModuleCat.restrictScalars (Int.castRingHom ℂ)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyπ CZ n)).1
    inferInstance c0
  have hGenStep : ∀ {R : Type} [CommRing R] (ρ : ℤ →+* R) (u : CZ.cycles n),
      let CR := AlgebraicTopology.Singular.SingularChainComplex R T
      let FR := ModuleCat.restrictScalars ρ
      let mR := generalChainCoefficientChange.1 ρ
      let u' : CR.cycles n :=
        ((CR.sc n).mapCyclesIso FR).hom.hom
          ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u)
      mR.2.2.2.1 T n ((HomologicalComplex.homologyπ CZ n).hom u) =
        (HomologicalComplex.homologyπ CR n).hom u' ∧
      ((CR.sc n).iCycles).hom u' =
        ((mR.2.1 T).f n).hom (((CZ.sc n).iCycles).hom u) := by
    intro R _ ρ u CR FR mR u'
    have sp := generalChainCoefficientChange.2.1 ρ
    refine ⟨?_, ?_⟩
    · rw [sp.2.2.2.2.2.2.2.2.2.2.1 T n]
      simp only [Iso.symm_inv,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
      change (((HomologicalComplex.homologyMap (mR.2.1 T) n ≫
        ((CR.sc n).mapHomologyIso FR).hom).hom)
          ((HomologicalComplex.homologyπ CZ n).hom u)) =
        (HomologicalComplex.homologyπ CR n).hom u'
      have h1 : HomologicalComplex.homologyπ CZ n ≫
            HomologicalComplex.homologyMap (mR.2.1 T) n ≫
            ((CR.sc n).mapHomologyIso FR).hom =
          HomologicalComplex.cyclesMap (mR.2.1 T) n ≫
            ((CR.sc n).mapCyclesIso FR).hom ≫
            FR.map (HomologicalComplex.homologyπ CR n) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun g => g ≫ ((CR.sc n).mapHomologyIso FR).hom)
            (HomologicalComplex.homologyπ_naturality (mR.2.1 T) n)).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun g => HomologicalComplex.cyclesMap (mR.2.1 T) n ≫ g)
                (ShortComplex.homologyπ_mapHomologyIso_hom (CR.sc n) FR))))
      exact congrArg (fun g => g.hom u) h1
    · have h1 : ((CR.sc n).iCycles).hom u' =
          ((((FR.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR).sc n).iCycles).hom
            ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u) :=
        congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u))
          ((CR.sc n).mapCyclesIso_hom_iCycles FR)
      have h2 : ((((FR.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR).sc n).iCycles).hom
            ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u) =
          ((mR.2.1 T).f n).hom (((CZ.sc n).iCycles).hom u) :=
        congrArg (fun g => g.hom u) (HomologicalComplex.cyclesMap_i (mR.2.1 T) n)
      exact h1.trans h2
  have hQ := hGenStep (Int.castRingHom ℚ) w
  have hC := hGenStep (Int.castRingHom ℂ) w
  let wQ : CQ.cycles n :=
    ((CQ.sc n).mapCyclesIso FQ).hom.hom
      ((HomologicalComplex.cyclesMap (mapsQ.2.1 T) n).hom w)
  let wC1 : CC.cycles n :=
    ((CC.sc n).mapCyclesIso F).hom.hom
      ((HomologicalComplex.cyclesMap chainMap n).hom wQ)
  have hExt : extend.hom ((HomologicalComplex.homologyπ CQ n).hom wQ) =
      (HomologicalComplex.homologyπ CC n).hom wC1 := by
    have h1 : HomologicalComplex.homologyπ CQ n ≫ extend =
        HomologicalComplex.cyclesMap chainMap n ≫
          ((CC.sc n).mapCyclesIso F).hom ≫
          F.map (HomologicalComplex.homologyπ CC n) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ ((CC.sc n).mapHomologyIso F).hom)
          (HomologicalComplex.homologyπ_naturality chainMap n)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun g => HomologicalComplex.cyclesMap chainMap n ≫ g)
              (ShortComplex.homologyπ_mapHomologyIso_hom (CC.sc n) F))))
    exact congrArg (fun g => g.hom wQ) h1
  have hwC1_i : ((CC.sc n).iCycles).hom wC1 =
      (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom (((CZ.sc n).iCycles).hom w)) := by
    have h1 : ((CC.sc n).iCycles).hom wC1 =
        ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).sc n).iCycles).hom
          ((HomologicalComplex.cyclesMap chainMap n).hom wQ) :=
      congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap chainMap n).hom wQ))
        ((CC.sc n).mapCyclesIso_hom_iCycles F)
    have h2 : ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).sc n).iCycles).hom
          ((HomologicalComplex.cyclesMap chainMap n).hom wQ) =
        (chainMap.f n).hom (((CQ.sc n).iCycles).hom wQ) :=
      congrArg (fun g => g.hom wQ) (HomologicalComplex.cyclesMap_i chainMap n)
    rw [h1, h2, hQ.2]
  rw [← hw, hQ.1, hC.1, hExt]
  congr 1
  apply (ModuleCat.mono_iff_injective ((CC.sc n).iCycles)).1 inferInstance
  rw [hwC1_i, hC.2]
  let lhsHom : CZ.X n ⟶ FC.obj (CC.X n) :=
    ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℂ) (CZ.X n) (CC.X n)
      { toFun := fun u => (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom u)
        map_add' := fun a b =>
          (congrArg (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom.map_add a b)).trans
            ((chainMap.f n).hom.map_add _ _)
        map_smul' := fun r a => by
          have h1 := ((mapsQ.2.1 T).f n).hom.map_smul r a
          have h2 := (chainMap.f n).hom.map_smul (Int.castRingHom ℚ r) (((mapsQ.2.1 T).f n).hom a)
          let v : CC.X n := (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom a)
          have h3 : (Int.castRingHom ℚ r) • (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom a) =
              (Int.castRingHom ℂ r) • v := by
            have hCast : algebraMap ℚ ℂ (Int.castRingHom ℚ r) = Int.castRingHom ℂ r := by simp
            exact congrArg (fun c : ℂ => c • v) hCast
          exact (congrArg (chainMap.f n).hom h1).trans (h2.trans h3) }
  have hMapEq : lhsHom = (mapsC.2.1 T).f n := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (chainMap.f n).hom
        (((mapsQ.2.1 T).f n).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)) =
      ((mapsC.2.1 T).f n).hom
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)
    rw [specQ.2.2.2.1 T n σ 1, specC.2.2.2.1 T n σ 1, hChain_simplex]
    exact congrArg (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom) (by simp)
  exact congrArg (fun g => g.hom (((CZ.sc n).iCycles).hom w)) hMapEq

/-- Mixed Kronecker evaluation on the rational fundamental class agrees with complex
Kronecker evaluation on the complex coefficient image of any integral fundamental class
satisfying the native chart-local characterization. -/
theorem mixedKroneckerPairing_rationalFundamentalClass_eq_of_intFundamentalClass
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    (c₀ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y)) (2 * N))
    (hc₀ : ∀ (y : ComplexPoint Y)
      (φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (ComplexPoint Y) →
      ∀ hy : y ∈ φ.source,
        (AlgebraicTopology.Singular.relativeHomologyProjection ℤ
          (AlgebraicTopology.Singular.pointComplementPair y) (2 * N)).hom c₀ =
          chartLocalClass N φ y hy)
    (z : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N)) :
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * N) z
        (rationalFundamentalClass N Y) =
      ((TopCat.of (ComplexPoint Y)).singularKronecker ℂ (2 * N) z).hom
        ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1
          (TopCat.of (ComplexPoint Y)) (2 * N) c₀) := by
  rw [rationalFundamentalClass_eq_analytic_orientation]
  have hEq := (analytic_manifold_orientation_fundamental_class N Y).2.2.2.unique
    (Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class N Y).2.2.2)) hc₀
  rw [hEq]
  exact mixedKronecker_intToRat_eq_intToComplex _ _ z c₀

/-- The rational degree-two consequence of Voisin, *Hodge Theory and Complex Algebraic
Geometry I*, Theorem 6.32. For the ample first Chern class `ω`, the condition
`⟨ω^{N-2} ∪ x ∪ ω, [Y]⟩ = 0` expresses primitivity by top-degree evaluation.
The relation gives `⟨ω^{N-2} ∪ x ∪ x, [Y]⟩ < 0` for a nonzero rational `(1,1)` class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann"]
theorem liebermanRationalHodgeRiemann
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (hN : 2 ≤ N) (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) (hA : IsAmple X.left A) :
    let T := TopCat.of (ComplexPoint X)
    let C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let ample := (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N A))
    let BQ := liebermanLefschetzForm ℚ T N hN ample (rationalFundamentalClass N X)
    letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint X) :=
      (underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl (ComplexPoint X)).2.1
    let V11 : Submodule ℂ C := (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 1 1
    ∀ x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      rationalToComplexCohomology T 2 x ∈ V11 → BQ x ample = 0 → x ≠ 0 → BQ x x < 0 := by
  intro T C ample BQ V11 x hxType hxPrimitive hxNonzero
  have hReal : (BQ x x : ℝ) < 0 := by
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
    let Y : AlgebraicGeometry.SmoothProjectiveComplexVariety :=
      { scheme := X.left
        structureMap := X.hom }
    have hProj : IsGrothendieckProjective Y.structureMap :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
    let EU : ∀ (k : Type) [CommRing k],
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) 2 ≅ T.singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) 2 :=
      fun k _ => (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    let c : T.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 := fun v =>
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((EU ℝ).inv v))
    let h : T.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℝ) T).1.2 2
        ((EU ℚ).inv x))
    let fundamental := Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class N X))
    let fundamentalC := HodgeAtoms.integralToComplexHomology (ComplexPoint X) (2 * N) fundamental
    let H : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let cupC : ∀ {a b : ℕ}, H a → H b → H (a + b) :=
      fun {a b} u v => T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a b (a + b) rfl u v
    let omega := (HodgeAtoms.cochainModelComparison ℝ T 2).hom
      (HodgeAtoms.realPolarizationClass Y N hProj A hA)
    let omegaPower := (HodgeAtoms.singularCohomologyCupPower T (c omega)).1
    have hch : c h = rationalToComplexCohomology T 2 x :=
      rationalToRealToComplex_eq T x
    have hω : c omega = rationalToComplexCohomology T 2 ample := by
      haveI : T2Space (ComplexPoint Y.over) := inferInstanceAs (T2Space (ComplexPoint X))
      haveI : SecondCountableTopology (ComplexPoint Y.over) :=
        inferInstanceAs (SecondCountableTopology (ComplexPoint X))
      have hPol := realPolarizationClass_eq_change_of_algebraicLineBundleFirstChernClass Y N hProj A hA
      have hOmega : omega = (HodgeAtoms.cochainModelComparison ℝ T 2).hom
          (singularCohomologyChangeOfCoefficientsIntToReal T 2
            (algebraicLineBundleFirstChernClass X N A)) := by
        show (HodgeAtoms.cochainModelComparison ℝ T 2).hom
            (HodgeAtoms.realPolarizationClass Y N hProj A hA) = _
        rw [hPol]
        rfl
      rw [hOmega]
      exact intToRealToComplex_eq_intToRatToComplex T (algebraicLineBundleFirstChernClass X N A)
    have hFund : ∀ z : H (2 * N),
        mixedKroneckerPairing ℂ T (2 * N) z (rationalFundamentalClass N X) =
          (T.singularKronecker ℂ (2 * N) z).hom fundamentalC := fun z =>
      mixedKronecker_intToRat_eq_intToComplex T (2 * N) z fundamental
    have hRatStruct := liebermanRationalStructure X N
    have hInj : Function.Injective (rationalToComplexCohomology T 2) := hRatStruct.1
    have hLef := hRatStruct.2.2.2.2 hN
    have hhNe : h ≠ 0 := by
      intro hh0
      apply hxNonzero
      apply hInj
      rw [map_zero, ← hch, hh0]
      change (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((EU ℝ).inv 0)) = 0
      rw [map_zero, map_zero]
      exact map_zero ((EU ℂ).hom.hom)
    have hCupCast : ∀ {p q n : ℕ} (hd : p + q = n) (u : H p) (v : H q),
        (show H n from by rw [← hd]; exact cupC u v) =
          T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q n hd u v := by
      intro p q n hd u v
      subst hd
      rfl
    have hPrimCup :
        (show H (2 * N) from by
          have hd : 2 * (N - 1) + 2 = 2 * N := by omega
          rw [← hd]
          exact cupC (omegaPower (N - 1)) (c h)) =
        T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T (c omega)).1 (N - 2))
          (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl (c h) (c omega)) := by
      rw [hCupCast]
      have hN1 : (N - 2) + 1 = N - 1 := by omega
      have hStep : ∀ (m : ℕ) (hm : (N - 2) + 1 = m) (hd : 2 * m + 2 = 2 * N),
          T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * m) 2 (2 * N) hd
            (omegaPower m) (c h) =
          T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2)) 4 (2 * N) (by omega)
            (omegaPower (N - 2))
            (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl (c h) (c omega)) := by
        intro m hm hd
        subst hm
        dsimp only [omegaPower]
        rw [(singularCohomologyCupPower T (c omega)).2.2.1 (N - 2)]
        have hAssoc :
            T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2 + 1)) 2 (2 * N) hd
              (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2)) 2
                (2 * (N - 2 + 1)) (by ring)
                ((singularCohomologyCupPower T (c omega)).1 (N - 2)) (c omega))
              (c h) =
            T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2)) 4 (2 * N)
              (by omega) ((singularCohomologyCupPower T (c omega)).1 (N - 2))
              (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl
                (c omega) (c h)) :=
          TopCat.singularCup_assoc_unit T ℂ (by ring) hd (show 2 + 2 = 4 from rfl) (by omega)
            ((singularCohomologyCupPower T (c omega)).1 (N - 2)) (c omega) (c h)
        rw [hAssoc]
        congr 1
        have hComm :
            T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 (by omega)
              (c omega) (c h) =
            ((-1 : ℤ) ^ (2 * 2)) •
              T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl (c h) (c omega) :=
          TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℂ) T ℂ
            (μ := (MonoidalCategory.leftUnitor (MonoidalCategory.tensorUnit (ModuleCat.{0} ℂ))).hom)
            (by rw [braiding_tensorUnit_left, Category.assoc,
              ← MonoidalCategory.unitors_inv_equal, Iso.inv_hom_id, Category.comp_id])
            (show 2 + 2 = 4 from rfl) (c h) (c omega)
        simpa using hComm
      exact hStep (N - 1) hN1 (by omega)
    have hSelfCup :
        (show H (2 * N) from by
          have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
          rw [← hd]
          exact cupC (omegaPower (N - 2)) (cupC (c h) (c h))) =
        T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T (c omega)).1 (N - 2))
          (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl (c h) (c h)) := by
      exact hCupCast (by omega) (omegaPower (N - 2)) (cupC (c h) (c h))
    have hPrim :
        (T.singularKronecker ℂ (2 * N)
          (show H (2 * N) from by
            have hd : 2 * (N - 1) + 2 = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 1)) (c h))).hom fundamentalC = 0 := by
      rw [hPrimCup, ← hFund, hω, hch]
      change liebermanLefschetzForm ℂ T N hN (rationalToComplexCohomology T 2 ample)
        (rationalFundamentalClass N X) (rationalToComplexCohomology T 2 x)
        (rationalToComplexCohomology T 2 ample) = 0
      rw [hLef ample x ample]
      change ((BQ x ample : ℚ) : ℂ) = 0
      rw [hxPrimitive, Rat.cast_zero]
    have hTypeH : c h ∈ V11 := by
      rwa [hch]
    have hHR := hodgeRiemannPrimitive11 N hN Y hProj A hA h hTypeH hhNe hPrim
    change Complex.re ((T.singularKronecker ℂ (2 * N)
      (show H (2 * N) from by
        have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
        rw [← hd]
        exact cupC (omegaPower (N - 2)) (cupC (c h) (c h)))).hom fundamentalC) < 0 at hHR
    have hSelfVal :
        (T.singularKronecker ℂ (2 * N)
          (show H (2 * N) from by
            have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 2)) (cupC (c h) (c h)))).hom fundamentalC =
          ((BQ x x : ℚ) : ℂ) := by
      rw [hSelfCup, ← hFund, hω, hch]
      change liebermanLefschetzForm ℂ T N hN (rationalToComplexCohomology T 2 ample)
        (rationalFundamentalClass N X) (rationalToComplexCohomology T 2 x)
        (rationalToComplexCohomology T 2 x) = ((BQ x x : ℚ) : ℂ)
      exact hLef ample x x
    rw [hSelfVal] at hHR
    simpa using hHR
  exact Rat.cast_lt_zero.mp hReal

end HodgeAtoms
