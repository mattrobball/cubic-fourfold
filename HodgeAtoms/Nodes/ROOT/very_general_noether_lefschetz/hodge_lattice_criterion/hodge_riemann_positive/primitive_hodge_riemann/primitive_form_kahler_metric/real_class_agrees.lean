module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.child1
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular HodgeAtoms
open scoped Simplicial

/-- The integral-to-real coefficient route used for the hyperplane class agrees with the
ULift-route coefficient change. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees"]
theorem primitiveFormRealClassAgrees
    (T : TopCat.{0}) (n : ℕ) (h : AlgebraicTopology.Singular.Cohomology ℤ T n) :
    (HodgeAtoms.cochainModelComparison ℝ T n).hom
        (HodgeAtoms.singularCohomologyChangeOfCoefficientsIntToReal T n h) =
      (HodgeAtoms.singularCohomologyULiftEquiv ℝ T n)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.2 n
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ T n).symm
            ((HodgeAtoms.cochainModelComparison ℤ T n).hom h))) := by
  let S := TopCat.toSSet.obj T
  let CZ := SingularCochainComplex ℤ T
  let CR := SingularCochainComplex ℝ T
  let Fz := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let Fr := (forget₂ (ModuleCat ℝ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let ιZ := fun σ : S _⦋n⦌ => SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) S σ
  let ιR := fun σ : S _⦋n⦌ => SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) S σ
  let ev (k : Type) [CommRing k] (f : Module.Dual k ((SingularChainComplex k T).X n))
      (σ : S _⦋n⦌) := f ((SSet.ιChainComplex (R := ModuleCat.of k k) S σ).hom 1)
  have hφ : ∃ φ : Fz.obj CZ ⟶ Fr.obj CR,
      singularCohomologyChangeOfCoefficientsIntToReal T n =
        (((CZ.sc n).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv ≫
          HomologicalComplex.homologyMap φ n ≫
          ((CR.sc n).mapHomologyIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom).hom ∧
      ∀ (f : Module.Dual ℤ ((SingularChainComplex ℤ T).X n)) (σ : S _⦋n⦌),
        ev ℝ ((φ.f n).hom f) σ =
          ((f ((ιZ σ).hom 1) : ℤ) : ℝ) := by
    rw [singularCohomologyChangeOfCoefficientsIntToReal.eq_def]
    refine ⟨_, rfl, ?_⟩
    intro f σ
    change (ιR σ ≫ Sigma.desc (fun τ : S _⦋n⦌ =>
      (ModuleCat.ofHom (LinearMap.mulRight ℝ ((f ((ιZ τ).hom 1) : ℤ) : ℝ)) :
          ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ))).hom (1 : ℝ) = _
    erw [Sigma.ι_comp_desc]
    simp
  obtain ⟨φR, hφR, hval⟩ := hφ
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective CZ n h
  let zF := ((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z
  let yF := (HomologicalComplex.cyclesMap φR n).hom zF
  let wR : CR.cycles n :=
    ((CR.sc n).mapCyclesIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom yF
  have hIntToReal_pi :
      singularCohomologyChangeOfCoefficientsIntToReal T n
        ((HomologicalComplex.homologyπ CZ n).hom z) =
        (HomologicalComplex.homologyπ CR n).hom wR := by
    have hZint : ((CZ.sc n).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom
        ((HomologicalComplex.homologyπ CZ n).hom z) =
        (HomologicalComplex.homologyπ (Fz.obj CZ) n).hom zF := by
      have h1 := congrArg (fun g => g.hom zF)
        (ShortComplex.homologyπ_mapHomologyIso_hom (CZ.sc n)
          (forget₂ (ModuleCat ℤ) AddCommGrpCat))
      have e3 : ((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF = z := by
        show ((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
          (((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z) = z
        simp
      change ((CZ.sc n).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
        ((HomologicalComplex.homologyπ (Fz.obj CZ) n).hom zF) =
        (HomologicalComplex.homologyπ CZ n).hom
          (((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF) at h1
      rw [e3] at h1
      have h2 := congrArg
        (fun u => ((CZ.sc n).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom u) h1
      simp at h2
      exact h2.symm
    have hMid : (HomologicalComplex.homologyMap φR n).hom
        ((HomologicalComplex.homologyπ (Fz.obj CZ) n).hom zF) =
        (HomologicalComplex.homologyπ (Fr.obj CR) n).hom yF :=
      congrArg (fun g => g.hom zF) (HomologicalComplex.homologyπ_naturality φR n)
    have hRint : ((CR.sc n).mapHomologyIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom
        ((HomologicalComplex.homologyπ (Fr.obj CR) n).hom yF) =
        (HomologicalComplex.homologyπ CR n).hom wR :=
      congrArg (fun g => g.hom yF)
        (ShortComplex.homologyπ_mapHomologyIso_hom (CR.sc n)
          (forget₂ (ModuleCat ℝ) AddCommGrpCat))
    rw [hφR]
    show ((CR.sc n).mapHomologyIso (forget₂ (ModuleCat ℝ) AddCommGrpCat)).hom.hom
      ((HomologicalComplex.homologyMap φR n).hom
        (((CZ.sc n).mapHomologyIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom
          ((HomologicalComplex.homologyπ CZ n).hom z))) =
      (HomologicalComplex.homologyπ CR n).hom wR
    rw [hZint, hMid, hRint]
  let fR : Module.Dual ℝ ((SingularChainComplex ℝ T).X n) := ((CR.sc n).iCycles).hom wR
  let fZ : Module.Dual ℤ ((SingularChainComplex ℤ T).X n) := ((CZ.sc n).iCycles).hom z
  have hwR_val : ∀ σ : (TopCat.toSSet.obj T) _⦋n⦌,
      fR ((ιR σ).hom 1) = ((fZ ((ιZ σ).hom 1) : ℤ) : ℝ) := by
    intro σ
    have s1 : fR = ((Fr.obj CR).sc n).iCycles.hom yF :=
      congrArg (fun g => g.hom yF)
        ((CR.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat ℝ) AddCommGrpCat))
    have s2 : ((Fr.obj CR).sc n).iCycles.hom yF =
        (φR.f n).hom (((Fz.obj CZ).sc n).iCycles.hom zF) :=
      congrArg (fun g => g.hom zF) (HomologicalComplex.cyclesMap_i φR n)
    have s3 : ((Fz.obj CZ).sc n).iCycles.hom zF = fZ := by
      have h1 := congrArg (fun g => g.hom zF)
        ((CZ.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat ℤ) AddCommGrpCat))
      have e2 : ((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF = z := by
        show ((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom
          (((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).inv.hom z) = z
        simp
      change ((CZ.sc n).iCycles).hom
        (((CZ.sc n).mapCyclesIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom.hom zF) =
        ((Fz.obj CZ).sc n).iCycles.hom zF at h1
      rw [e2] at h1
      exact h1.symm
    have e : fR = (φR.f n).hom fZ := s1.trans (s2.trans (congrArg (φR.f n).hom s3))
    exact (congrArg (fun v => ev ℝ v σ) e).trans (hval fZ σ)
  let DU (k : Type) [CommRing k] :=
    T.singularCochainComplex (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k))
  let D (k : Type) [CommRing k] :=
    T.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)
  -- Both changes of cochain model preserve evaluation on every generator.
  have lift (k : Type) [CommRing k] (w : (SingularCochainComplex k T).cycles n) :
      ∃ u : (DU k).cycles n,
        (singularCohomologyULiftEquiv k T n).symm
          ((cochainModelComparison k T n).hom
            ((SingularCochainComplex k T).homologyπ n w)) = (DU k).homologyπ n u ∧
        ∀ σ : S _⦋n⦌, ((SSet.ιChainComplex (R := ModuleCat.of k (ULift.{0} k)) S σ ≫
          ((DU k).sc n).iCycles.hom u).hom (ULift.up 1)).down =
          ev k (((SingularCochainComplex k T).sc n).iCycles.hom w) σ := by
    let B := bettiHcCochainIso k T
    let E := singularCochainULiftIso k T
    let v : (D k).cycles n := (HomologicalComplex.cyclesMap B.inv n).hom w
    let u : (DU k).cycles n := (HomologicalComplex.cyclesMap E.1.inv n).hom v
    refine ⟨u, ?_, ?_⟩
    · have hv : (cochainModelComparison k T n).hom
          ((SingularCochainComplex k T).homologyπ n w) = (D k).homologyπ n v := by
        rw [cochainModelComparison_eq_homologyMapIso]
        exact congrArg (fun g => g.hom w) (HomologicalComplex.homologyπ_naturality B.inv n)
      rw [hv, singularCohomologyULiftEquiv.eq_def]
      exact congrArg (fun g => g.hom v) (HomologicalComplex.homologyπ_naturality E.1.inv n)
    · intro σ
      let a := ((D k).sc n).iCycles.hom v
      have hE : (E.1.hom.f n).hom (((DU k).sc n).iCycles.hom u) = a := by
        have hu : ((DU k).sc n).iCycles.hom u = (E.1.inv.f n).hom a :=
          congrArg (fun g => g.hom v) (HomologicalComplex.cyclesMap_i E.1.inv n)
        rw [hu]
        exact congrArg (fun g => (g.f n).hom a) E.1.inv_hom_id
      have hB : (a : (SingularChainComplex k T).X n ⟶ ModuleCat.of k k).hom =
          ((SingularCochainComplex k T).sc n).iCycles.hom w := by
        refine (bettiHcCochainIso_hom_f_apply k T n a).symm.trans ?_
        have ha : a = (B.inv.f n).hom (((SingularCochainComplex k T).sc n).iCycles.hom w) :=
          congrArg (fun g => g.hom w) (HomologicalComplex.cyclesMap_i B.inv n)
        rw [ha]
        exact congrArg (fun g => (g.f n).hom
          (((SingularCochainComplex k T).sc n).iCycles.hom w)) B.inv_hom_id
      have e := E.2 n (((DU k).sc n).iCycles.hom u) σ
      rw [hE] at e
      exact e.symm.trans (congrArg (fun l => ev k l σ) hB)
  obtain ⟨uZ, huZ, evZ⟩ := lift ℤ z
  obtain ⟨uR, huR, evR⟩ := lift ℝ wR
  refine (singularCohomologyULiftEquiv ℝ T n).symm_apply_eq.mp ?_
  rw [← hz, hIntToReal_pi, huR, huZ]
  let coeff := singularCoefficientChange (Int.castRingHom ℝ) T
  obtain ⟨u, hu, he⟩ := coefficientChange_homologyπ_aux (Int.castRingHom ℝ)
    (DU ℤ) (DU ℝ) coeff.1.1 n uZ
  have heq : uR = u := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    change ((DU ℝ).sc n).iCycles.hom uR = ((DU ℝ).sc n).iCycles.hom u
    rw [hu]
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x.down • (ULift.up 1 : ULift.{0} ℝ) := by
      apply ULift.ext
      exact (mul_one x.down).symm
    rw [hx, map_smul, map_smul]
    congr 1
    apply ULift.ext
    exact (evR σ).trans ((hwR_val σ).trans ((congrArg (Int.castRingHom ℝ) (evZ σ).symm).trans
      (coeff.2.1 n (((DU ℤ).sc n).iCycles.hom uZ) σ).symm))
  rw [heq, (singularCoefficientChange (Int.castRingHom ℝ) T).2.2 n]
  exact he.symm

end
