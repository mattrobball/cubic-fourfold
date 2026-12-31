module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_complex_identification
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison
import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.leray_agreement
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.from_strict_mono_monomial_cocycle
import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "top_laurent_class_representative"]
theorem projectiveSpaceTopLaurentClassRepresentative (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let p := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let F_sh : Sheaf (Opens.grothendieckTopology (Proj A).toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F
    let U : Fin 6 → Opens (Proj A).toTopCat := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let U05 : Opens (Proj A).toTopCat := ⨅ i : Fin 6, U i
    let E5 := {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = -k}
    let Eneg := {a : Fin 6 → ℤ // (∀ i, a i < 0) ∧ ∑ i, a i = k}
    let neg : E5 → Eneg := fun a =>
      ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
        by simp [Finset.sum_neg_distrib, a.2.2]⟩
    let xinv : E5 → Γ(F, U05) := fun a =>
      projLaurentMonomialSection 5 k (fun i => -a.1 i)
        (by simp [Finset.sum_neg_distrib, a.2.2]) U05 (fun i _ => iInf_le U i) (1 : ℂ)
    let K := (strictMonoCechComplexFunctor U).obj F_sh.obj
    let c : E5 → K.X 5 := fun a => (orderedCechDegreeIso F_sh.obj U 5).hom.hom fun t =>
      F.presheaf.map (homOfLE (show (⨅ b : Fin 6, U (t b)) ≤ U05 from le_iInf fun i => by
          obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.mp t.injective i
          exact iInf_le (fun b : Fin 6 => U (t b)) b)).op (xinv a)
    letI : Module ℂ ↑(K.homology 5) :=
      Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
        Module ℂ ↑(C.homology 5)) (ordered_complex_identification k))
        (orderedCechAlgebraicHomologyModule k 5)
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
    let hU : TopologicalSpace.IsOpenCover U := proj_mvPolynomial_iSup_basicOpen_X_eq_top
    let c_ord : ↑(K.homology 5) →+
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5 :=
      (HodgeAtoms.cechToSheafCohomologyComparison (Proj A).toTopCat (Fin 6) U hU F_sh 5).comp
        (HomologicalComplex.homologyMap
          ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) 5).hom
    ∃ e : ↑(K.homology 5) ≃ₗ[ℂ]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5,
      e.toAddEquiv.toAddMonoidHom = c_ord ∧
        ∀ a, ∃ z : K.cycles 5, (K.iCycles 5).hom z = c a ∧
          e ((K.homologyπ 5).hom z) = (cechMonomialBasisFamily 5 k).2 (neg a) := by
  classical
  intro A p F F_sh U U05 E5 Eneg neg xinv K c hU c_ord
  letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  letI : Module ℂ ↑(K.homology 5) :=
    Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ => Module ℂ ↑(C.homology 5))
      (ordered_complex_identification k)) (orderedCechAlgebraicHomologyModule k 5)
  letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
  obtain ⟨e, he⟩ := algebraic_cech_comparison k 5
  refine ⟨e, he, ?_⟩
  intro a
  have hK6 : CategoryTheory.Limits.IsZero (K.X 6) :=
    TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X
      (U := U) (n := 6) (P := F_sh.obj) (by simp)
  have hd : K.d 5 6 = 0 := hK6.eq_of_tgt _ _
  let f : AddCommGrpCat.of ℤ ⟶ K.X 5 := AddCommGrpCat.ofHom {
    toFun := fun n => n • c a
    map_zero' := by simp
    map_add' := by intro m n; simp [add_zsmul]
  }
  have hf : f ≫ K.d 5 6 = 0 := by rw [hd]; simp
  let zmap : AddCommGrpCat.of ℤ ⟶ K.cycles 5 :=
    K.liftCycles f 6 (by simpa using CochainComplex.next ℕ 5) hf
  have hzmap : zmap ≫ K.iCycles 5 = f :=
    K.liftCycles_i f 6 (by simpa using CochainComplex.next ℕ 5) hf
  let z : K.cycles 5 := zmap.hom 1
  have hz : (K.iCycles 5).hom z = c a := by
    simpa [z, f] using ConcreteCategory.congr_hom hzmap (1 : ℤ)
  refine ⟨z, hz, ?_⟩
  -- `e` and `c_ord` agree as functions (`algebraic_cech_comparison`).
  have hE : e ((K.homologyπ 5).hom z) = c_ord ((K.homologyπ 5).hom z) :=
    congrArg (fun g : ↑(K.homology 5) →+ _ => g ((K.homologyπ 5).hom z)) he
  rw [hE]
  simp only [c_ord, AddMonoidHom.comp_apply]
  -- Leray data for the standard cover, from the monomial cocycle props.
  have hProps := cechMonomialCocycleProps 5 k
  have hcover : ⨆ i, U i = ⊤ := hU.iSup_eq_top
  have hVanish : ∀ s : Finset (Fin 6), s.Nonempty → ∀ m : ℕ,
      Subsingleton ↑(F_sh.H' (m + 1) (s.inf U)) := by
    intro s hs m
    exact AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen F
      (hProps.2.1 s hs) m
  -- the two Čech-to-cohomology comparison maps agree on this Leray cover (child lemma).
  have hA := cechLerayAgreement (X := (Proj A).toTopCat) (ι := Fin 6) U hU F_sh hVanish 5
  -- the ordered cocycle transports to the alternating cocycle (child lemma).
  have hTrans : ConcreteCategory.hom
      (((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj).f 5) (c a)
      = ConcreteCategory.hom ((cechMonomialCochains 5 k).2 (neg a)) (1 : ℂ) :=
    fromStrictMonoMonomialCocycle 5 k a
  -- the alternating cocycle and its cycle in the full Čech complex.
  set Calg : CochainComplex AddCommGrpCat.{0} ℕ :=
    (CategoryTheory.cechComplexFunctor
      (C := Opens (Proj A).toTopCat) (A := AddCommGrpCat.{0}) U).obj F_sh.obj with hCalg
  set φ : K ⟶ Calg := (TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj with hφ
  set ψelt : Calg.X 5 := ConcreteCategory.hom ((cechMonomialCochains 5 k).2 (neg a)) (1 : ℂ)
    with hψelt
  have hcocyc : ((cechMonomialCochains 5 k).2 (neg a)) ≫ Calg.d 5 6 = 0 :=
    (cechMonomialCocycleProps 5 k).2.2.2.2.2 (neg a)
  set ψ' : Calg.cycles 5 := ConcreteCategory.hom
    (Calg.liftCycles' ((cechMonomialCochains 5 k).2 (neg a)) 6 rfl hcocyc) (1 : ℂ) with hψ'def
  have hψ'i : ConcreteCategory.hom (Calg.iCycles 5) ψ' = ψelt := by
    rw [hψ'def]
    exact ConcreteCategory.congr_hom (Calg.liftCycles_i
      ((cechMonomialCochains 5 k).2 (neg a)) 6 (by simpa using CochainComplex.next ℕ 5) hcocyc)
      (1 : ℂ)
  have hinj : Function.Injective ⇑(ConcreteCategory.hom (Calg.iCycles 5)) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  -- the homology class of the ordered cocycle is the class of the alternating cocycle.
  have hstep1 : (HomologicalComplex.homologyMap φ 5).hom ((K.homologyπ 5).hom z)
      = (Calg.homologyπ 5).hom (ConcreteCategory.hom (HomologicalComplex.cyclesMap φ 5) z) := by
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (φ := φ) (i := 5)) z
  have hstep2 : ConcreteCategory.hom (HomologicalComplex.cyclesMap φ 5) z = ψ' := by
    refine hinj ?_
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (φ := φ) 5) z
    simp only [AddCommGrpCat.comp_apply] at h1
    rw [hz, hTrans] at h1
    rw [hψ'i]
    exact h1
  have hkey : (HomologicalComplex.homologyMap φ 5).hom ((K.homologyπ 5).hom z)
      = (Calg.homologyπ 5).hom ψ' := by rw [hstep1, hstep2]
  -- conclude: the comparison sends the class to the monomial basis class.
  have hIsoCoh : Scheme.Modules.homologyCechComplexIsoCohomology U
      (cechMonomialCocycleProps 5 k).2.1 (cechMonomialCocycleProps 5 k).2.2.1 F 5
      = TauCeti.Topology.homologyCechComplexIsoH U hU.iSup_eq_top F_sh hVanish 5 :=
    Scheme.Modules.homologyCechComplexIsoCohomology_def U (cechMonomialCocycleProps 5 k).2.1
      (cechMonomialCocycleProps 5 k).2.2.1 F hVanish 5
  have hRHS : (cechMonomialBasisFamily 5 k).2 (neg a)
      = ConcreteCategory.hom (Scheme.Modules.homologyCechComplexIsoCohomology U
          (cechMonomialCocycleProps 5 k).2.1 (cechMonomialCocycleProps 5 k).2.2.1 F 5).hom
          ((Calg.homologyπ 5).hom ψ') := by
    simp only [cechMonomialBasisFamily]
    rfl
  rw [hA ((HomologicalComplex.homologyMap φ 5).hom ((K.homologyπ 5).hom z))]
  rw [hkey]
  rw [hRHS]
  rw [← hIsoCoh]

end HodgeAtoms
