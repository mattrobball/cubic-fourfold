module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.kahler_wedge_zero
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.de_rham_class_fst
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.conj_closed_form
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification_bijective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_harmonic_representative_aux
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TensorProduct Simplicial

attribute [local instance 2000] ModuleCat.Algebra.instLinear
set_option backward.isDefEq.respectTransparency false
/-- Distinct Hodge pieces in the same degree are disjoint. -/
private theorem hodge_pieces_disjoint31 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] (n : ℕ)
    (hproj : ∃ m : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    {p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n) (hneq : (p, q) ≠ (p', q')) :
    Disjoint (hpq ▸ (HodgeAtoms.deRhamClass (E := E) Y).2 p q)
      (hpq' ▸ (HodgeAtoms.deRhamClass (E := E) Y).2 p' q') := by
  obtain ⟨hdec, -, -⟩ := HodgeAtoms.hodgeDecomposition (E := E) Y n hproj
  have hinj : Function.Injective (DirectSum.coeAddMonoidHom
      (fun i : Finset.antidiagonal n =>
        (Finset.mem_antidiagonal.mp i.property) ▸
          (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2)) := hdec.1
  rw [disjoint_iff_inf_le]
  intro x hx
  obtain ⟨hxi, hxj⟩ := Submodule.mem_inf.mp hx
  have heq : DirectSum.coeAddMonoidHom
        (fun i : Finset.antidiagonal n =>
          ((Finset.mem_antidiagonal.mp i.property) ▸
            (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2 :
            Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of Y)))))
        (DFinsupp.single (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ : ↥(Finset.antidiagonal n))
          ⟨x, hxi⟩) =
      DirectSum.coeAddMonoidHom
        (fun i : Finset.antidiagonal n =>
          ((Finset.mem_antidiagonal.mp i.property) ▸
            (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2 :
            Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of Y)))))
        (DFinsupp.single (⟨(p', q'), Finset.mem_antidiagonal.mpr hpq'⟩ : ↥(Finset.antidiagonal n))
          ⟨x, hxj⟩) := by
    show DirectSum.coeAddMonoidHom _ (DirectSum.of
        (fun i : Finset.antidiagonal n =>
          ((Finset.mem_antidiagonal.mp i.property) ▸
            (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2 :
            Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of Y)))))
        (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ : ↥(Finset.antidiagonal n)) ⟨x, hxi⟩) =
      DirectSum.coeAddMonoidHom _ (DirectSum.of
        (fun i : Finset.antidiagonal n =>
          ((Finset.mem_antidiagonal.mp i.property) ▸
            (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2 :
            Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of Y)))))
        (⟨(p', q'), Finset.mem_antidiagonal.mpr hpq'⟩ : ↥(Finset.antidiagonal n)) ⟨x, hxj⟩)
    simp only [DirectSum.coeAddMonoidHom_of]
  have hsing := hinj heq
  have hcomp := (DFinsupp.ext_iff.mp hsing)
    (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ : ↥(Finset.antidiagonal n))
  have hne' : (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ : ↥(Finset.antidiagonal n)) ≠
      ⟨(p', q'), Finset.mem_antidiagonal.mpr hpq'⟩ := by
    intro h
    apply hneq
    have h2 := congrArg (fun i : Finset.antidiagonal n => i.val) h
    exact h2
  rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne'] at hcomp
  have hx0 : x = 0 := by
    have h2 := congrArg Subtype.val hcomp
    simpa using h2
  exact Iff.mpr (Submodule.mem_bot ℂ) hx0

/-- The homology class of the constructed cocycle is the coefficient change. -/
private lemma purity_hπ31 (Xtop : TopCat) (k : ℕ)
    (wR : (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ)).sc k).cycles)) :
    ((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ)).sc k).homologyπ.hom
        (HomologicalComplex.cyclesMap (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1.hom k
          ((((Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom
            (HomologicalComplex.cyclesMap
              ((HodgeAtoms.singularCochainULiftIso ℝ Xtop).1.symm.hom ≫
                (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop).1.1) k wR))) =
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1).hom
        (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop).1.2 k).hom
          (((HomologicalComplex.homologyFunctor _ _ k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1).inv
            (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR))) := by
  let isoR := (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1
  let isoC := (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1
  let p := HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop
  let F' := isoR.symm.hom ≫ p.1.1
  let ScD := (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ))).sc k
  let Sc := (((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
    (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)))).sc k
  let wC' := HomologicalComplex.cyclesMap F' k wR
  let wCD := (ScD.mapCyclesIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom wC'
  have hπD : (ScD.homologyπ).hom wCD =
      (p.1.2 k).hom (((HomologicalComplex.homologyFunctor _ _ k).mapIso isoR).inv
        (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) := by
    have h2 := congrArg (fun f => f.hom wC')
      (ScD.homologyπ_mapHomologyIso_hom (ModuleCat.restrictScalars (algebraMap ℝ ℂ)))
    have h3 : (Sc.homologyπ).hom wC' = HomologicalComplex.homologyMap F' k
        (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR) :=
      (congrArg (fun f => f.hom wR) (HomologicalComplex.homologyπ_naturality F' k)).symm
    have h4 : (ScD.mapHomologyIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom
        (HomologicalComplex.homologyMap p.1.1 k
          (HomologicalComplex.homologyMap isoR.symm.hom k
            (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR))) =
        (p.1.2 k).hom (HomologicalComplex.homologyMap isoR.symm.hom k
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) :=
      congrArg (fun f => f.hom (HomologicalComplex.homologyMap isoR.symm.hom k
        (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR))) (p.2.2 k)
    have h5 : HomologicalComplex.homologyMap isoR.symm.hom k
        (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR) =
        ((HomologicalComplex.homologyFunctor _ _ k).mapIso isoR).inv
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR) := rfl
    have h6 : HomologicalComplex.homologyMap F' k
        (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR) =
        HomologicalComplex.homologyMap p.1.1 k
          (HomologicalComplex.homologyMap isoR.symm.hom k
            (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) := by
      simp [F', HomologicalComplex.homologyMap_comp]
    calc (ScD.homologyπ).hom wCD
        = (ScD.mapHomologyIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom
            ((Sc.homologyπ).hom wC') := h2.symm
      _ = (ScD.mapHomologyIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom
            (HomologicalComplex.homologyMap F' k
              (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
                (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) := by rw [h3]
      _ = (p.1.2 k).hom (((HomologicalComplex.homologyFunctor _ _ k).mapIso isoR).inv
            (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) := by rw [h6, h4, h5]
  calc ((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).homologyπ.hom
        (HomologicalComplex.cyclesMap isoC.hom k wCD)
      = HomologicalComplex.homologyMap isoC.hom k ((ScD.homologyπ).hom wCD) :=
        (congrArg (fun f => f.hom wCD)
          (HomologicalComplex.homologyπ_naturality isoC.hom k)).symm
    _ = ((HomologicalComplex.homologyFunctor _ _ k).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1).hom
        (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop).1.2 k).hom
          (((HomologicalComplex.homologyFunctor _ _ k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1).inv
            (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR))) := congrArg (HomologicalComplex.homologyMap isoC.hom k) hπD

/-- The cocycle evaluations match under coefficient change. -/
private lemma purity_hw31 (Xtop : TopCat) (k : ℕ)
    (wR : (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ)).sc k).cycles)) :
    ∀ σ : (TopCat.toSSet.obj Xtop) _⦋k⦌,
      (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Xtop) σ ≫
        (((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).iCycles.hom
          (HomologicalComplex.cyclesMap (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1.hom k
            ((((Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
                (ModuleCat.of ℂ (ULift.{0} ℂ))).sc k).mapCyclesIso
              (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom
              (HomologicalComplex.cyclesMap
                ((HodgeAtoms.singularCochainULiftIso ℝ Xtop).1.symm.hom ≫
                  (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop).1.1) k wR)))) : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ).hom 1 =
        (((SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj Xtop) σ ≫
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR)).hom 1 : ℝ) : ℂ) := by
  let isoR := (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1
  let isoC := (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1
  let p := HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop
  let F' := isoR.symm.hom ≫ p.1.1
  let ScD := (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ))).sc k
  let Sc := (((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
    (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)))).sc k
  let wC' := HomologicalComplex.cyclesMap F' k wR
  let wCD := (ScD.mapCyclesIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom wC'
  let wC := HomologicalComplex.cyclesMap isoC.hom k wCD
  have hevalRsymm : ∀ (g : ((TopCat.toSSet.obj Xtop).chainComplex (ModuleCat.of ℝ ℝ)).X k ⟶
        ModuleCat.of ℝ ℝ) (σ : (TopCat.toSSet.obj Xtop) _⦋k⦌),
      ((SSet.ιChainComplex (R := ModuleCat.of ℝ (ULift.{0} ℝ)) (TopCat.toSSet.obj Xtop) σ ≫
        (isoR.symm.hom.f k).hom g).hom (ULift.up 1)).down =
      ((SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj Xtop) σ ≫ g).hom 1) := by
    intro g σ
    have h := (HodgeAtoms.singularCochainULiftIso ℝ Xtop).2 k ((isoR.symm.hom.f k).hom g) σ
    rw [← h]
    have hid : (isoR.hom.f k).hom ((isoR.symm.hom.f k).hom g) = g := by
      have h2 := congrArg (fun f => (f.f k).hom g) isoR.inv_hom_id
      rw [HomologicalComplex.comp_f] at h2
      exact h2
    rw [hid]
  have hw : ∀ σ : (TopCat.toSSet.obj Xtop) _⦋k⦌,
      (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Xtop) σ ≫
        (((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).iCycles.hom wC)).hom 1 =
        (((SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj Xtop) σ ≫
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR)).hom 1 : ℝ) : ℂ) := by
    intro σ
    have hiC : (((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).iCycles.hom wC) =
        (isoC.hom.f k).hom ((ScD.iCycles.hom wCD)) :=
      congrArg (fun f => f.hom wCD) (HomologicalComplex.cyclesMap_i isoC.hom k)
    have hiCD : (ScD.iCycles.hom wCD) =
        (F'.f k).hom (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR) := by
      have h1 : (ScD.iCycles.hom wCD) = (Sc.iCycles.hom wC') :=
        congrArg (fun f => f.hom wC')
          (ShortComplex.mapCyclesIso_hom_iCycles (S := ScD)
            (F := ModuleCat.restrictScalars (algebraMap ℝ ℂ)))
      have hF : (Sc.iCycles.hom wC') =
          (F'.f k).hom (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR) :=
        congrArg (fun f => f.hom wR) (HomologicalComplex.cyclesMap_i F' k)
      exact h1.trans hF
    rw [hiC, (HodgeAtoms.singularCochainULiftIso ℂ Xtop).2 k ((ScD.iCycles.hom wCD)) σ, hiCD]
    change ((SSet.ιChainComplex (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.toSSet.obj Xtop) σ ≫
        (p.1.1.f k).hom ((isoR.symm.hom.f k).hom
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR))).hom (ULift.up 1)).down = _
    rw [p.2.1 k ((isoR.symm.hom.f k).hom
      (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR)) σ, hevalRsymm]
    simp only [Complex.coe_algebraMap]
  intro σ
  exact hw σ

/-- The complexification map sends `1 ⊗ u` to the coefficient change of `u`. -/
theorem singularCohomologyComplexification_one_tmul31 (Xtop : TopCat) (k : ℕ)
    (u : Xtop.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k) :
    HodgeAtoms.singularCohomologyComplexification Xtop k ((1 : ℂ) ⊗ₜ[ℝ] u) =
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1).hom
        (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop).1.2 k)
          (((HomologicalComplex.homologyFunctor _ _ k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1).inv u)) := by
  have hπD : Function.Surjective
      (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).sc k).homologyπ) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨wR, rfl⟩ := hπD u
  let isoR := (HodgeAtoms.singularCochainULiftIso ℝ Xtop).1
  let isoC := (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1
  let p := HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) Xtop
  let F' := isoR.symm.hom ≫ p.1.1
  let ScD := (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ))).sc k
  let Sc := (((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
    (Xtop.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)))).sc k
  let wC' := HomologicalComplex.cyclesMap F' k wR
  let wCD := (ScD.mapCyclesIso (ModuleCat.restrictScalars (algebraMap ℝ ℂ))).hom wC'
  let wC := HomologicalComplex.cyclesMap isoC.hom k wCD
  have hw : ∀ σ : (TopCat.toSSet.obj Xtop) _⦋k⦌,
      (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Xtop) σ ≫
        (((Xtop.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).iCycles.hom wC)).hom 1 =
        (((SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj Xtop) σ ≫
          (((Xtop.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR)).hom 1 : ℝ) : ℂ) :=
    purity_hw31 Xtop k wR
  rw [← purity_hπ31 Xtop k wR]
  exact (HodgeAtoms.complexCocycleRepresentsComplexification Xtop k wC wR hw).symm

/-- The cup product in degree four commutes. -/
private lemma singularCup_comm_four31 (X : TopCat)
    (a b : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) :
    X.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl a b =
      X.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl b a := by
  have h := X.singularCup_gradedComm_tensorUnit ℂ
    (μ := (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom)
    (by
      convert (CategoryTheory.braiding_leftUnitor
        (MonoidalCategoryStruct.tensorUnit (ModuleCat ℂ))).trans
        CategoryTheory.MonoidalCategory.unitors_equal.symm using 2 <;> rfl)
      (p := 4) (q := 4) (n := 8) rfl b a
  norm_num at h
  have hη : (MonoidalCategory.leftUnitor (MonoidalCategoryStruct.tensorUnit (ModuleCat ℂ))).inv =
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv := rfl
  rw [← hη]
  exact h

/-- The cup product of classes in Hodge pieces whose sum piece is zero vanishes. -/
private lemma cup_eq_zero_of_piece_bot31 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] {p q r s : ℕ}
    (hbot : (HodgeAtoms.deRhamClass (E := E) Y).2 (p + r) (q + s) = ⊥)
    {a : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (p + q)).obj (Opposite.op (TopCat.of Y)))}
    (ha : a ∈ (HodgeAtoms.deRhamClass (E := E) Y).2 p q)
    {b : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (r + s)).obj (Opposite.op (TopCat.of Y)))}
    (hb : b ∈ (HodgeAtoms.deRhamClass (E := E) Y).2 r s) :
    (TopCat.of Y).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (p + q) (r + s) ((p + q) + (r + s)) rfl a b = 0 := by
  have hmem := (HodgeAtoms.cup_type_additive Y).1 p q r s ⟨a, ha⟩ ⟨b, hb⟩
  rw [hbot] at hmem
  have h0 := Iff.mp (Submodule.mem_bot ℂ) hmem
  have transport_zero : ∀ {m n : ℕ} (h : m = n)
      (z : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m).obj (Opposite.op (TopCat.of Y))),
      (h ▸ z) = 0 → z = 0 := by
    intro m n h z hz
    cases h
    exact hz
  exact transport_zero _ _ h0

private lemma hodge_piece_bot31 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] (n : ℕ)
    (hproj : ∃ m : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    {p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n) (hneq : (p, q) ≠ (p', q'))
    (htop : (HodgeAtoms.deRhamClass (E := E) Y).2 p' q' = ⊤) :
    (HodgeAtoms.deRhamClass (E := E) Y).2 p q = ⊥ := by
  have hdisj := hodge_pieces_disjoint31 Y n hproj hpq hpq' hneq
  have heq : (hpq ▸ (HodgeAtoms.deRhamClass (E := E) Y).2 p q) ⊓
      (hpq' ▸ (HodgeAtoms.deRhamClass (E := E) Y).2 p' q') = ⊥ :=
    le_antisymm (disjoint_iff_inf_le.mp hdisj) bot_le
  have htop' : (hpq' ▸ (HodgeAtoms.deRhamClass (E := E) Y).2 p' q') = ⊤ := by
    cases hpq'
    exact htop
  rw [htop', inf_top_eq] at heq
  revert heq
  cases hpq
  intro heq
  exact heq

private lemma harmonicForms31_of_complexHarmonicForms
    {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.Smooth Y.hom]
    [ChartedSpace (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)}
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)))
    (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (3 + 1))
    (hφ : letI : Bundle.RiemannianBundle (fun x => TangentSpace 𝓘(ℝ, Fin 4 → ℂ) x) :=
        hσ.compatible.riemannianBundle
      φ.1 ∈ SymplecticGeometry.complexHarmonicForms
      (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
      (Nat.add_sub_of_le (show (3 : ℤ).toNat + (1 : ℤ).toNat ≤
        2 * Module.finrank ℂ (Fin 4 → ℂ) from by simp [Module.finrank_pi]))) :
    φ.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1) := by
  letI : Bundle.RiemannianBundle (fun x => TangentSpace 𝓘(ℝ, Fin 4 → ℂ) x) :=
    hσ.compatible.riemannianBundle
  have h := (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart
    (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
    (Nat.add_sub_of_le (show (3 : ℤ).toNat + (1 : ℤ).toNat ≤
      2 * Module.finrank ℂ (Fin 4 → ℂ) from by simp [Module.finrank_pi])) φ.1).mp hφ
  exact (HodgeAtoms.mem_harmonicForms_iff_components _ _
    (show 3 + 1 ≤ 2 * Module.finrank ℂ (Fin 4 → ℂ) from by simp [Module.finrank_pi]) _).mpr h

/-- Casting a family along `m = n` is the `cast` of `congrArg`. Concrete degrees such as
`1 + 3` and `3 + 1` are definitionally equal, so the cast is the original term. -/
private lemma eqRec_cast
    {β : ℕ → Type*} {m n : ℕ} (h : m = n) (S : β m) :
    (h ▸ S) = cast (congrArg β h) S := by
  cases h
  rfl

/-- `complexConjugation` does not depend on which proof of finite-dimensionality is given. -/
lemma complexConjugation_val_hfinite_irrel
    (T : Type) [TopologicalSpace T]
    (h1 h2 : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of T)).homology n))
    (k : ℕ) :
    (HodgeAtoms.complexConjugation T h1 k).1 = (HodgeAtoms.complexConjugation T h2 k).1 :=
  congrArg (fun h => (HodgeAtoms.complexConjugation T h k).1) (proof_irrel h1 h2)

/-- The plain-coefficient projection undoes the ULift coefficient inclusion on degree-4 cohomology. -/
private lemma eu_hom_coeff_hom_apply
    (X : TopCat)
    (y : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ X).1).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ X).1.symm).hom.hom y) = y := by
  set EU := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
    (HodgeAtoms.singularCochainULiftIso ℂ X).1
  set coeff := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
    (HodgeAtoms.singularCochainULiftIso ℂ X).1.symm
  have hsym : coeff = EU.symm :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso_symm
      (HodgeAtoms.singularCochainULiftIso ℂ X).1
  have hhom : coeff.hom = EU.inv := by
    rw [hsym]
    rfl
  rw [hhom]
  exact EU.inv_hom_id_apply y

/-- Conjugation swaps the `(3,1)` and `(1,3)` parts of a real class, and the `(3,1)`
part is nonzero: the `(1,3)` part is the conjugate of the `(3,1)` part. -/
private lemma alpha31_conj31
    (T : Type) [TopologicalSpace T] [T2Space T] [ChartedSpace (Fin 4 → ℂ) T]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T] [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ T] [CompactSpace T]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of T)).homology n))
    (hproj : ∃ m : ℕ, ∃ f : T → TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    (EUC : (TopCat.of T).singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4 ≅
      (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (EUR : (TopCat.of T).singularCohomology (ModuleCat.of ℝ (ULift.{0} ℝ)) ℝ
        (ModuleCat.of ℝ (ULift.{0} ℝ)) 4 ≅
      (TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4)
    (hEUC : EUC = (HomologicalComplex.homologyFunctor _ _ 4).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1)
    (hEUR : EUR = (HomologicalComplex.homologyFunctor _ _ 4).mapIso
      (HodgeAtoms.singularCochainULiftIso ℝ (TopCat.of T)).1)
    (c : (TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 →
      (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hc_def : ∀ w, c w = EUC.hom
      (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of T)).1.2 4)
        (EUR.inv w)))
    (conjC : (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4 →
      (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hconjC_def : ∀ x, conjC x = EUC.hom
      ((HodgeAtoms.complexConjugation T hfinite 4).1 (EUC.inv x)))
    {α31 α13 : (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4}
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1)
    (h13 : α13 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3)
    {v : (TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4}
    (hsum : α31 + α13 = c v) (hne : v ≠ 0) :
    α31 ≠ 0 ∧ α13 = conjC α31 := by
  have hconjC_add : ∀ a b, conjC (a + b) = conjC a + conjC b := by
    intro a b
    rw [hconjC_def, hconjC_def, hconjC_def, map_add EUC.inv.hom,
      map_add ((HodgeAtoms.complexConjugation T hfinite 4).1), map_add EUC.hom.hom]
  have hfix : ∀ w, conjC (c w) = c w := by
    intro w
    have hinv : EUC.inv (c w) =
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of T)).1.2 4)
          (EUR.inv w) := by
      rw [hc_def]
      exact EUC.hom_inv_id_apply _
    rw [hconjC_def, hinv, hc_def]
    exact congrArg EUC.hom (HodgeAtoms.complexConjugation_fixes_real_coeffChange
      T hfinite 4 (EUR.inv w))
  obtain ⟨hdec4, -, hconj4⟩ :=
    HodgeAtoms.hodgeDecomposition (E := Fin 4 → ℂ) T 4 hproj
  have hswap31 : ∀ x ∈ ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1), conjC x ∈
      ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3) := by
    intro x hx
    have hswap := hconj4 3 1
    dsimp only at hswap
    simp only [eqRec_cast, cast_eq] at hswap
    rw [complexConjugation_val_hfinite_irrel _ _ hfinite (3 + 1)] at hswap
    have hmem1 : EUC.inv x ∈ Submodule.map
        ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1) :=
      ⟨x, hx, by rw [hEUC]; rfl⟩
    have hmem2 : ((HodgeAtoms.complexConjugation T hfinite 4).1 (EUC.inv x)) ∈
        Submodule.map
          ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3) :=
      hswap ▸ Submodule.mem_map_of_mem hmem1
    obtain ⟨y, hy13, hy⟩ := Submodule.mem_map.mp hmem2
    have hconj_eq : conjC x = y := by
      have h1 : EUC.hom ((HodgeAtoms.complexConjugation T hfinite 4).1 (EUC.inv x)) =
          EUC.hom (((HomologicalComplex.homologyFunctor _ _ 4).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom y) :=
        congrArg EUC.hom hy.symm
      rw [hconjC_def, h1, hEUC]
      exact eu_hom_coeff_hom_apply (TopCat.of T) y
    rw [hconj_eq]
    exact hy13
  have hswap13 : ∀ x ∈ ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3), conjC x ∈
      ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1) := by
    intro x hx
    have hswap := hconj4 1 3
    dsimp only at hswap
    simp only [eqRec_cast, cast_eq] at hswap
    rw [complexConjugation_val_hfinite_irrel _ _ hfinite (1 + 3)] at hswap
    have hmem1 : EUC.inv x ∈ Submodule.map
        ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3) :=
      ⟨x, hx, by rw [hEUC]; rfl⟩
    have hmem2 : ((HodgeAtoms.complexConjugation T hfinite 4).1 (EUC.inv x)) ∈
        Submodule.map
          ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1) :=
      hswap ▸ Submodule.mem_map_of_mem hmem1
    obtain ⟨y, hy31, hy⟩ := Submodule.mem_map.mp hmem2
    have hconj_eq : conjC x = y := by
      have h1 : EUC.hom ((HodgeAtoms.complexConjugation T hfinite 4).1 (EUC.inv x)) =
          EUC.hom (((HomologicalComplex.homologyFunctor _ _ 4).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1.symm).hom.hom y) :=
        congrArg EUC.hom hy.symm
      rw [hconjC_def, h1, hEUC]
      exact eu_hom_coeff_hom_apply (TopCat.of T) y
    rw [hconj_eq]
    exact hy31
  have hdisj : Disjoint ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1)
      ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3) :=
    hodge_pieces_disjoint31 T 4 hproj (p := 3) (q := 1) (p' := 1) (q' := 3)
      (by norm_num) (by norm_num) (by norm_num)
  have hα13eq : α13 = conjC α31 := by
    have h1 : α31 + α13 = conjC α31 + conjC α13 := by
      calc α31 + α13 = c v := hsum
        _ = conjC (c v) := (hfix v).symm
        _ = conjC α31 + conjC α13 := by rw [← hsum]; exact hconjC_add α31 α13
    have h2 : (α31 - conjC α13) + (α13 - conjC α31) = 0 := by
      calc (α31 - conjC α13) + (α13 - conjC α31)
          = (α31 + α13) - (conjC α31 + conjC α13) := by abel
        _ = 0 := by rw [h1, sub_self]
    have hz1 : α31 - conjC α13 = 0 := by
      have hmem : α31 - conjC α13 ∈ ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1) ⊓ ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3) := by
        refine (Submodule.mem_inf).mpr ⟨((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 3 1).sub_mem h31 (hswap13 α13 h13), ?_⟩
        rw [eq_neg_of_add_eq_zero_left h2]
        exact ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3).neg_mem (((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) T).2 1 3).sub_mem h13 (hswap31 α31 h31))
      exact Iff.mp (Submodule.mem_bot ℂ) ((disjoint_iff_inf_le.mp hdisj) hmem)
    rw [hz1, zero_add] at h2
    exact sub_eq_zero.mp h2
  have hc_inj : Function.Injective c := by
    letI : Module ℝ ((TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) 4) :=
      inferInstanceAs (Module ℝ ((TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) 4))
    haveI : TauCeti.FiniteCWType T :=
      TauCeti.FiniteCWType.of_isManifold T 𝓘(ℝ, Fin 4 → ℂ)
    haveI : FiniteDimensional ℝ (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat ℝ) 4).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of T)) :=
      TauCeti.finite_singularHomology_of_finiteCWType T (ModuleCat.of ℝ ℝ) 4
    have hΨinj : Function.Injective
        (HodgeAtoms.singularCohomologyComplexification (TopCat.of T) 4) :=
      (HodgeAtoms.singularCohomologyComplexification_bijective (TopCat.of T) 4).injective
    intro a b hab
    have hc_def' : ∀ w, c w =
        ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of T)).1).hom
          (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of T)).1.2 4)
            (((HomologicalComplex.homologyFunctor _ _ 4).mapIso
              (HodgeAtoms.singularCochainULiftIso ℝ (TopCat.of T)).1).inv w)) := by
      intro w
      rw [hc_def w, hEUC, hEUR]
      rfl
    have hΨ : ((1 : ℂ) ⊗ₜ[ℝ] a) = ((1 : ℂ) ⊗ₜ[ℝ] b) := by
      apply hΨinj
      rw [singularCohomologyComplexification_one_tmul31 (TopCat.of T) 4 a,
        singularCohomologyComplexification_one_tmul31 (TopCat.of T) 4 b]
      exact (hc_def' a).symm.trans (hab.trans (hc_def' b))
    have h2 := congrArg (TensorProduct.lid ℝ
      ((TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4))
      (congrArg (TensorProduct.map Complex.reCLM LinearMap.id) hΨ)
    simpa using h2
  have hα31ne : α31 ≠ 0 := by
    intro hz
    apply hne
    apply hc_inj
    have hc0 : c (0 : (TopCat.of T).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) 4) = 0 := by
      rw [hc_def]
      simp
    rw [hc0, ← hsum, hz, hα13eq, hz, hconjC_def]
    simp
  exact ⟨hα31ne, hα13eq⟩


/-- Harmonic representatives of a `(3,1)` class and its conjugate form, for a
given Kähler metric. -/
private lemma harmonic31_phi
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)))
    {α31 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4}
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (hα31ne : α31 ≠ 0) :
    ∃ (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
      (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) φ31.1 ∈
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y)).typeForms (F := ℂ) 3 1 ∧
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
          (3 + 1) φ31 = α31 ∧
      φ31.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
        (fun x v w => by
          convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
            exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
              (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1) ∧
      φ31 ≠ 0 ∧
      ∀ (y : AlgebraicGeometry.ComplexPoint Y)
        (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
        ψ.1.1 y u = starRingEnd ℂ (φ31.1.1 y u) := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (CompactSpace (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (T2Space (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (SecondCountableTopology (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  obtain ⟨αform, hαtype31, hαharm31, hαclass⟩ :=
    HodgeAtoms.kahlerHodgeClassHarmonicRepresentative
      (E := Fin 4 → ℂ) (X := AlgebraicGeometry.ComplexPoint Y) σ hσ
      (3 : ℤ) (1 : ℤ) (by norm_num) (by norm_num) ⟨α31, h31⟩
  let φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) :=
    αform
  have hφ31type : (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) φ31.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).typeForms (F := ℂ) 3 1 := hαtype31
  have hφ31class : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) φ31 = α31 := hαclass
  letI : Bundle.RiemannianBundle (fun x => TangentSpace 𝓘(ℝ, Fin 4 → ℂ) x) :=
    hσ.compatible.riemannianBundle
  have hh31 : αform.1 ∈ SymplecticGeometry.complexHarmonicForms
      (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
      (Nat.add_sub_of_le (show (3 : ℤ).toNat + (1 : ℤ).toNat ≤
        2 * Module.finrank ℂ (Fin 4 → ℂ) from by simp [Module.finrank_pi])) := by
    have hh := hαharm31
    rw [dif_pos (show (3 : ℤ).toNat + (1 : ℤ).toNat ≤
      2 * Module.finrank ℂ (Fin 4 → ℂ) from by simp [Module.finrank_pi])] at hh
    exact hh
  have hφ31harm : φ31.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1) :=
    harmonicForms31_of_complexHarmonicForms hσ φ31 hh31
  have hφ31ne : φ31 ≠ 0 := by
    intro hz
    apply hα31ne
    rw [← hφ31class, hz]
    simp
  obtain ⟨ψ, hψval, -⟩ := HodgeAtoms.conj_closedForm_isOfType (AlgebraicGeometry.ComplexPoint Y)
    (3 + 1) 3 1 φ31 (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).mem_typeForms 3 1 ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) φ31.1)).mp hφ31type)
  exact ⟨φ31, ψ, hφ31type, hφ31class, hφ31harm, hφ31ne, hψval⟩


/-- A Kähler metric on the cubic fourfold whose fundamental two-form represents a
multiple of the hyperplane class, and so lies in type `(1,1)`. -/
private lemma kahler31_eta
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)] :
    ∃ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
      (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)))
      (η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2),
      η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ) ∧
      HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η ∈
        (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 1 := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (CompactSpace (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (T2Space (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (SecondCountableTopology (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  have hMetric := primitiveHodgeRiemann_primitive_form_kahler_metric F hF hhom hSmooth
  obtain ⟨m, σ, hσ, hm, η, hη, hclParent⟩ := hMetric
  have hη' : η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) 2).symm
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ) := by
    apply Subtype.ext
    have hv := HodgeAtoms.smoothKFormsToSmoothFormEquiv_val
      (AlgebraicGeometry.ComplexPoint Y) 2
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
    rw [LinearEquiv.apply_symm_apply] at hv
    exact hη.trans hv.symm
  have h11top : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 1 1 = ⊤ :=
    (HodgeAtoms.lowDegreeHodgeDimensions F hF hhom hSmooth 1 (Or.inr (Or.inl rfl))).2
  have hηmem : HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η ∈
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 1 := by
    rw [← HodgeAtoms.deRhamClass_fst_apply, hclParent, h11top]
    exact Submodule.mem_top
  exact ⟨σ, hσ, η, hη', hηmem⟩


/-- Harmonic representatives of a nonzero `(3,1)` class and its conjugate, for a
Kähler metric whose closed two-form represents a multiple of the hyperplane class,
which lies in type `(1,1)`. -/
private lemma harmonic31_alpha31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    {α31 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4}
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (hα31ne : α31 ≠ 0) :
    ∃ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
      (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)))
      (η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2),
      η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ) ∧
      HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η ∈
        (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 1 ∧
      ∃ (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
        (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)),
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) φ31.1 ∈
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y)).typeForms (F := ℂ) 3 1 ∧
        (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
            (3 + 1) φ31 = α31 ∧
        φ31.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
          (fun x v w => by
            convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
              exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
                (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1) ∧
        φ31 ≠ 0 ∧
        ∀ (y : AlgebraicGeometry.ComplexPoint Y)
          (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
          ψ.1.1 y u = starRingEnd ℂ (φ31.1.1 y u) := by
  obtain ⟨σ, hσ, η, hη', hηmem⟩ := kahler31_eta F hF hhom hSmooth Y hY
  obtain ⟨φ31, ψ, hφ31type, hφ31class, hφ31harm, hφ31ne, hψval⟩ :=
    harmonic31_phi F hF hhom hSmooth Y hY σ hσ h31 hα31ne
  exact ⟨σ, hσ, η, hη', hηmem, φ31, ψ, hφ31type, hφ31class, hφ31harm, hφ31ne, hψval⟩


/-- The de Rham class of the conjugate form is the `(1,3)` part of the real class. -/
private lemma conj_class31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (hfinite4 : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).homology n))
    (EUC : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) 4 ≅
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hEUC : EUC = (HomologicalComplex.homologyFunctor _ _ 4).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).1)
    (conjC : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hconjC31 : ∀ x, EUC.hom
      ((HodgeAtoms.complexConjugation (AlgebraicGeometry.ComplexPoint Y) hfinite4 (3 + 1)).1
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (3 + 1)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ
            (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).1.symm).hom.hom x)) = conjC x)
    (α31 α13 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hα13eq : α13 = conjC α31)
    (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (hψval : ∀ (y : AlgebraicGeometry.ComplexPoint Y)
      (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
      ψ.1.1 y u = starRingEnd ℂ (φ31.1.1 y u))
    (hφ31class : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) φ31 = α31) :
    (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
        (3 + 1) ψ = α13 := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (CompactSpace (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (T2Space (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (SecondCountableTopology (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    inferInstanceAs (IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
  have hψclass : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) ψ = α13 := by
    have h1 := HodgeAtoms.deRhamClassMap_conj (AlgebraicGeometry.ComplexPoint Y) hfinite4
      (3 + 1) φ31 ψ hψval
    dsimp only at h1
    have hφmap : HodgeAtoms.deRhamClassMap (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31 = α31 := by
      rw [← HodgeAtoms.deRhamClass_fst_apply]
      exact hφ31class
    rw [hφmap] at h1
    have hback : EUC.hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (3 + 1)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ
            (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).1.symm).hom.hom
          (HodgeAtoms.deRhamClassMap (E := Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y) (3 + 1) ψ)) =
        HodgeAtoms.deRhamClassMap (E := Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) (3 + 1) ψ := by
      rw [hEUC]
      exact eu_hom_coeff_hom_apply (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) _
    have h2 := congrArg EUC.hom h1
    rw [hconjC31, hα13eq.symm, hback] at h2
    rw [HodgeAtoms.deRhamClass_fst_apply]
    exact h2.symm
  exact hψclass


/-- The `(4,2)` Hodge piece of a smooth cubic fourfold is zero. -/
private lemma bot42_of_top33
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (hprojEmb : ∃ m : ℕ, ∃ f : AlgebraicGeometry.ComplexPoint Y →
      TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 4 2 = ⊥ := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have h33top : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 3 = ⊤ :=
    (HodgeAtoms.lowDegreeHodgeDimensions F hF hhom hSmooth 3
      (Or.inr (Or.inr (Or.inl rfl)))).2
  exact hodge_piece_bot31 (p := 4) (q := 2) (p' := 3) (q' := 3)
    (AlgebraicGeometry.ComplexPoint Y) 6 hprojEmb (by norm_num) (by norm_num)
    (by norm_num) h33top


/-- The de Rham class of a `(3,1)` form lies in the `(3,1)` piece. -/
private lemma phi_mem31
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (α31 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (hφ31class : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) φ31 = α31) :
    HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31 ∈
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 3 1 := by
  have h1 : HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31 =
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
        (3 + 1) φ31 := by
    rw [← HodgeAtoms.deRhamClass_fst_apply]
  rw [h1, hφ31class]
  exact h31

/-- The cup of the Kähler two-form class with a primitive `(3,1)` class vanishes,
since the `(4,2)` piece is zero. -/
private lemma cup_eta31_eq_zero
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (h42bot : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 4 2 = ⊥)
    (η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2)
    (hηmem : HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η ∈
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 1)
    (α31 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (hφ31class : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) φ31 = α31)
    (hφmem : HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31 ∈
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 3 1) :
    (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℂ
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 (3 + 1) (2 + (3 + 1)) rfl
      (HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η)
      (HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31) = 0 := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  exact cup_eq_zero_of_piece_bot31 (E := Fin 4 → ℂ) (p := 1) (q := 1) (r := 3) (s := 1)
    (AlgebraicGeometry.ComplexPoint Y) h42bot hηmem hφmem


/-- The Kähler form wedged with a primitive `(3,1)` form vanishes, from the
vanishing of the corresponding cup product. -/
private lemma wedge31_eq_zero
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)))
    (η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2)
    (hη' : η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) 2).symm
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
    (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (hφ31harm : φ31.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
            (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1))
    (hcup0 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℂ
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 2 (3 + 1) (2 + (3 + 1)) rfl
      (HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η)
      (HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) (3 + 1) φ31) = 0) :
    (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
        2 (3 + 1)
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) φ31.1 = 0 :=
  HodgeAtoms.kahlerWedge_eq_zero_of_cup_eq_zero σ hσ (3 + 1) η hη' φ31 hφ31harm hcup0

/-- The `(6,2)` Hodge piece of a smooth cubic fourfold is zero. -/
private lemma bot62_of_top44
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (hprojEmb : ∃ m : ℕ, ∃ f : AlgebraicGeometry.ComplexPoint Y →
      TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 6 2 = ⊥ := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have h44top : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 4 4 = ⊤ :=
    (HodgeAtoms.lowDegreeHodgeDimensions F hF hhom hSmooth 4
      (Or.inr (Or.inr (Or.inr rfl)))).2
  exact hodge_piece_bot31 (p := 6) (q := 2) (p' := 4) (q' := 4)
    (AlgebraicGeometry.ComplexPoint Y) 8 hprojEmb (by norm_num) (by norm_num)
    (by norm_num) h44top


/-- The `(2,6)` Hodge piece of a smooth cubic fourfold is zero. -/
private lemma bot26_of_top44
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (hprojEmb : ∃ m : ℕ, ∃ f : AlgebraicGeometry.ComplexPoint Y →
      TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 6 = ⊥ := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have h44top : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 4 4 = ⊤ :=
    (HodgeAtoms.lowDegreeHodgeDimensions F hF hhom hSmooth 4
      (Or.inr (Or.inr (Or.inr rfl)))).2
  exact hodge_piece_bot31 (p := 2) (q := 6) (p' := 4) (q' := 4)
    (AlgebraicGeometry.ComplexPoint Y) 8 hprojEmb (by norm_num) (by norm_num)
    (by norm_num) h44top


/-- From the value of the `(3,1)`-`(1,3)` cup on the fundamental class, the real
self-intersection of the sum class is negative. -/
private lemma q_neg_of_cup31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (h62bot : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 6 2 = ⊥)
    (h26bot : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 2 6 = ⊥)
    (c : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (α31 α13 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (h13 : α13 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 1 3)
    (v : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4)
    (hsum : α31 + α13 = c v)
    (q_R : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 → ℝ)
    (hqv : ((q_R v v : ℝ) : ℂ) =
      ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularKronecker ℂ 8
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℂ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl
          (c v) (c v))).hom
        (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.integral_complex_fundamental_class 4 Y)))))
    {r : ℝ} (hr_neg : r < 0)
    (hr_cup : ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularKronecker ℂ 8
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℂ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl
          α31 α13)).hom
        (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.integral_complex_fundamental_class 4 Y)))) = (r : ℂ)) :
    q_R v v < 0 := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hcup31 : (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl α31 α31 = 0 := by
    exact cup_eq_zero_of_piece_bot31 (p := 3) (q := 1) (r := 3) (s := 1) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) h62bot h31 h31
  have hcup13 : (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl α13 α13 = 0 := by
    exact cup_eq_zero_of_piece_bot31 (p := 1) (q := 3) (r := 1) (s := 3) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) h26bot h13 h13
  have hcommcup : (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl α13 α31 =
      (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl α31 α13 :=
    singularCup_comm_four31 (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)) α13 α31
  have hcupcv : (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl (c v) (c v) =
      2 • (TopCat.of (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl α31 α13 := by
    rw [← hsum]
    simp only [map_add, LinearMap.add_apply, hcup31, hcup13, hcommcup, two_smul, zero_add, add_zero]
  have hq : ((q_R v v : ℝ) : ℂ) = ((2 * r : ℝ) : ℂ) := by
    rw [hqv, hcupcv]
    simp [map_smul, hr_cup]
  have hqr : q_R v v = 2 * r := Complex.ofReal_injective hq
  rw [hqr]
  linarith [hr_neg]


/-- The cup computation: a real class whose complexification is the sum of a `(3,1)`
class and its conjugate has negative self-intersection, via the `(3,1)` Hodge-Riemann
positivity theorem and the vanishing of the diagonal cups. -/
private lemma cup_neg31_of_alpha31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hY : Y = («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom]
    [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [CompactSpace (AlgebraicGeometry.ComplexPoint Y)]
    [T2Space (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y)]
    (hprojEmb : ∃ m : ℕ, ∃ f : AlgebraicGeometry.ComplexPoint Y →
      TauCeti.ComplexProjectiveSpace m,
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    (hfinite4 : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).homology n))
    (EUC : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) 4 ≅
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hEUC : EUC = (HomologicalComplex.homologyFunctor _ _ 4).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).1)
    (conjC : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hconjC31 : ∀ x, EUC.hom
      ((HodgeAtoms.complexConjugation (AlgebraicGeometry.ComplexPoint Y) hfinite4 (3 + 1)).1
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (3 + 1)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ
            (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).1.symm).hom.hom x)) = conjC x)
    (c : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (α31 α13 : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (h31 : α31 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 3 1)
    (h13 : α13 ∈ (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 1 3)
    (hα13eq : α13 = conjC α31)
    (v : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4)
    (hsum : α31 + α13 = c v)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)))
    (η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2)
    (hη' : η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) 2).symm
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
    (hηmem : HodgeAtoms.deRhamClassMap (AlgebraicGeometry.ComplexPoint Y) 2 η ∈
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 1)
    (φ31 : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (hφ31type : (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) φ31.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).typeForms (F := ℂ) 3 1)
    (hφ31class : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) φ31 = α31)
    (hφ31harm : φ31.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
            (E := Fin 4 → ℂ) x _).symm)).2.2.1 (3 + 1))
    (hφ31ne : φ31 ≠ 0)
    (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1))
    (hψval : ∀ (y : AlgebraicGeometry.ComplexPoint Y)
      (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
      ψ.1.1 y u = starRingEnd ℂ (φ31.1.1 y u))
    (q_R : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4 → ℝ)
    (hqv : ((q_R v v : ℝ) : ℂ) =
      ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularKronecker ℂ 8
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℂ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl
          (c v) (c v))).hom
        (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.integral_complex_fundamental_class 4 Y))))) :
    q_R v v < 0 := by
  subst hY
  let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hψclass := conj_class31 F hF hhom hSmooth Y rfl hfinite4 EUC hEUC conjC hconjC31
    α31 α13 hα13eq φ31 ψ hψval hφ31class
  have h42bot := bot42_of_top33 F hF hhom hSmooth Y rfl hprojEmb
  have hcup0 := cup_eta31_eq_zero F hF hhom hSmooth Y rfl h42bot η hηmem α31 h31 φ31
    hφ31class (phi_mem31 Y φ31 α31 h31 hφ31class)
  have hprim := wedge31_eq_zero Y σ hσ η hη' φ31 hφ31harm hcup0
  obtain ⟨r, hr_neg, hr_cup⟩ :=
    primitiveHodgeRiemann_primitive_form_positive31 F hF hhom hSmooth σ hσ φ31 ψ
      hφ31type hψval hprim hφ31ne
  rw [hφ31class, hψclass] at hr_cup
  exact q_neg_of_cup31 F hF hhom hSmooth Y rfl
    (bot62_of_top44 F hF hhom hSmooth Y rfl hprojEmb)
    (bot26_of_top44 F hF hhom hSmooth Y rfl hprojEmb) c α31 α13 h31 h13 v hsum q_R hqv
    hr_neg hr_cup


/-- For a smooth cubic fourfold, every nonzero real degree-four class whose complexification
lies in `H^{3,1} ⊕ H^{1,3}` has negative self-intersection. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann31"]
theorem primitive_hodge_riemann31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso
        (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H31 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 3 1
    let H13 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 1 3
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let P31_R : Set H4_R :=
      { v | c v ∈ H31 ⊔ H13 }
    ∀ (v : H4_R), v ∈ P31_R → v ≠ 0 → q_R v v < 0 := by
  intro _fourfold Y X _cp bundleData L hL h EU H4_R H4_C c H31 H13 pairings _q_C q_R P31_R v hv hne
  letI : Module ℂ H4_C := inferInstanceAs
    (Module ℂ (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4))
  haveI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have hprojEmb := HodgeAtoms.complexPoint_projective_embedding Y 4
  letI : Module ℂ H4_C := inferInstanceAs
    (Module ℂ (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4))
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  have hspec := Classical.choose_spec
    (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
  have hv' : c v ∈ H31 ⊔ H13 := hv
  obtain ⟨α31, h31, α13, h13, hsum⟩ := Submodule.mem_sup.mp hv'
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hfinite4 : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (AlgebraicGeometry.ComplexPoint Y))).homology n) :=
    fun n => HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
      𝓘(ℝ, Fin 4 → ℂ) n (AlgebraicGeometry.ComplexPoint Y)
  let conjC : (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) →
      (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) := fun x =>
    (EU ℂ).hom ((HodgeAtoms.complexConjugation (AlgebraicGeometry.ComplexPoint Y)
      hfinite4 4).1 ((EU ℂ).inv x))
  obtain ⟨hα31ne, hα13eq⟩ := alpha31_conj31 (AlgebraicGeometry.ComplexPoint Y) hfinite4
    hprojEmb (EU ℂ) (EU ℝ) rfl rfl c (fun w => rfl) conjC (fun x => rfl) h31 h13 hsum hne
  obtain ⟨σ, hσ, η, hη', hηmem, φ31, ψ, hφ31type, hφ31class, hφ31harm, hφ31ne, hψval⟩ :=
    harmonic31_alpha31 F hF hhom hSmooth Y rfl h31 hα31ne
  exact cup_neg31_of_alpha31 F hF hhom hSmooth Y rfl hprojEmb hfinite4 (EU ℂ) rfl conjC
    (fun x => rfl) c α31 α13 h31 h13 hα13eq v hsum σ hσ η hη' hηmem φ31 hφ31type hφ31class
    hφ31harm hφ31ne ψ hψval q_R ((hspec.2 v v).trans (hspec.1 (c v) (c v)))

end


