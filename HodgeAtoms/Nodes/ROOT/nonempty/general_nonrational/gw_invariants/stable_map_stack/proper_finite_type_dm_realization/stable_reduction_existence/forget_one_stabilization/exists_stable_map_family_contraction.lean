module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.gw.stable_map_family_contraction
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.basics
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.forgotten_polarization_degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_by_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_fibre_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_target_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_markings_descend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_fibre_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.genus_zero_stable_source_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.is_grothendieck_projective_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_count_eq_valence_add_numMarkings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.blowup_cohomology_zero_finrank_eq_card_vertex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.finite_surjection_cohomology_zero_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.prestable_blowup_cokernel_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import StacksFrontier.AlgebraicGeometry.RestrictIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.StableMapContraction

universe u

namespace HodgeAtoms

/-- On a genus-zero `n`-pointed prestable curve over an algebraically closed field `K`, every
vertex of the dual graph has genus zero: comparing the Euler characteristic of the blowup along
the singular subscheme with that of the curve gives `∑ v, C.dualGraph.genus v = 0`. -/
theorem dualGraph_genus_eq_zero_of_genusZero {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (hGenus : Stack.GenusZero C.toBase)
    (v : C.dualGraph.Vertex) : C.dualGraph.genus v = 0 := by
  classical
  have hsumGenus : ∑ u : C.dualGraph.Vertex, C.dualGraph.genus u = 0 := by
    let : ((C.total.singularLocus K).blowup).Over (Spec (.of K)) :=
      ⟨(C.total.singularLocus K).blowupToBase ≫ C.total ↘ Spec (.of K)⟩
    have hnodal : AtWorstNodalOfRelativeDimensionOne (C.total ↘ Spec (.of K)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
    have : Surjective (C.total.singularLocus K).blowupToBase :=
      C.total.surjective_blowupToBase_singularLocus hnodal
    obtain ⟨hNoethX, hredX, -, -, hdimX, hfin, hmod, hdom⟩ :=
      prestableBlowupInstances (K := K) C.total
    have : AlgebraicGeometry.IsNoetherian C.total := hNoethX
    have : IsFinite (C.total.singularLocus K).blowupToBase := hfin
    have : IsModification (C.total.singularLocus K).blowupToBase := hmod
    have : IsSchemeTheoreticallyDominant (C.total.singularLocus K).blowupToBase := hdom
    have : IsReduced C.total := hredX
    have : ((C.total.singularLocus K).blowupToBase).IsOver (Spec (.of K)) := ⟨rfl⟩
    have : IsProper (((C.total.singularLocus K).blowup) ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper ((C.total.singularLocus K).blowupToBase ≫ C.toBase))
    have : FiniteDimensional K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) :=
      finiteDimensional_cohomology_of_isProper K _ _ 0
    have : FiniteDimensional K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1) :=
      finiteDimensional_cohomology_of_isProper K _ _ 1
    have hB0 : Module.finrank K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) =
        Fintype.card C.dualGraph.Vertex :=
      blowup_cohomology_zero_finrank_eq_card_vertex C
    have hB1 : Module.finrank K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1) =
        ∑ u : C.dualGraph.Vertex, C.dualGraph.genus u := by
      let U : C.dualGraph.Vertex → ((C.total.singularLocus K).blowup).Opens :=
        fun u => C.total.blowupComponent (C.total.dualGraphVertexEquiv C.markingPoint u)
      have hcover : ⨆ u, U u = ⊤ := by
        rw [eq_top_iff]
        intro b _
        rw [TopologicalSpace.Opens.mem_iSup]
        let w := TauCeti.irreducibleComponentOf b
        refine ⟨(C.total.dualGraphVertexEquiv C.markingPoint).symm w, ?_⟩
        change b ∈ (C.total.blowupComponent (K := K) _ :
          Set (C.total.singularLocus K).blowup)
        rw [Scheme.coe_blowupComponent, Equiv.apply_symm_apply]
        exact TauCeti.mem_irreducibleComponentOf b
      have hdisj : _root_.Pairwise (Function.onFun Disjoint U) := by
        intro u w huw
        dsimp only [Function.onFun]
        rw [disjoint_iff]
        ext b
        refine ⟨fun ⟨hbu, hbw⟩ ↦ False.elim ?_, fun h ↦ h.elim⟩
        have hbu' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint u) :
            Set (C.total.singularLocus K).blowup) := by
          rw [← Scheme.coe_blowupComponent (K := K)]
          exact hbu
        have hbw' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint w) :
            Set (C.total.singularLocus K).blowup) := by
          rw [← Scheme.coe_blowupComponent (K := K)]
          exact hbw
        have hu : TauCeti.irreducibleComponentOf b =
            C.total.dualGraphVertexEquiv C.markingPoint u :=
          irreducibleComponentOf_eq_iff.mpr hbu'
        have hw : TauCeti.irreducibleComponentOf b =
            C.total.dualGraphVertexEquiv C.markingPoint w :=
          irreducibleComponentOf_eq_iff.mpr hbw'
        exact huw ((C.total.dualGraphVertexEquiv C.markingPoint).injective (hu.symm.trans hw))
      have eTriv : ∀ u : C.dualGraph.Vertex,
          (Scheme.Modules.restrictFunctor (U u).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj ≅
            (InvertibleSheaf.trivial (U u).toScheme).obj := fun u =>
        (Scheme.Modules.restrictFunctor (U u).ι).mapIso
            (InvertibleSheaf.trivialObjIsoUnit (C.total.singularLocus K).blowup) ≪≫
          Scheme.Modules.restrictUnitIso (U u).ι ≪≫
          (InvertibleSheaf.trivialObjIsoUnit (U u).toScheme).symm
      have hterm : ∀ u : C.dualGraph.Vertex,
          Module.finrank K (Scheme.Modules.Cohomology
            ((Scheme.Modules.restrictFunctor (U u).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) =
            C.dualGraph.genus u := by
        intro u
        rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv u) 1).finrank_eq,
          ← Scheme.genus_def, Scheme.dualGraph_genus]
      have hfd : ∀ u : C.dualGraph.Vertex, FiniteDimensional K
          (Scheme.Modules.Cohomology
            ((Scheme.Modules.restrictFunctor (U u).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) := by
        intro u
        let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv u) 1
        have hfin : FiniteDimensional K (Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial (U u).toScheme).obj 1) := inferInstance
        exact Module.Finite.equiv e.symm
      calc Module.finrank K (Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1)
          = ∑ u : C.dualGraph.Vertex, Module.finrank K
              (Scheme.Modules.Cohomology
                ((Scheme.Modules.restrictFunctor (U u).ι).obj
                  (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) :=
            @Scheme.Modules.finrank_cohomology_eq_sum_clopenCover _ _ _ U K _ _ hcover hdisj _ 1 hfd
        _ = ∑ u : C.dualGraph.Vertex, C.dualGraph.genus u :=
            Finset.sum_congr rfl fun u _ => hterm u
    have hchiB : Scheme.Modules.eulerCharBelow K (C.total.singularLocus K).blowup
        (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 2 =
        (Fintype.card C.dualGraph.Vertex : ℤ) -
          ∑ u : C.dualGraph.Vertex, (C.dualGraph.genus u : ℤ) := by
      rw [Scheme.Modules.eulerCharBelow_two, hB0, hB1, Nat.cast_sum]
    have hchiX : Scheme.Modules.eulerCharBelow K C.total
        (InvertibleSheaf.trivial C.total).obj 2 = 1 := by
      have := genusZeroCurve_structure_sheaf_h1_vanishing hGenus
      have h1fin : Module.finrank K
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C.total).obj 1) = 0 := by
        let : Module K (Scheme.Modules.Cohomology
            (SheafOfModules.unit C.total.ringCatSheaf) 1) :=
          Scheme.Modules.cohomologyBaseModule K C.total _ 1
        rw [(Scheme.Modules.trivialCohomologyBaseLinearEquiv K C.total 1).finrank_eq]
        exact Module.finrank_zero_of_subsingleton
      rw [Scheme.Modules.eulerCharBelow_two, genusZeroCurve_structure_sheaf_h0_rank_one, h1fin]
      norm_num
    have hGamma : (Module.finrank K
        Γ((Limits.cokernel
          (SheafOfModules.unitToPushforwardObjUnit
            (C.total.singularLocus K).blowupToBase.toRingCatSheafHom) : C.total.Modules),
          ⊤) : ℤ) =
        (Fintype.card C.dualGraph.Vertex : ℤ) - 1 := by
      have hsurj := finiteSurjection_cohomology_zero_rank hGenus
        (C.total.singularLocus K).blowupToBase
      have hGammaEq : Module.finrank K
          Γ((Limits.cokernel
            (SheafOfModules.unitToPushforwardObjUnit
              (C.total.singularLocus K).blowupToBase.toRingCatSheafHom) : C.total.Modules),
            ⊤) =
          Module.finrank K (Scheme.Modules.Cohomology
            (Limits.cokernel
              (SheafOfModules.unitToPushforwardObjUnit
                (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) :=
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C.total _).symm.finrank_eq
      rw [hGammaEq]
      have hZ : (Module.finrank K (Scheme.Modules.Cohomology
          (Limits.cokernel
            (SheafOfModules.unitToPushforwardObjUnit
              (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) : ℤ) =
          (Fintype.card C.dualGraph.Vertex : ℤ) - 1 := by
        rw [hB0] at hsurj
        omega
      exact hZ
    have heuler := Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification K hdimX
      (C.total.singularLocus K).blowupToBase
    rw [hchiB, hchiX, hGamma] at heuler
    have hsumZ : (∑ u : C.dualGraph.Vertex, (C.dualGraph.genus u : ℤ)) = 0 := by omega
    rw [← Nat.cast_sum] at hsumZ
    exact_mod_cast hsumZ
  exact (Finset.sum_eq_zero_iff.mp hsumGenus) v (Finset.mem_univ v)

/-- **One-step iteration witness on a geometric fibre.** Given a morphism `d : Ft° ⟶ Gt` from the
forgotten-last-mark map of a stable genus-zero `(n + 1)`-pointed prestable map `Ft` over `Spec K`
to a stable `n`-pointed prestable map `Gt`, which is surjective and is either an isomorphism or
contracts the unique exceptional component `E₀` (containing the last mark and having three special
points) to a closed point `p₀` while being an isomorphism away from `p₀`, `d` satisfies the
`iteration` clause of `StableMapFamilyContraction` (with `m = 0` in the isomorphism case and
`m = 1` in the contraction case). -/
theorem iteration_of_forgottenMark_fibre_data
    (K : Type u) [Field K] [IsAlgClosed K] {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType qK] {n : ℕ}
    (Ft : PrestableMap qK (n + 1)) (hFt : Ft.IsStableFiber) (hgFt : Stack.GenusZero Ft.curve.toBase)
    (Gt : PrestableMap qK n) (hGt : Gt.IsStableFiber)
    (d : (Ft.reindex Fin.castSuccEmb) ⟶ Gt) (hsurj : Function.Surjective d.curve.hom)
    (hcases : IsIso d.curve.hom ∨
      ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3)
    (hthird : ∀ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
      {Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (p₀ : Gt.curve.total) (hp₀ : IsClosed ({p₀} : Set Gt.curve.total)),
        d.curve.hom ⁻¹' {p₀} = E ∧ (d.curve.hom '' E).Subsingleton ∧
        IsIso (pullback.snd d.curve.hom (Scheme.Opens.ι (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : Gt.curve.total.Opens)))) :
    ∃ (m : ℕ) (X : Fin (m + 1) → PrestableMap qK n)
      (step : ∀ j : Fin m, X j.castSucc ⟶ X j.succ)
      (p : ∀ j : Fin (m + 1), X 0 ⟶ X j)
      (e₀ : X 0 ≅ Ft.reindex Fin.castSuccEmb) (e : X (Fin.last m) ≅ Gt),
      p 0 = 𝟙 _ ∧ (∀ j : Fin m, p j.succ = p j.castSucc ≫ step j) ∧
      e₀.inv ≫ p (Fin.last m) ≫ e.hom = d ∧
      (∀ j : Fin m,
        Function.Surjective (step j).curve.hom ∧
        let E : Set (Set (X j.castSucc).curve.total) :=
          {Z | ∃ v : (X j.castSucc).curve.dualGraph.Vertex,
            (X j.castSucc).IsContractedVertex v ∧
            (X j.castSucc).curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
            let C := (X j.castSucc).curve
            Z = (C.total.singularLocus K).blowupToBase ''
              (C.total.dualGraphVertexEquiv C.markingPoint v : Set _)}
        (∀ Z ∈ E, ((step j).curve.hom '' Z).Subsingleton) ∧
        (step j).curve.hom ⁻¹' ((step j).curve.hom '' ⋃₀ E) = ⋃₀ E ∧
        ∀ W : (X j.succ).curve.total.Opens,
          Disjoint (W : Set (X j.succ).curve.total) ((step j).curve.hom '' ⋃₀ E) →
            IsIso ((step j).curve.hom ∣_ W)) ∧
      (X (Fin.last m)).IsStableFiber := by
  classical
  rcases hcases with hiso | ⟨E₀, hE₀, hmark₀, hsp₀⟩
  · -- Case 1: `d` is an isomorphism; take `m = 0` and `X 0 = Gt`.
    have : IsIso d := (PrestableMap.isIso_iff_isIso_hom d).mpr hiso
    refine ⟨0, fun _ => Gt, fun j => Fin.elim0 j, fun _ => 𝟙 Gt,
      (asIso d).symm, Iso.refl Gt, rfl, fun j => Fin.elim0 j, by simp,
      fun j => Fin.elim0 j, hGt⟩
  · -- Case 2: unique exceptional component `E₀`; take `m = 1` with `X 0 = Ft°` and `X 1 = Gt`.
    obtain ⟨p₀, hp₀, hpre, hsub, hisoU⟩ := hthird E₀ hE₀ hmark₀ hsp₀
    let F0 : PrestableMap qK n := Ft.reindex Fin.castSuccEmb
    let X : Fin 2 → PrestableMap qK n := fun
      | ⟨0, _⟩ => F0
      | ⟨1, _⟩ => Gt
    let step : ∀ j : Fin 1, X j.castSucc ⟶ X j.succ := fun
      | ⟨0, _⟩ => d
    let p : ∀ j : Fin 2, X 0 ⟶ X j := fun
      | ⟨0, _⟩ => 𝟙 F0
      | ⟨1, _⟩ => d
    refine ⟨1, X, step, p, Iso.refl F0, Iso.refl Gt, rfl, ?_, by change 𝟙 F0 ≫ d ≫ 𝟙 Gt = d; simp, ?_, hGt⟩
    · rintro ⟨j, hj⟩
      obtain rfl : j = 0 := by omega
      exact (Category.id_comp d).symm
    · rintro ⟨j, hj⟩
      obtain rfl : j = 0 := by omega
      -- Now `X j.castSucc = F0`, `X j.succ = Gt`, `step j = d`.
      change Function.Surjective d.curve.hom ∧
        let E : Set (Set F0.curve.total) :=
          {Z | ∃ v : F0.curve.dualGraph.Vertex,
            F0.IsContractedVertex v ∧
            F0.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
            Z = (F0.curve.total.singularLocus K).blowupToBase ''
              (F0.curve.total.dualGraphVertexEquiv F0.curve.markingPoint v : Set _)}
        (∀ Z ∈ E, (d.curve.hom '' Z).Subsingleton) ∧
        d.curve.hom ⁻¹' (d.curve.hom '' ⋃₀ E) = ⋃₀ E ∧
        ∀ W : Gt.curve.total.Opens,
          Disjoint (W : Set Gt.curve.total) (d.curve.hom '' ⋃₀ E) →
            IsIso (d.curve.hom ∣_ W)
      -- Identify the set `E` of nonpositive contracted components of `F0` as `{E₀}`.
      set E : Set (Set F0.curve.total) :=
        {Z | ∃ v : F0.curve.dualGraph.Vertex,
          F0.IsContractedVertex v ∧
          F0.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
          Z = (F0.curve.total.singularLocus K).blowupToBase ''
            (F0.curve.total.dualGraphVertexEquiv F0.curve.markingPoint v : Set _)} with hEdef
      obtain ⟨eV, heV, hclV⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K n F0.curve
      have : AlgebraicGeometry.IsNoetherian Ft.curve.total :=
        Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Ft.curve.toBase
      have hH1_Ft := Stack.A0 Ft.curve.toBase hgFt
      have hE_eq : E = {E₀} := by
        ext Z
        simp only [hEdef, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v, hvC, hvDeg, rfl⟩
          let Zv : Set Ft.curve.total := (F0.curve.total.singularLocus K).blowupToBase ''
            (F0.curve.total.dualGraphVertexEquiv F0.curve.markingPoint v : Set _)
          have hZv_eq : Zv = (eV v : Set F0.curve.total) := (heV v).symm
          have hZv_mem : Zv ∈ irreducibleComponents Ft.curve.total := hZv_eq ▸ (eV v).2
          have hZv_sub : (Ft.map '' Zv).Subsingleton := (F0.isContractedVertex_iff_image v).mp hvC
          have hZv_contr : Ft.IsContractedComponent Zv :=
            (PrestableMap.isContractedComponent_iff Ft).mpr ⟨hZv_mem, hZv_sub⟩
          let S_Ft : Set Ft.curve.total :=
            {y : Ft.curve.total | y ∈ Zv ∧
              (y ∉ Ft.curve.toBase.smoothLocus ∨ ∃ i, y ∈ Set.range (Ft.curve.marking i))}
          let S_F0 : Set Ft.curve.total :=
            {y : Ft.curve.total | y ∈ Zv ∧
              (y ∉ (Ft.curve.reindex Fin.castSuccEmb).toBase.smoothLocus ∨
                ∃ i, y ∈ Set.range ((Ft.curve.reindex Fin.castSuccEmb).marking i))}
          have h3 : 3 ≤ S_Ft.ncard :=
            Stack.A5 Ft hgFt hFt hZv_contr
          have hA3 : S_F0.ncard ≤
              F0.curve.dualGraph.valence v + F0.curve.dualGraph.numMarkings v :=
            Stack.A3_specialPoints_blowupComponent_le F0.curve v
          have hle2 : F0.curve.dualGraph.valence v + F0.curve.dualGraph.numMarkings v ≤ 2 := by
            rw [TauCeti.DualGraph.logCanonicalDegree_def] at hvDeg
            omega
          have hm_mem : Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K) ∈ Zv := by
            by_contra hm_not
            have hD1 : S_Ft = S_F0 ∪ Zv ∩ {Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} :=
              (Stack.D1 Ft.curve Zv).1
            have hset_eq : S_Ft = S_F0 := by
              rw [hD1]
              ext y
              simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, or_iff_left_iff_imp]
              rintro ⟨hyZ, rfl⟩
              exact (hm_not hyZ).elim
            have hcard_eq := congrArg Set.ncard hset_eq
            omega
          have hm_sm : Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K) ∈
              Ft.curve.toBase.smoothLocus :=
            Ft.curve.range_marking_subset_smoothLocus (Fin.last n) ⟨IsLocalRing.closedPoint K, rfl⟩
          exact Set.mem_singleton_iff.mpr
            (Stack.eq_of_mem_smoothLocus_irreducibleComponents Ft.curve.toBase hm_sm
              hZv_mem hE₀.mem_irreducibleComponents hm_mem (hmark₀ (Set.mem_singleton _)))
        · intro hZE
          rw [Set.mem_singleton_iff.mp hZE]
          let v : F0.curve.dualGraph.Vertex := eV.symm ⟨E₀, hE₀.mem_irreducibleComponents⟩
          have hv_img : (F0.curve.total.singularLocus K).blowupToBase ''
              (F0.curve.total.dualGraphVertexEquiv F0.curve.markingPoint v : Set _) = E₀ := by
            have h1 := heV v
            have h2 : (eV v : Set F0.curve.total) = E₀ :=
              congrArg Subtype.val (eV.apply_symm_apply ⟨E₀, hE₀.mem_irreducibleComponents⟩)
            exact h1.symm.trans h2
          refine ⟨v, ?_, ?_, hv_img.symm⟩
          · exact (F0.isContractedVertex_iff_image v).mpr (hv_img ▸ hE₀.subsingleton_image)
          · -- Show `F0.curve.dualGraph.logCanonicalDegree v ≤ 0`: genus is 0, valence + marks = 2.
            have hgv : F0.curve.dualGraph.genus v = 0 :=
              dualGraph_genus_eq_zero_of_genusZero F0.curve hgFt v
            have hnodal : AtWorstNodalOfRelativeDimensionOne (F0.curve.total ↘ Spec (.of K)) :=
              PrestableFamily.atWorstNodalOfRelativeDimensionOne
            have : IsFinite (F0.curve.total.singularLocus K).blowupToBase :=
              F0.curve.total.isFinite_blowupToBase_singularLocus hnodal
            let w := F0.curve.total.dualGraphVertexEquiv F0.curve.markingPoint v
            let ζ : F0.curve.total :=
              (F0.curve.total.singularLocus K).blowupToBase w.property.1.genericPoint
            have hgen_eq : ζ = hE₀.mem_irreducibleComponents.1.genericPoint := by
              have hcl_img : closure ({ζ} : Set F0.curve.total) = E₀ := by
                rw [show ({ζ} : Set F0.curve.total) =
                    (F0.curve.total.singularLocus K).blowupToBase '' {w.property.1.genericPoint}
                    from (Set.image_singleton).symm,
                  (IsClosedMap.closure_image_eq_of_continuous
                    (F0.curve.total.singularLocus K).blowupToBase.isClosedMap
                    (F0.curve.total.singularLocus K).blowupToBase.continuous _),
                  hclV w, hv_img]
              have hg1 : IsGenericPoint ζ E₀ := hcl_img
              have hg2 : IsGenericPoint hE₀.mem_irreducibleComponents.1.genericPoint E₀ :=
                hE₀.mem_irreducibleComponents.1.isGenericPoint_genericPoint
                  (isClosed_of_mem_irreducibleComponents E₀ hE₀.mem_irreducibleComponents)
              exact hg1.eq hg2
            have hval_add : specialPointCount F0.curve
                hE₀.mem_irreducibleComponents.1.genericPoint =
                F0.curve.dualGraph.valence v + F0.curve.dualGraph.numMarkings v :=
              specialPointCount_eq_valence_add_numMarkings F0.curve v hgen_eq
            have : AlgebraicGeometry.IsNoetherian F0.curve.total :=
              Stacks.AlgebraicGeometry.isNoetherian_of_isProper K F0.curve.toBase
            let S_Ft : Set Ft.curve.total :=
              {y : Ft.curve.total | y ∈ E₀ ∧
                (y ∉ Ft.curve.toBase.smoothLocus ∨ ∃ i, y ∈ Set.range (Ft.curve.marking i))}
            let S_F0 : Set Ft.curve.total :=
              {y : Ft.curve.total | y ∈ E₀ ∧
                (y ∉ (Ft.curve.reindex Fin.castSuccEmb).toBase.smoothLocus ∨
                  ∃ i, y ∈ Set.range ((Ft.curve.reindex Fin.castSuccEmb).marking i))}
            let m : Ft.curve.total := Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
            have hncard_F0 : specialPointCount F0.curve
                hE₀.mem_irreducibleComponents.1.genericPoint = S_F0.ncard :=
              Stack.specialPointCount_eq_ncard_of_component (C := F0.curve) hH1_Ft
                hE₀.mem_irreducibleComponents
            have hncard_Ft : S_Ft.ncard = 3 := by
              rw [← Stack.specialPointCount_eq_ncard_of_component (C := Ft.curve) hH1_Ft
                hE₀.mem_irreducibleComponents]
              exact hsp₀
            have hD1 : S_Ft = S_F0 ∪ E₀ ∩ {m} ∧ m ∉ S_F0 := Stack.D1 Ft.curve E₀
            have hmE₀ : m ∈ E₀ := hmark₀ (Set.mem_singleton _)
            have hU_eq : S_Ft = S_F0 ∪ {m} := by
              rw [hD1.1]
              ext y
              simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
              constructor
              · rintro (h | ⟨_, hy⟩)
                · exact Or.inl h
                · exact Or.inr hy
              · rintro (h | rfl)
                · exact Or.inl h
                · exact Or.inr ⟨hmE₀, rfl⟩
            have hfinFt : S_Ft.Finite :=
              Set.finite_of_ncard_ne_zero (by omega)
            have hfinF0 : S_F0.Finite := by
              refine hfinFt.subset fun y hy => ?_
              rw [hU_eq]; exact Or.inl hy
            have hdisj_m : Disjoint S_F0 {m} :=
              Set.disjoint_singleton_right.mpr hD1.2
            have hcard_rel : S_Ft.ncard = S_F0.ncard + 1 := by
              rw [hU_eq, Set.ncard_union_eq hdisj_m hfinF0 (Set.finite_singleton m),
                Set.ncard_singleton]
            rw [TauCeti.DualGraph.logCanonicalDegree_def, hgv]
            omega
      have hsUnion : ⋃₀ E = E₀ := by
        rw [hE_eq]
        exact Set.sUnion_singleton E₀
      have himg_E₀ : d.curve.hom '' E₀ = {p₀} := by
        ext y
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hxE, rfl⟩
          have hx : x ∈ d.curve.hom ⁻¹' {p₀} := hpre.symm ▸ hxE
          exact hx
        · intro hy
          rw [hy]
          obtain ⟨x, hxE⟩ := hE₀.mem_irreducibleComponents.1.nonempty
          have hx : x ∈ d.curve.hom ⁻¹' {p₀} := hpre.symm ▸ hxE
          exact ⟨x, hxE, hx⟩
      refine ⟨hsurj, ?_, ?_, ?_⟩
      · intro Z hZ
        rw [hE_eq] at hZ
        exact (Set.mem_singleton_iff.mp hZ) ▸ hsub
      · rw [hsUnion, himg_E₀]
        exact hpre
      · intro W hWdisj
        rw [hsUnion, himg_E₀, Set.disjoint_singleton_right] at hWdisj
        let U : Gt.curve.total.Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
        have hWU : W ≤ U := fun y hy => fun hyp => hWdisj (hyp ▸ hy)
        have : IsIso (pullback.snd d.curve.hom U.ι) := hisoU
        have hfac : d.curve.hom ∣_ U =
            (pullbackRestrictIsoRestrict d.curve.hom U).inv ≫ pullback.snd d.curve.hom U.ι := by
          rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict d.curve.hom U, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        have hisoU_res : IsIso (d.curve.hom ∣_ U) := by rw [hfac]; infer_instance
        exact Stacks.RestrictIso.isIso_morphismRestrict_of_le d.curve.hom hWU hisoU_res

/-- **Existence of a stable-map family contraction for forgetting the last marking.** Let `F` be a
stable genus-zero `(n + 1)`-pointed prestable map to a separated Grothendieck-projective target
`q : V ⟶ S` over an arbitrary base scheme `S`, satisfying the stable-range condition on every
geometric fibre (`3 ≤ n` or `F` is nonconstant on that fibre). Then the `n`-pointed map
`F.reindex Fin.castSuccEmb` obtained by forgetting the last marking admits a
`StableMapFamilyContraction`. -/
theorem nonempty_stableMapFamilyContraction_reindex {S V : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    [IsSeparated q] [IsGrothendieckProjective q] (F : PrestableMap q (n + 1))
    (hF : PrestableMap.IsStableMap F) (hg : Stack.GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton) :
    Nonempty (StableMapFamilyContraction q n (F.reindex Fin.castSuccEmb)) := by
  let F0 : PrestableMap q n := F.reindex Fin.castSuccEmb
  -- Step 1 (P2): Fibrewise very ample sheaf `H` and degree bounds for `L` on `F0`.
  obtain ⟨H, hnonneg, hzero, -, hpos⟩ :=
    exists_forgotten_polarization_degrees q n F hF hg hstableRange
  let L : InvertibleSheaf F0.curve.total := stableMapPolarization F0.curve F0.map H
  -- Step 2 (P4): Contract by the sections of `L`.
  obtain ⟨Y, p, c₀, hc₀, hp, hflat, hfp, hsurj, hcapp₀, hdeg⟩ :=
    exists_contraction_of_componentDegree_nonneg F0.curve.toBase hg L hnonneg hpos
  let c : F.curve.total ⟶ Y := c₀
  have hc : c ≫ p = F.curve.toBase := hc₀
  have : IsProper p := hp
  have : Flat p := hflat
  have : LocallyOfFinitePresentation p := hfp
  have : Surjective c := hsurj
  have hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map F.curve.toBase g p g c (𝟙 _) (𝟙 _)
        (by simpa using hc.symm) (by simp)).app W) := hcapp₀
  -- Characterize contracted components on each geometric fibre.
  have hchar : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total)
      (hv : v ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton ↔
        ((F.pullback t).IsContractedComponent v ∧
          {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback t).curve hv.1.genericPoint = 3) := by
    intro K _ _ t v hv
    have h1 := hdeg K t v hv
    have h2 := hzero K t v hv
    exact h1.trans (h2.trans ⟨fun ⟨hE, hmark, hsp⟩ => ⟨hE, hmark, hsp⟩,
      fun ⟨hE, hmark, hsp⟩ => ⟨hE, hmark, hsp⟩⟩)
  -- Stable-range hypothesis ensures no geometric fibre is contracted to a single point.
  have hnotall : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total),
      v ∈ irreducibleComponents ↥(F.pullback t).curve.total →
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton →
        ∃ w ∈ irreducibleComponents ↥(F.pullback t).curve.total, w ≠ v := by
    intro K _ _ t v hv hvsub
    obtain ⟨hE, -, hsp⟩ := (hchar K t v hv).mp hvsub
    by_contra hno
    push Not at hno
    have hv_univ : v = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w, hw, hxw⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
        isIrreducible_singleton
      exact (hno w hw) ▸ hxw (Set.mem_singleton x)
    have hrange_sub : (Set.range (F.pullback t).map).Subsingleton := by
      have heq : (F.pullback t).map '' v = Set.range (F.pullback t).map := by
        rw [hv_univ, Set.image_univ]
      rw [← heq]
      exact hE.subsingleton_image
    have hn3 : 3 ≤ n := (hstableRange K t).resolve_right (not_not.mpr hrange_sub)
    -- Then `v = Set.univ` contains all `n + 1 ≥ 4` distinct markings, contradicting `Sp(v).ncard = 3`.
    let Ft := F.pullback t
    have : AlgebraicGeometry.IsNoetherian Ft.curve.total :=
      Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Ft.curve.toBase
    have hSp_card : {y : Ft.curve.total | y ∈ v ∧
        (y ∉ Ft.curve.toBase.smoothLocus ∨ ∃ i, y ∈ Set.range (Ft.curve.marking i))}.ncard = 3 := by
      rw [← Stack.specialPointCount_eq_ncard_of_component
        (Stack.A0 Ft.curve.toBase (Stack.GenusZero.of_isPullback
          (IsPullback.of_hasPullback F.curve.toBase t) hg)) hv]
      exact hsp
    have hSp_fin : {y : Ft.curve.total | y ∈ v ∧
        (y ∉ Ft.curve.toBase.smoothLocus ∨ ∃ i, y ∈ Set.range (Ft.curve.marking i))}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    let mkPt : Fin (n + 1) → Ft.curve.total := fun i =>
      Ft.curve.marking i (IsLocalRing.closedPoint K)
    have hmk_inj : Function.Injective mkPt := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (Ft.curve.pairwise_disjoint_range hne)
        ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, hij.symm⟩
    have hmk_sub : Set.range mkPt ⊆ {y : Ft.curve.total | y ∈ v ∧
        (y ∉ Ft.curve.toBase.smoothLocus ∨ ∃ i, y ∈ Set.range (Ft.curve.marking i))} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨hv_univ ▸ Set.mem_univ _, Or.inr ⟨i, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
    have hle := Set.ncard_le_ncard hmk_sub hSp_fin
    have hcard_range : (Set.range mkPt).ncard = n + 1 := by
      rw [Set.ncard_range_of_injective hmk_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  -- Step 3 (P5 + P7): Prestable target family, descended map to `V`, and descended markings.
  have hprop := contraction_forgotten_mark_fibre_properties F hg p c hc hcapp hchar hnotall
  have : PrestableFamily p := hprop.1
  have hdich := hprop.2
  obtain ⟨hdisj_marks, hsm_marks⟩ :=
    contraction_markings_descend F hg p c hc hcapp hchar hnotall
  obtain ⟨g, hcg, hgq⟩ := exists_map_target_of_contraction F hg p c hc hcapp hchar hnotall
  let targetCurve : PointedPrestableFamily S n :=
    { total := Y
      toBase := p
      marking := fun i => F.curve.marking i.castSucc ≫ c
      marking_comp_toBase := fun i => by rw [Category.assoc, hc, F.curve.marking_comp_toBase]
      pairwise_disjoint_range := hdisj_marks
      range_marking_subset_smoothLocus := hsm_marks }
  let target : PrestableMap q n :=
    { curve := targetCurve
      map := g
      w := hgq }
  let cMap : F0 ⟶ target :=
    { curve :=
        { hom := c
          hom_comp_toBase := hc
          marking_comp_hom := fun _ => rfl }
      hom_comp_map := hcg }
  -- Step 4: Projectivity of `c`, forgotten-mark fibre contraction, genus zero, and stability.
  have hc_proj : IsGrothendieckProjective cMap.curve.hom :=
    isGrothendieckProjective_of_isGrothendieckProjective_comp_of_isSeparated p cMap.curve.hom
      (hc.symm ▸ isGrothendieckProjective_curve_toBase_of_isStableMap_genusZero q F hF hg)
  have hfiber : IsForgottenMarkFiberContraction F target (Fin.last n)
      cMap.curve.hom cMap.curve.hom_comp_toBase :=
    (isForgottenMarkFiberContraction_iff F target (Fin.last n)
      cMap.curve.hom cMap.curve.hom_comp_toBase).mpr hdich
  have hgTarget : Stack.GenusZero target.curve.toBase :=
    Stack.genusZero_target_of_stableMapFamilyContraction_reindex hfiber hg
  have hTargetStable : target.IsStableMap := by
    rw [PrestableMap.isStableMap_iff]
    intro K _ _ s
    have hdt_hom : (PrestableMap.pullbackMap s cMap).curve.hom =
        pullback.map F.curve.toBase s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) := by
      rw [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
      rfl
    have hsurj_s : Function.Surjective (PrestableMap.pullbackMap s cMap).curve.hom := by
      rw [hdt_hom]
      exact IsForgottenMarkFiberContraction.pullback_surjective F target (Fin.last n)
        cMap.curve.hom cMap.curve.hom_comp_toBase hfiber K s
    obtain ⟨hcases_s, hiff_s, hthird_s⟩ := hdich K s
    exact Stack.stableFiber_of_contraction_data
      ((PrestableMap.isStableMap_iff F).mp hF K s)
      (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase s) hg)
      (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback target.curve.toBase s) hgTarget)
      (PrestableMap.pullbackMap s cMap) hsurj_s
      (hdt_hom.symm ▸ hcases_s) (hdt_hom.symm ▸ hiff_s)
      (fun E hE hm hsp => hdt_hom.symm ▸ hthird_s E hE hm hsp)
  -- Step 5: Assemble the `StableMapFamilyContraction`.
  refine ⟨⟨target, cMap, hc_proj, hTargetStable, ?_⟩⟩
  intro K _ _ s
  have hdt_hom : (PrestableMap.pullbackMap s cMap).curve.hom =
      pullback.map F.curve.toBase s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) := by
    rw [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
    rfl
  have hsurj_s : Function.Surjective (PrestableMap.pullbackMap s cMap).curve.hom := by
    rw [hdt_hom]
    exact IsForgottenMarkFiberContraction.pullback_surjective F target (Fin.last n)
      cMap.curve.hom cMap.curve.hom_comp_toBase hfiber K s
  obtain ⟨hcases_s, -, hthird_s⟩ := hdich K s
  exact iteration_of_forgottenMark_fibre_data K (F.pullback s)
    ((PrestableMap.isStableMap_iff F).mp hF K s)
    (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase s) hg)
    (target.pullback s) ((PrestableMap.isStableMap_iff target).mp hTargetStable K s)
    (PrestableMap.pullbackMap s cMap) hsurj_s
    (hdt_hom.symm ▸ hcases_s)
    (fun E hE hm hsp => hdt_hom.symm ▸ hthird_s E hE hm hsp)

end HodgeAtoms
