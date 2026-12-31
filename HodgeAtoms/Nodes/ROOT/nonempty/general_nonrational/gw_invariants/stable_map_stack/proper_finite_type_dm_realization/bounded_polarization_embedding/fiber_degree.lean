module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.iff_log_canonical
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.component_open_iso
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.projective_curve_pullback_o1_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_component_h1_zero
import Mathlib.Algebra.Homology.ShortComplex.Linear

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The fibre degrees of the stable-map polarization are positive on each normalized
component and sum to `3 * d + n - 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree"]
theorem stableMapPolarization_fiberDegree
    (n : ℕ) (d : ℤ) (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (.of ℂ))) [Nonempty S.left]
    (ξ : Stack.MarkedMapObject Y.structureMap S.hom n)
    (hStable : PrestableMap.IsStableMap ξ.of.obj)
    (hGenus : Stack.GenusZero ξ.of.obj.curve.toBase)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let p := pullback.fst ξ.of.obj.curve.toBase s
      let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      letI : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (p ≫ f)).obj H) = d) :
    let e : ℤ := 3 * d + n - 2
    0 ≤ d ∧ 1 ≤ e ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let C := (ξ.of.obj.pullback s).curve
        let p := pullback.fst ξ.of.obj.curve.toBase s
        let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
        let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
        let A := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
        letI : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
          ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
        let nodal := prestableFamily_geometricFiber_nodal ξ.of.obj.curve.toBase K s
        letI : IsReduced C.total := nodal.1
        incidenceGraphIsTree (dualGraph K C.total C.toBase nodal.2.1 (by
          intro x hx _ algebra hAlgebra
          subst hAlgebra
          exact nodal.2.2 x hx)) ∧
        InvertibleSheaf.eulerDegree K A = e ∧
          ∀ (v : Set C.total) (hv : v ∈ irreducibleComponents C.total),
            let g := C.total.fromSpecResidueField hv.1.genericPoint
            let ν := g.fromNormalization
            letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
            let s_v := {x : g.normalization | ν x ∉ C.toBase.smoothLocus ∨
              ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard
            let d_v := InvertibleSheaf.eulerDegree K
              ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)
            let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj A)
            (∃ j : g.normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
              j.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
                Spec.map (CommRingCat.ofHom
                  (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
                ν ≫ C.toBase) ∧
            0 ≤ d_v ∧ a_v = -2 + (s_v : ℤ) + 3 * d_v ∧ 1 ≤ a_v := by
  classical
  dsimp only
  have hFiber : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let e : ℤ := 3 * d + n - 2
      let C := (ξ.of.obj.pullback s).curve
      let p := pullback.fst ξ.of.obj.curve.toBase s
      let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      let A := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
      letI : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
      let nodal := prestableFamily_geometricFiber_nodal ξ.of.obj.curve.toBase K s
      letI : IsReduced C.total := nodal.1
      0 ≤ d ∧ 1 ≤ e ∧
      incidenceGraphIsTree (dualGraph K C.total C.toBase nodal.2.1 (by
        intro x hx _ algebra hAlgebra
        subst hAlgebra
        exact nodal.2.2 x hx)) ∧
      InvertibleSheaf.eulerDegree K A = e ∧
        ∀ (v : Set C.total) (hv : v ∈ irreducibleComponents C.total),
          let g := C.total.fromSpecResidueField hv.1.genericPoint
          let ν := g.fromNormalization
          letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
          let s_v := {x : g.normalization | ν x ∉ C.toBase.smoothLocus ∨
            ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard
          let d_v := InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)
          let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj A)
          (∃ j : g.normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
            j.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
              ν ≫ C.toBase) ∧
          0 ≤ d_v ∧ a_v = -2 + (s_v : ℤ) + 3 * d_v ∧ 1 ≤ a_v := by
    intro K _ _ s
    dsimp only
    let e : ℤ := 3 * d + n - 2
    let C := (ξ.of.obj.pullback s).curve
    let p := pullback.fst ξ.of.obj.curve.toBase s
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let A := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
    let : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
      ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
    have : PrestableFamily C.toBase := C.prestableFamily
    have : IsProper (C.total ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper C.toBase)
    let φℂ : ℂ →+* K :=
      (Scheme.ΓSpecIso (.of K)).hom.hom.comp
        (((s ≫ S.hom).appTop.hom).comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)
    let : Algebra ℂ K := φℂ.toAlgebra
    let nodal := prestableFamily_geometricFiber_nodal ξ.of.obj.curve.toBase K s
    let : IsReduced C.total := nodal.1
    have hD : TauCeti.IsPureDimensional 1 C.total :=
      TauCeti.isPureDimensional_iff.mpr (fun Z hZ => by
        change topologicalKrullDim Z = 1
        exact nodal.2.1 Z hZ)
    have : ConnectedSpace C.total :=
      (GeometricallyConnected.geometrically_connectedSpace (f := C.toBase)) (𝟙 (Spec (.of K)))
        (𝟙 C.total) C.toBase (IsPullback.id_horiz C.toBase)
    have : Nonempty C.total := inferInstance
    have hH1 : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1) :=
      hGenus K s
    have hpa : arithmeticGenus K C.total (pure_dimension_one_bound C.total hD) = 0 :=
      (arithmetic_genus_formula K C.total hD).2.2.mpr hH1
    have hGZN := genus_zero_normalization K C.total hD
      (fun q hq => (nodalPoint_alternatives_iff K C.total hD q hq).mpr (by
        dsimp only
        rw [nonempty_algEquiv_completedNodeAlgebra_zero_iff]
        exact nodal.2.2 q hq)) hpa
    have hTree : incidenceGraphIsTree (dualGraph K C.total C.toBase nodal.2.1 (by
        intro x hx _ algebra hAlgebra
        subst hAlgebra
        exact nodal.2.2 x hx)) := hGZN.2.2.2.2
    -- Base change of the stable-map polarization to the fibre `C`.
    have sq : IsPullback p C.toBase ξ.of.obj.curve.toBase s :=
      IsPullback.of_hasPullback ξ.of.obj.curve.toBase s
    have hmark : ∀ j, C.marking j ≫ p = s ≫ ξ.of.obj.curve.marking j :=
      fun j => ξ.of.obj.curve.pullback_marking_fst s j
    let eA : A ≅ stableMapPolarization C (p ≫ f) H :=
      Stack.stableMapPolarizationPullbackIso ξ.of.obj.curve C sq hmark rfl H
    -- Finite normalization geometry for `C.total`.
    have hCompleted : ∀ (x : C.total), IsClosed ({x} : Set C.total) →
        ∀ [_hPrime : (C.toBase x).asIdeal.IsPrime]
          [A_alg : Algebra K (C.total.presheaf.stalk x)],
        A_alg = RingHom.toAlgebra ((C.toBase.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of K) (C.toBase x)).inv.hom.comp
            (algebraMap K (Localization.AtPrime (C.toBase x).asIdeal)))) →
        (Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (C.total.presheaf.stalk x))
              (C.total.presheaf.stalk x)) (PowerSeries K)) ∨
          Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (C.total.presheaf.stalk x))
              (C.total.presheaf.stalk x))
            (MvPowerSeries (Fin 2) K ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                  Set (MvPowerSeries (Fin 2) K))))) := by
      intro x hx _ A_alg hA_alg
      subst hA_alg
      exact nodal.2.2 x hx
    have hgeom :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
        K C.total C.toBase nodal.2.1 hCompleted
    let gAll := Sigma.desc (fun W : irreducibleComponents C.total =>
      C.total.fromSpecResidueField W.property.1.genericPoint)
    have : QuasiCompact gAll := hgeom.2.2.2.1
    have : QuasiSeparated gAll := hgeom.2.2.2.2.1
    have : IsNoetherian gAll.normalization := hgeom.2.2.2.2.2.1
    -- The normalization over the scheme of generic points is the same scheme over `C.total`.
    have hgeomG := generic_point_normalization_geometry K C.total C.toBase nodal.2.1
    have : QuasiCompact C.total.fromGenericPointScheme := hgeomG.choose
    have : QuasiSeparated C.total.fromGenericPointScheme := hgeomG.choose_spec.choose
    obtain ⟨φ, hφ⟩ : ∃ φ : gAll.normalization ≅ C.total.fromGenericPointScheme.normalization,
        φ.hom ≫ C.total.fromGenericPointScheme.fromNormalization = gAll.fromNormalization := by
      obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso C.total
      exact ⟨φ.symm, φ.inv_comp_eq.mpr hφ.symm⟩
    have : IsNoetherian C.total.fromGenericPointScheme.normalization :=
      hgeomG.choose_spec.choose_spec.choose
    -- Component-level results.
    have hComp : ∀ (v : Set C.total) (hv : v ∈ irreducibleComponents C.total),
        let g := C.total.fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
        let s_v := {x : g.normalization | ν x ∉ C.toBase.smoothLocus ∨
          ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard
        let d_v := InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)
        let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj A)
        (∃ j : g.normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
          j.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
            ν ≫ C.toBase) ∧
        0 ≤ d_v ∧ a_v = -2 + (s_v : ℤ) + 3 * d_v ∧ 1 ≤ a_v := by
      intro v hv
      dsimp only
      let g := C.total.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      let : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
      let s_v := {x : g.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard
      let d_v := InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)
      let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj A)
      obtain ⟨ZG, hZG, hclosureG, -, -, -, -, -, eG, heG⟩ := hGZN.2.2.2.1 ⟨v, hv⟩
      obtain ⟨hZ, a, ha⟩ := exists_irreducibleComponentOpen_iso φ hZG
      let Z : Set gAll.normalization := φ.hom ⁻¹' ZG
      have hφ_apply (x : gAll.normalization) :
          C.total.fromGenericPointScheme.fromNormalization (φ.hom x) =
            gAll.fromNormalization x := by
        rw [← Scheme.Hom.comp_apply, hφ]
      have hclosure : closure (gAll.fromNormalization '' Z) = v := by
        refine Eq.trans (congrArg closure ?_) hclosureG
        ext d
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨φ.hom x, hx, hφ_apply x⟩
        · rintro ⟨x, hx, rfl⟩
          have hxx : φ.hom (φ.inv x) = x := by
            rw [← Scheme.Hom.comp_apply, φ.inv_hom_id]
            rfl
          exact ⟨φ.inv x, by change φ.hom (φ.inv x) ∈ ZG; rwa [hxx], by rw [← hφ_apply, hxx]⟩
      have hSmoothZ := hgeom.2.2.2.2.2.2.2.2.2.2.2.1 Z hZ
      have hIntZ := (hgeom.2.2.2.2.2.2.2.2.2.2.2.2.1 Z hZ).2
      let eP1 : (gAll.normalization.irreducibleComponentOpen Z).toScheme ≅
          Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) := a ≪≫ eG
      have heP1 : eP1.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
          (gAll.normalization.irreducibleComponentOpen Z).ι ≫
            gAll.fromNormalization ≫ C.toBase := by
        rw [← Proj.toSpecCoeff_def]
        calc
          _ = a.hom ≫ eG.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
            Category.assoc _ _ _
          _ = a.hom ≫ (C.total.fromGenericPointScheme.normalization.irreducibleComponentOpen ZG).ι ≫
              C.total.fromGenericPointScheme.fromNormalization ≫ C.toBase :=
            congrArg (a.hom ≫ ·) heG
          _ = (a.hom ≫ (C.total.fromGenericPointScheme.normalization.irreducibleComponentOpen
              ZG).ι) ≫ C.total.fromGenericPointScheme.fromNormalization ≫ C.toBase :=
            (Category.assoc _ _ _).symm
          _ = ((gAll.normalization.irreducibleComponentOpen Z).ι ≫ φ.hom) ≫
              C.total.fromGenericPointScheme.fromNormalization ≫ C.toBase :=
            congrArg (· ≫ C.total.fromGenericPointScheme.fromNormalization ≫ C.toBase) ha
          _ = (gAll.normalization.irreducibleComponentOpen Z).ι ≫
              (φ.hom ≫ C.total.fromGenericPointScheme.fromNormalization) ≫ C.toBase := by
            simp only [Category.assoc]
          _ = _ := congrArg (fun m => (gAll.normalization.irreducibleComponentOpen Z).ι ≫
            m ≫ C.toBase) hφ
      have hH1Z : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit (gAll.normalization.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1) :=
        normalization_component_h1_zero K C.total hD nodal.2.2 hpa ⟨v, hv⟩ Z hZ hclosure
      obtain ⟨ψ, hψ⟩ := component_normalization_iso K C.total C.toBase v hv Z hZ hclosure
      have hP1 : ∃ j : g.normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
          j.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
            ν ≫ C.toBase := by
        refine ⟨ψ ≪≫ eP1, ?_⟩
        calc (ψ ≪≫ eP1).hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0)))
            = ψ.hom ≫ (eP1.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
                Spec.map (CommRingCat.ofHom
                  (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0)))) :=
              Category.assoc _ _ _
          _ = ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
                gAll.fromNormalization ≫ C.toBase := congrArg (ψ.hom ≫ ·) heP1
          _ = (ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
                gAll.fromNormalization) ≫ C.toBase := by simp only [Category.assoc]
          _ = ν ≫ C.toBase := congrArg (· ≫ C.toBase) hψ
      -- Structural instances on `g.normalization` from `ψ` and `finite_normalization_geometry`.
      have hOpenZ : IsOpenImmersion (gAll.normalization.irreducibleComponentι Z hZ) :=
        hgeom.2.2.2.2.2.2.2.2.2.2.1 Z hZ
      have hcarrier : (gAll.normalization.irreducibleComponentOpen Z).carrier = Z := by
        rcases hgeom.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hDisj, hUniqZ, _⟩
        change (⋃₀ (irreducibleComponents gAll.normalization \ {Z}))ᶜ = Z
        ext x
        constructor
        · intro hx
          by_contra hxz
          obtain ⟨W, ⟨hW, hxW⟩, -⟩ := hUniqZ x
          exact hx (Set.mem_sUnion.mpr ⟨W, ⟨hW, fun h => hxz (h ▸ hxW)⟩, hxW⟩)
        · intro hxZ hxmem
          obtain ⟨W, ⟨hW, hWneq⟩, hxW⟩ := Set.mem_sUnion.mp hxmem
          exact Set.disjoint_left.mp (hDisj Z W hZ hW (fun h => hWneq h.symm)) hxZ hxW
      have hrange1 : Set.range (gAll.normalization.irreducibleComponentι Z hZ) = Z := by
        rw [Scheme.irreducibleComponentι]
        exact (Scheme.IdealSheafData.range_subschemeι
          (I := gAll.normalization.irreducibleComponentIdeal Z hZ)).trans rfl
      have hrange2 : Set.range (gAll.normalization.irreducibleComponentOpen Z).ι = Z := by
        rw [Scheme.Opens.range_ι]
        exact hcarrier
      let eZ := IsOpenImmersion.isoOfRangeEq
        (gAll.normalization.irreducibleComponentι Z hZ)
        (gAll.normalization.irreducibleComponentOpen Z).ι (hrange1.trans hrange2.symm)
      have hfac : eZ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι =
          gAll.normalization.irreducibleComponentι Z hZ :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hSmoothOpen : SmoothOfRelativeDimension 1
          ((gAll.normalization.irreducibleComponentOpen Z).ι ≫ gAll.fromNormalization ≫ C.toBase) := by
        have hSm : SmoothOfRelativeDimension 1
            (eZ.hom ≫ ((gAll.normalization.irreducibleComponentOpen Z).ι ≫
              gAll.fromNormalization ≫ C.toBase)) := by
          rw [← Category.assoc, hfac]
          exact hSmoothZ
        have hcancel : SmoothOfRelativeDimension (0 + 1)
            (eZ.inv ≫ (eZ.hom ≫ ((gAll.normalization.irreducibleComponentOpen Z).ι ≫
              gAll.fromNormalization ≫ C.toBase))) := inferInstance
        simpa only [Iso.inv_hom_id_assoc] using hcancel
      have hSmoothNorm : SmoothOfRelativeDimension 1 (ν ≫ C.toBase) := by
        have hψ' : ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
            gAll.fromNormalization = ν := hψ
        rw [← hψ', Category.assoc, Category.assoc]
        have hcancel : SmoothOfRelativeDimension (0 + 1)
            (ψ.hom ≫ ((gAll.normalization.irreducibleComponentOpen Z).ι ≫
              gAll.fromNormalization ≫ C.toBase)) := inferInstance
        simpa only [zero_add] using hcancel
      have : SmoothOfRelativeDimension 1 (g.normalization ↘ Spec (.of K)) := hSmoothNorm
      have : Smooth (g.normalization ↘ Spec (.of K)) := hSmoothNorm.smooth
      have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField K C.toBase hv.1.genericPoint
      have : IsProper (g.normalization ↘ Spec (.of K)) :=
        inferInstanceAs (IsProper (ν ≫ C.toBase))
      have : IsLocallyNoetherian (Spec (.of K)) :=
        inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
      have : IsLocallyNoetherian g.normalization :=
        LocallyOfFiniteType.isLocallyNoetherian (g.normalization ↘ Spec (.of K))
      have : IsIntegral g.normalization := by
        have hIntOpen : IsIntegral (gAll.normalization.irreducibleComponentOpen Z).toScheme :=
          @IsIntegral.of_isIso _ _ hIntZ eZ.hom eZ.isIso_hom
        exact @IsIntegral.of_isIso _ _ hIntOpen ψ.inv ψ.isIso_inv
      have hDimNorm : topologicalKrullDim g.normalization = 1 :=
        @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          K inferInstance g.normalization (g.normalization ↘ Spec (.of K)) inferInstance 1 inferInstance
      have : g.normalization.IsCurveOver K :=
        Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hDimNorm⟩
      have : IsRegular g.normalization :=
        IsRegular.of_smooth (g.normalization ↘ Spec (.of K))
      have : ∀ y : CodimensionOnePoint g.normalization,
          IsDiscreteValuationRing (g.normalization.presheaf.stalk y) := fun y =>
        inferInstance
      have hCoheight : ∀ y : g.normalization, Order.coheight y ≤ 1 :=
        Scheme.IsCurveOver.coheight_le_one (k := K)
      have hFD1 : FiniteDimensional K
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
        finiteDimensional_cohomology_one_normalization_fromSpecResidueField K C.toBase hv.1.genericPoint
      -- Genus of `g.normalization` is `0`.
      have hGenusZeroNorm : g.normalization.genus K = 0 := by
        have hSubUnit : Subsingleton (Scheme.Modules.Cohomology
            (SheafOfModules.unit g.normalization.ringCatSheaf) 1) := by
          let : (gAll.normalization.irreducibleComponentOpen Z).toScheme.Over (Spec (.of K)) :=
            ⟨(gAll.normalization.irreducibleComponentOpen Z).ι ≫ gAll.fromNormalization ≫ C.toBase⟩
          have : ψ.hom.IsOver (Spec (.of K)) := ⟨by
            change ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
              gAll.fromNormalization ≫ C.toBase = ν ≫ C.toBase
            calc ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
                  gAll.fromNormalization ≫ C.toBase
                = (ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
                    gAll.fromNormalization) ≫ C.toBase := by simp only [Category.assoc]
              _ = ν ≫ C.toBase := congrArg (· ≫ C.toBase) hψ⟩
          let eUnit : (Scheme.Modules.pullback ψ.hom).obj
              (SheafOfModules.unit (gAll.normalization.irreducibleComponentOpen Z).toScheme.ringCatSheaf) ≅
              SheafOfModules.unit g.normalization.ringCatSheaf :=
            Scheme.Modules.pullbackObjUnitIso ψ.hom
          have hSubPB : Subsingleton (Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback ψ.hom).obj
                (SheafOfModules.unit (gAll.normalization.irreducibleComponentOpen Z).toScheme.ringCatSheaf)) 1) :=
            @Equiv.subsingleton _ _
              (ψ.hom.cohomologyPullbackBaseLinearEquivOfIsIso K
                (SheafOfModules.unit (gAll.normalization.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1).toEquiv
              hH1Z
          exact @Equiv.subsingleton _ _
            (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eUnit 1).symm.toEquiv hSubPB
        have hSubTriv : Subsingleton (Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial g.normalization).obj 1) := by
          rw [InvertibleSheaf.trivial_obj]
          exact @Equiv.subsingleton _ _
            (Scheme.Modules.cohomologyBaseLinearEquivOfIso K
              (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1).toEquiv
            hSubUnit
        rw [Scheme.genus_def]
        exact Module.finrank_zero_of_subsingleton
      -- Step (c2): `0 ≤ d_v` and `¬ contracted → 1 ≤ d_v`.
      have hcommBase : (p ≫ f ≫ i.left) ≫ (standardProjectiveO1 N).1.hom =
          C.toBase ≫ (s ≫ S.hom) := by
        have hiw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
        have hξw : ξ.of.obj.map ≫ pullback.snd Y.structureMap S.hom = ξ.of.obj.curve.toBase :=
          ξ.of.obj.w
        have hpb1 : pullback.fst Y.structureMap S.hom ≫ Y.structureMap =
            pullback.snd Y.structureMap S.hom ≫ S.hom := pullback.condition
        have hpb2 : pullback.fst ξ.of.obj.curve.toBase s ≫ ξ.of.obj.curve.toBase =
            pullback.snd ξ.of.obj.curve.toBase s ≫ s := pullback.condition
        dsimp only [C, p, f]
        rw [Category.assoc, Category.assoc, Category.assoc, hiw, hpb1,
          ← Category.assoc ξ.of.obj.map, hξw,
          ← Category.assoc (pullback.fst ξ.of.obj.curve.toBase s), hpb2, Category.assoc]
        rfl
      have hcommφ : (ν ≫ p ≫ f ≫ i.left) ≫ (standardProjectiveO1 N).1.hom =
          (g.normalization ↘ Spec (.of K)) ≫ (s ≫ S.hom) :=
        (Category.assoc ν (p ≫ f ≫ i.left) (standardProjectiveO1 N).1.hom).trans
          ((congrArg (ν ≫ ·) hcommBase).trans (Category.assoc ν C.toBase (s ≫ S.hom)).symm)
      have hd_eq : d_v =
          ((InvertibleSheaf.pullback (ν ≫ p ≫ f ≫ i.left)).obj (standardProjectiveO1 N).2).eulerDegree K := by
        dsimp only [d_v, H]
        rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk]
        congr 1
        rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
          ← LineBundleClass.pullback_mk]
        calc LineBundleClass.pullback (ν ≫ p ≫ f)
              (LineBundleClass.pullback i.left (LineBundleClass.mk (standardProjectiveO1 N).2))
            = LineBundleClass.pullback ((ν ≫ p ≫ f) ≫ i.left)
                (LineBundleClass.mk (standardProjectiveO1 N).2) :=
              LineBundleClass.pullback_comp (ν ≫ p ≫ f) i.left _
          _ = LineBundleClass.pullback (ν ≫ p ≫ f ≫ i.left)
                (LineBundleClass.mk (standardProjectiveO1 N).2) := by
              congr 1
      have hO1Bounds := projective_curve_pullback_o1_degree
        (s ≫ S.hom) N g.normalization (standardProjectiveO1 N).1.hom
        (ν ≫ p ≫ f ≫ i.left) hcommφ (standardProjectiveO1 N).2 rfl
      have hdv_nonneg : 0 ≤ d_v := hd_eq ▸ hO1Bounds.1
      have hdv_pos_of_not_contracted : ¬ (ξ.of.obj.pullback s).IsContractedComponent v → 1 ≤ d_v := by
        intro hNotC
        rw [hd_eq]
        apply hO1Bounds.2
        intro hSub
        apply hNotC
        rw [PrestableMap.isContractedComponent_iff]
        refine ⟨hv, ?_⟩
        -- Build the closed immersion `V_K ⟶ P^N_ℂ ×_ℂ Spec K` as the base change of `i.left`.
        let qY : pullback (pullback.snd Y.structureMap S.hom) s ⟶
            pullback (standardProjectiveO1 N).1.hom (s ≫ S.hom) :=
          pullback.lift
            (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
              pullback.fst Y.structureMap S.hom ≫ i.left)
            (pullback.snd (pullback.snd Y.structureMap S.hom) s) (by
              have hiw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
              rw [Category.assoc, Category.assoc, hiw, pullback.condition,
                ← Category.assoc, pullback.condition, Category.assoc])
        have hqY_pb : IsPullback qY (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
            pullback.fst Y.structureMap S.hom)
            (pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom)) i.left := by
          have hP1 : IsPullback (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
              pullback.fst Y.structureMap S.hom)
              (pullback.snd (pullback.snd Y.structureMap S.hom) s) Y.structureMap (s ≫ S.hom) :=
            (IsPullback.of_hasPullback (pullback.snd Y.structureMap S.hom) s).paste_horiz
              (IsPullback.of_hasPullback Y.structureMap S.hom)
          have hP2 : IsPullback (pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom))
              (pullback.snd (standardProjectiveO1 N).1.hom (s ≫ S.hom))
              (standardProjectiveO1 N).1.hom (s ≫ S.hom) :=
            IsPullback.of_hasPullback _ _
          have hP1' : IsPullback (pullback.snd (pullback.snd Y.structureMap S.hom) s)
              (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
                pullback.fst Y.structureMap S.hom)
              (s ≫ S.hom) (i.left ≫ (standardProjectiveO1 N).1.hom) := by
            have hiw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
            rw [hiw]
            exact hP1.flip
          have hTop : qY ≫ pullback.snd (standardProjectiveO1 N).1.hom (s ≫ S.hom) =
              pullback.snd (pullback.snd Y.structureMap S.hom) s := pullback.lift_snd _ _ _
          have hLeft : IsPullback qY (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
              pullback.fst Y.structureMap S.hom)
              (pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom)) i.left :=
            IsPullback.of_right (by simpa only [← hTop] using hP1') (by
              have := pullback.lift_fst
                (pullback.fst (pullback.snd Y.structureMap S.hom) s ≫
                  pullback.fst Y.structureMap S.hom ≫ i.left)
                (pullback.snd (pullback.snd Y.structureMap S.hom) s) (by
                  have hiw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
                  rw [Category.assoc, Category.assoc, hiw, pullback.condition,
                    ← Category.assoc, pullback.condition, Category.assoc])
              simpa only [Category.assoc] using this) hP2.flip
          exact hLeft
        have : IsClosedImmersion qY :=
          MorphismProperty.of_isPullback hqY_pb.flip inferInstance
        have hqY_inj : Function.Injective qY :=
          (inferInstance : IsPreimmersion qY).isEmbedding.injective
        have hCompLift : ν ≫ (ξ.of.obj.pullback s).map ≫ qY =
            pullback.lift (ν ≫ p ≫ f ≫ i.left) (g.normalization ↘ Spec (.of K)) hcommφ := by
          apply pullback.hom_ext
          · have hMap : (ξ.of.obj.pullback s).map ≫
                pullback.fst (pullback.snd Y.structureMap S.hom) s = p ≫ ξ.of.obj.map :=
              PrestableMap.pullback_map_fst ξ.of.obj s
            have hBase : (ξ.of.obj.pullback s).map ≫ qY ≫
                pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom) = p ≫ f ≫ i.left := by
              rw [pullback.lift_fst, ← Category.assoc, hMap]
              dsimp only [f]
              exact (Category.assoc p ξ.of.obj.map _).trans
                (congrArg (p ≫ ·) (Category.assoc ξ.of.obj.map _ i.left).symm)
            calc (ν ≫ (ξ.of.obj.pullback s).map ≫ qY) ≫
                  pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom)
                = ν ≫ (ξ.of.obj.pullback s).map ≫ qY ≫
                    pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom) := by
                      simp only [Category.assoc]
              _ = ν ≫ p ≫ f ≫ i.left := congrArg (ν ≫ ·) hBase
              _ = pullback.lift (ν ≫ p ≫ f ≫ i.left) (g.normalization ↘ Spec (.of K)) hcommφ ≫
                    pullback.fst (standardProjectiveO1 N).1.hom (s ≫ S.hom) :=
                      (pullback.lift_fst _ _ _).symm
          · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
            rw [(ξ.of.obj.pullback s).w]
            rfl
        have hRangeν : Set.range ν = v := by
          have hClosedZ : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
          have hFinAll : IsFinite gAll.fromNormalization := hgeom.2.2.2.2.2.2.1
          have hcl : closure (gAll.fromNormalization '' Z) = v := hclosure
          have hImZ : gAll.fromNormalization '' Z = v := by
            rw [← hcl]
            exact (gAll.fromNormalization.isClosedMap Z hClosedZ).closure_eq.symm
          have hψ' : ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫
              gAll.fromNormalization = ν := hψ
          have hcomp_eq : (ν : g.normalization → C.total) =
              (gAll.fromNormalization : gAll.normalization → C.total) ∘
              ((gAll.normalization.irreducibleComponentOpen Z).ι :
                (gAll.normalization.irreducibleComponentOpen Z).toScheme → gAll.normalization) ∘
              (ψ.hom : g.normalization → (gAll.normalization.irreducibleComponentOpen Z).toScheme) := by
            ext x
            change ν x = gAll.fromNormalization
              ((gAll.normalization.irreducibleComponentOpen Z).ι (ψ.hom x))
            rw [← hψ', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
          have hSurjψ : Function.Surjective ψ.hom := fun y =>
            ⟨ψ.inv y, by change (ψ.inv ≫ ψ.hom) y = y; rw [ψ.inv_hom_id]; rfl⟩
          rw [hcomp_eq, Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hSurjψ,
            Set.image_univ, hrange2, hImZ]
        intro y₁ hy₁ y₂ hy₂
        rcases hy₁ with ⟨x₁, hx₁, rfl⟩
        rcases hy₂ with ⟨x₂, hx₂, rfl⟩
        rw [← hRangeν] at hx₁ hx₂
        rcases hx₁ with ⟨z₁, rfl⟩
        rcases hx₂ with ⟨z₂, rfl⟩
        apply hqY_inj
        have hz₁ : qY ((ξ.of.obj.pullback s).map (ν z₁)) =
            (pullback.lift (ν ≫ p ≫ f ≫ i.left) (g.normalization ↘ Spec (.of K)) hcommφ) z₁ := by
          rw [← hCompLift]
          rfl
        have hz₂ : qY ((ξ.of.obj.pullback s).map (ν z₂)) =
            (pullback.lift (ν ≫ p ≫ f ≫ i.left) (g.normalization ↘ Spec (.of K)) hcommφ) z₂ := by
          rw [← hCompLift]
          rfl
        rw [hz₁, hz₂]
        exact hSub ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
      -- Step (c3): `a_v = -2 + (s_v : ℤ) + 3 * d_v`.
      have ha_eq : a_v = -2 + (s_v : ℤ) + 3 * d_v := by
        let ωC := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) C.toBase C.toBase
          (Category.comp_id C.toBase)).1
        let IC := C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
        have hIsoPullA : (InvertibleSheaf.pullback ν).obj A ≅
            (InvertibleSheaf.pullback ν).obj (stableMapPolarization C (p ≫ f) H) :=
          (InvertibleSheaf.pullback ν).mapIso eA
        have ha1 : a_v =
            ((InvertibleSheaf.pullback ν).obj (stableMapPolarization C (p ≫ f) H)).eulerDegree K :=
          InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso hIsoPullA)
        have hClassSplit :
            LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj (stableMapPolarization C (p ≫ f) H)) =
              LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj ωC) *
              LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual IC)) *
              (LineBundleClass.mk ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H) *
               LineBundleClass.mk ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H) *
               LineBundleClass.mk ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)) := by
          unfold stableMapPolarization
          rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
            LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
            LineBundleClass.pullback_mul, ← LineBundleClass.pullback_mk,
            LineBundleClass.pullback_comp, LineBundleClass.mk_tensorProduct,
            LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
            LineBundleClass.pullback_mul, LineBundleClass.pullback_mk,
            LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
        have ha2 : a_v =
            ((InvertibleSheaf.pullback ν).obj ωC).eulerDegree K +
            ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual IC)).eulerDegree K +
            3 * d_v := by
          rw [ha1, ← LineBundleClass.eulerDegree_mk, hClassSplit,
            LineBundleClass.eulerDegree_mul K hCoheight,
            LineBundleClass.eulerDegree_mul K hCoheight,
            LineBundleClass.eulerDegree_mul K hCoheight,
            LineBundleClass.eulerDegree_mul K hCoheight,
            LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
            LineBundleClass.eulerDegree_mk]
          dsimp only [d_v]
          ring
        have hω : ((InvertibleSheaf.pullback ν).obj ωC).eulerDegree K =
            -2 + ({x : g.normalization | ν x ∉ C.toBase.smoothLocus}.ncard : ℤ) := by
          have h := nodal_dualizing_pullback_component_degree K C.total C.toBase v hv
          dsimp only at h
          rw [hGenusZeroNorm] at h
          simpa using h
        have hMark : ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual IC)).eulerDegree K =
            ({x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard : ℤ) :=
          marking_divisor_pullback_component_degree K n C v hv
        -- Split `s_v` into disjoint finite sets of node branches and marked points.
        let SNode : Set g.normalization := {x : g.normalization | ν x ∉ C.toBase.smoothLocus}
        let SMark : Set g.normalization :=
          {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
        have hDisj : Disjoint SNode SMark := by
          rw [Set.disjoint_left]
          intro x hxNode hxMark
          rcases hxMark with ⟨j, hj⟩
          exact hxNode (C.range_marking_subset_smoothLocus j hj)
        have hFinFiber : ∀ y : C.total, (ν ⁻¹' {y}).Finite := fun y =>
          Scheme.Hom.finite_preimage_singleton ν y
        have hFinNodeBase : ((C.toBase.smoothLocus : Set C.total)ᶜ).Finite := by
          rw [← hgeom.2.2.1, compl_compl]
          exact hgeom.1
        have hFinNode : SNode.Finite := by
          have hEq : SNode = ⋃ y ∈ (C.toBase.smoothLocus : Set C.total)ᶜ, ν ⁻¹' {y} := by
            ext x
            simp [SNode]
          rw [hEq]
          exact hFinNodeBase.biUnion fun y _ => hFinFiber y
        have hFinMarkBase : (⋃ j : Fin n, Set.range (C.marking j)).Finite :=
          Set.finite_iUnion fun j => Set.finite_range (C.marking j)
        have hFinMark : SMark.Finite := by
          have hEq : SMark = ⋃ y ∈ (⋃ j : Fin n, Set.range (C.marking j)), ν ⁻¹' {y} := by
            ext x
            simp [SMark]
          rw [hEq]
          exact hFinMarkBase.biUnion fun y _ => hFinFiber y
        have hs_split : s_v = SNode.ncard + SMark.ncard := by
          change (SNode ∪ SMark).ncard = SNode.ncard + SMark.ncard
          exact Set.ncard_union_eq hDisj hFinNode hFinMark
        rw [ha2, hω, hMark, hs_split]
        push_cast
        ring
      -- Step (c4): `1 ≤ a_v`.
      have ha_pos : 1 ≤ a_v := by
        by_cases hCon : (ξ.of.obj.pullback s).IsContractedComponent v
        · have hStabPos := (isStableMap_iff ξ.of.obj).mp hStable K s v hCon
          have hG0 : (g.normalization.genus K : ℤ) = 0 := by exact_mod_cast hGenusZeroNorm
          change 0 < 2 * (g.normalization.genus K : ℤ) - 2 + (s_v : ℤ) at hStabPos
          rw [hG0] at hStabPos
          omega
        · have hdv1 : 1 ≤ d_v := hdv_pos_of_not_contracted hCon
          have hsv0 : (0 : ℤ) ≤ (s_v : ℤ) := Int.natCast_nonneg s_v
          omega
      exact ⟨hP1, hdv_nonneg, ha_eq, ha_pos⟩
    -- Sum over all irreducible components to get `0 ≤ d`, `A.eulerDegree K = e`, and `1 ≤ e`.
    let : IsLocallyNoetherian (Spec (.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
    let : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
    let : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
    let : IsNoetherian C.total := ⟨⟩
    let : Finite (irreducibleComponents C.total) := finite_irreducibleComponents_of_isNoetherian
    let : Fintype (irreducibleComponents C.total) :=
      Fintype.ofFinite (irreducibleComponents C.total)
    have hSumD : d = ∑ v : irreducibleComponents C.total,
        let g := C.total.fromSpecResidueField v.property.1.genericPoint
        letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (g.fromNormalization ≫ p ≫ f)).obj H) := by
      have hTot := nodal_euler_degree_sum_normalizations K C.total C.toBase
        ((InvertibleSheaf.pullback (p ≫ f)).obj H)
      have hDegK : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (p ≫ f)).obj H) = d :=
        hDeg K s
      have hTot' : d = ∑ v : irreducibleComponents C.total,
          let g := C.total.fromSpecResidueField v.property.1.genericPoint
          letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
          InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback g.fromNormalization).obj ((InvertibleSheaf.pullback (p ≫ f)).obj H)) :=
        hDegK.symm.trans hTot
      rw [hTot']
      refine Finset.sum_congr rfl fun v _ => ?_
      let g := C.total.fromSpecResidueField v.property.1.genericPoint
      let : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
      let pf : C.total ⟶ Y.scheme := p ≫ f
      change InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback g.fromNormalization).obj ((InvertibleSheaf.pullback pf).obj H)) =
        InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (g.fromNormalization ≫ pf)).obj H)
      rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk]
      congr 1
      calc LineBundleClass.mk ((InvertibleSheaf.pullback g.fromNormalization).obj
              ((InvertibleSheaf.pullback pf).obj H))
          = LineBundleClass.pullback g.fromNormalization
              (LineBundleClass.mk ((InvertibleSheaf.pullback pf).obj H)) :=
            (LineBundleClass.pullback_mk g.fromNormalization _).symm
        _ = LineBundleClass.pullback g.fromNormalization
              (LineBundleClass.pullback pf (LineBundleClass.mk H)) :=
            congrArg _ (LineBundleClass.pullback_mk pf H).symm
        _ = LineBundleClass.pullback (g.fromNormalization ≫ pf) (LineBundleClass.mk H) :=
            LineBundleClass.pullback_comp g.fromNormalization pf (LineBundleClass.mk H)
        _ = LineBundleClass.mk ((InvertibleSheaf.pullback (g.fromNormalization ≫ pf)).obj H) :=
            LineBundleClass.pullback_mk (g.fromNormalization ≫ pf) H
    have hd_nonneg : 0 ≤ d := by
      rw [hSumD]
      exact Finset.sum_nonneg fun v _ => (hComp v.1 v.2).2.1
    have hSumA : InvertibleSheaf.eulerDegree K A =
        ∑ v : irreducibleComponents C.total,
          let g := C.total.fromSpecResidueField v.property.1.genericPoint
          letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
          InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback g.fromNormalization).obj A) :=
      nodal_euler_degree_sum_normalizations K C.total C.toBase A
    have hGenusC : Stack.GenusZero C.toBase := by
      intro L _ _ t
      have hSub := hGenus L (t ≫ s)
      let ePb : pullback (pullback.snd ξ.of.obj.curve.toBase s) t ≅
          pullback ξ.of.obj.curve.toBase (t ≫ s) :=
        { hom := pullback.lift
            (pullback.fst (pullback.snd ξ.of.obj.curve.toBase s) t ≫
              pullback.fst ξ.of.obj.curve.toBase s)
            (pullback.snd (pullback.snd ξ.of.obj.curve.toBase s) t) (by
              rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
                Category.assoc])
          inv := pullback.lift
            (pullback.lift (pullback.fst ξ.of.obj.curve.toBase (t ≫ s))
              (pullback.snd ξ.of.obj.curve.toBase (t ≫ s) ≫ t) (by
                rw [Category.assoc]; exact pullback.condition))
            (pullback.snd ξ.of.obj.curve.toBase (t ≫ s)) (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · apply pullback.hom_ext
              · simp
              · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
                rw [← Category.assoc, pullback.lift_snd]
                exact pullback.condition.symm
            · simp
          inv_hom_id := by
            apply pullback.hom_ext
            · simp
            · simp }
      let eUnit : (Scheme.Modules.pullback ePb.hom).obj
          (SheafOfModules.unit (pullback ξ.of.obj.curve.toBase (t ≫ s)).ringCatSheaf) ≅
          SheafOfModules.unit (pullback (pullback.snd ξ.of.obj.curve.toBase s) t).ringCatSheaf :=
        Scheme.Modules.pullbackObjUnitIso ePb.hom
      let : (pullback (pullback.snd ξ.of.obj.curve.toBase s) t).Over (Spec (.of L)) :=
        ⟨pullback.snd (pullback.snd ξ.of.obj.curve.toBase s) t⟩
      let : (pullback ξ.of.obj.curve.toBase (t ≫ s)).Over (Spec (.of L)) :=
        ⟨pullback.snd ξ.of.obj.curve.toBase (t ≫ s)⟩
      have : IsIso ePb.hom := ePb.isIso_hom
      have : ePb.hom.IsOver (Spec (.of L)) := ⟨by
        change ePb.hom ≫ pullback.snd ξ.of.obj.curve.toBase (t ≫ s) =
          pullback.snd (pullback.snd ξ.of.obj.curve.toBase s) t
        exact pullback.lift_snd _ _ _⟩
      have hSubPB : Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback ePb.hom).obj
            (SheafOfModules.unit (pullback ξ.of.obj.curve.toBase (t ≫ s)).ringCatSheaf)) 1) :=
        @Equiv.subsingleton _ _
          (ePb.hom.cohomologyPullbackBaseLinearEquivOfIsIso L
            (SheafOfModules.unit (pullback ξ.of.obj.curve.toBase (t ≫ s)).ringCatSheaf) 1).toEquiv
          hSub
      exact @Equiv.subsingleton _ _
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso L eUnit 1).symm.toEquiv hSubPB
    have hSumS := genus_zero_special_point_sum K n C hGenusC
    have hDegA : InvertibleSheaf.eulerDegree K A = e := by
      rw [hSumA]
      have hRewrite :
          (∑ v : irreducibleComponents C.total,
            let g := C.total.fromSpecResidueField v.property.1.genericPoint
            letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
            InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback g.fromNormalization).obj A)) =
          ∑ v : irreducibleComponents C.total,
            ((-2 : ℤ) + (specialPointCount C v.property.1.genericPoint : ℤ) +
              3 * (let g := C.total.fromSpecResidueField v.property.1.genericPoint
                letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
                InvertibleSheaf.eulerDegree K
                  ((InvertibleSheaf.pullback (g.fromNormalization ≫ p ≫ f)).obj H))) := by
        refine Finset.sum_congr rfl fun v _ => (hComp v.1 v.2).2.2.1
      rw [hRewrite, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hSumD, hSumS]
      dsimp only [e]
      ring
    have he_pos : 1 ≤ e := by
      rw [← hDegA, hSumA]
      obtain ⟨x₀⟩ := (inferInstance : Nonempty C.total)
      have hx₀ : x₀ ∈ ⋃₀ irreducibleComponents C.total := by
        rw [sUnion_irreducibleComponents]
        trivial
      rcases Set.mem_sUnion.mp hx₀ with ⟨v₀, hv₀, _⟩
      let avFn : irreducibleComponents C.total → ℤ := fun v =>
        let g := C.total.fromSpecResidueField v.property.1.genericPoint
        letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback g.fromNormalization).obj A)
      have hle : avFn ⟨v₀, hv₀⟩ ≤ ∑ v : irreducibleComponents C.total, avFn v :=
        Finset.single_le_sum (fun v _ => by
          have hv1 : 1 ≤ avFn v := (hComp v.1 v.2).2.2.2
          omega) (Finset.mem_univ (⟨v₀, hv₀⟩ : irreducibleComponents C.total))
      have hv0 : 1 ≤ avFn ⟨v₀, hv₀⟩ := (hComp v₀ hv₀).2.2.2
      exact le_trans hv0 hle
    exact ⟨hd_nonneg, he_pos, hTree, hDegA, hComp⟩
  -- Extract a geometric point from `[Nonempty S.left]` to establish `0 ≤ d` and `1 ≤ e`.
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S.left)
  let K₀ : Type := AlgebraicClosure (S.left.residueField x₀)
  let s₀ : Spec (.of K₀) ⟶ S.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.left.residueField x₀) K₀)) ≫
      S.left.fromSpecResidueField x₀
  have h0 := hFiber K₀ s₀
  exact ⟨h0.1, h0.2.1, fun K _ _ s => (hFiber K s).2.2⟩

end HodgeAtoms
