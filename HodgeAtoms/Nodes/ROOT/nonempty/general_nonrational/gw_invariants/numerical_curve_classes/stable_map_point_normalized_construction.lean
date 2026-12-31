module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

open CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

/-- Identify each component of the full normalization with the normalization at its
generic point to transfer the genus-zero condition. -/
private theorem normalizedMarkedSourceH1 (K : Type) [Field K] [IsAlgClosed K]
    {D : Scheme.{0}} (π : D ⟶ Spec (.of K)) [PrestableFamily π] [AlgebraicGeometry.IsReduced D]
    (h : Stack.GenusZero π)
    [QuasiCompact (Limits.Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [QuasiSeparated (Limits.Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [AlgebraicGeometry.IsNoetherian (Limits.Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization] :
    let N := (Limits.Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization
    ∀ Z : irreducibleComponents N, Subsingleton (Cohomology
      (SheafOfModules.unit (N.irreducibleComponent Z.1 Z.2).ringCatSheaf) 1) := by
  intro N Z
  have transport {A B : Scheme.{0}} (s : B ⟶ Spec (.of K)) (i : A ≅ B)
      (ha : Subsingleton (Cohomology (SheafOfModules.unit A.ringCatSheaf) 1)) :
      Subsingleton (Cohomology (SheafOfModules.unit B.ringCatSheaf) 1) := by
    let : A.Over (Spec (.of K)) := ⟨i.hom ≫ s⟩
    let : B.Over (Spec (.of K)) := ⟨s⟩
    have : i.hom.IsOver (Spec (.of K)) := ⟨rfl⟩
    have hu (X : Scheme.{0}) := ((cohomologyFunctor X 1).mapIso
      (InvertibleSheaf.trivialObjIsoUnit X)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
    exact (hu B).mp ((i.hom.cohomologyTrivialBaseLinearEquivOfIsIso K 1).toEquiv.subsingleton_congr.mp
      ((hu A).mpr ha))
  have hD := transport π (asIso (pullback.fst π (𝟙 _))) (h.cohomology_fiber K (𝟙 _))
  let ν : N ⟶ D := (Limits.Sigma.desc (fun W : irreducibleComponents D =>
    D.fromSpecResidueField W.property.1.genericPoint)).fromNormalization
  have hv : closure (ν '' Z.1) ∈ irreducibleComponents D :=
    (normalization_component_bijection K D π).mapsTo Z.2
  obtain ⟨ψ, hψ⟩ := component_normalization_iso K D π _ hv Z.1 Z.2 rfl
  let U := N.irreducibleComponentOpen Z.1
  -- The open component is closed because the normalization at the generic point is finite.
  have hfin : IsFinite (ψ.hom ≫ U.ι ≫ ν) := by
    rw [hψ]
    exact isFinite_fromNormalization_fromSpecResidueField K π _
  have : IsFinite (U.ι ≫ ν) := by
    have hf : IsFinite (ψ.inv ≫ ψ.hom ≫ U.ι ≫ ν) := inferInstance
    rwa [ψ.inv_hom_id_assoc] at hf
  have : IsFinite U.ι := IsFinite.of_comp U.ι ν
  have hc : IsClosed (U : Set N) := by
    rw [← Scheme.Opens.range_ι]
    exact U.ι.isClosedMap.isClosed_range
  have hr : Set.range U.ι = Set.range (N.irreducibleComponentι Z.1 Z.2) := by
    rw [Scheme.Opens.range_ι, ← hc.closure_eq,
      Hironaka.Resolution.closure_irreducibleComponentOpen Z.1 Z.2]
    exact ((congrArg Set.range (funext (N.irreducibleComponentι_apply Z.1 Z.2))).trans
      (Subtype.range_coe (s := Z.1))).symm
  have : IsOpenImmersion (N.irreducibleComponentι Z.1 Z.2) :=
    component_inclusion_open K D π Z.1 Z.2
  let j := IsOpenImmersion.isoOfRangeEq U.ι (N.irreducibleComponentι Z.1 Z.2) hr
  exact transport ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ π) (ψ ≪≫ j)
    (subsingleton_cohomology_one_normalization_of_irreducibleComponent K π hD hv)

attribute [local instance] ULift.algebra'

/-- Classify the component over its field and identify the resulting projective line
with the two-coordinate projective space over the field spectrum. -/
private theorem smoothGenusZeroProjectiveSpaceIso (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of K)) [IsProper s] [IrreducibleSpace X]
    [SmoothOfRelativeDimension 1 s]
    (h : Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Nonempty (Over.mk s ≅ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))) := by
  let : X.Over (Spec (.of K)) := ⟨s⟩
  have : IsProper (X ↘ Spec (.of K)) := ‹IsProper s›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) := ‹SmoothOfRelativeDimension 1 s›
  have : Smooth s := SmoothOfRelativeDimension.smooth (n := 1) s
  have : Smooth (X ↘ Spec (.of K)) := ‹Smooth s›
  have : AlgebraicGeometry.IsReduced X := s.isReduced_of_smooth
  have : AlgebraicGeometry.IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have := Scheme.IsCurveOver.of_smooth K X
  have := TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth (X := X) K
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (S := (Set.univ : Set X))
    isClosed_univ Set.univ_nonempty
  let p := (pointEquivClosedPoint s).symm ⟨x, hx⟩
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    ((cohomologyFunctor X 1).mapIso
      (InvertibleSheaf.trivialObjIsoUnit X)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h
  obtain ⟨e, he⟩ := X.exists_iso_projectiveLine_of_genus_eq_zero_of_section
    (k := K) Module.finrank_zero_of_subsingleton p.2
  have hp := isPullback_projectiveLine_terminal K
  refine ⟨Over.isoMk (e ≪≫ hp.isoPullback) ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hp.isoPullback_hom_fst).trans
    he.comp_over)

/-- For an algebraically closed field `K` and a genus-zero `n`-pointed marked map `ξ` to `Y` over
`Spec K` (no stability or degree condition), the normalization of its source curve has finitely
many components, each isomorphic over `Spec K` to `P¹`, and the maps they induce on `Y`
assemble into a finite family of maps from the projective line satisfying the factorization
condition. -/
@[blueprint "gw_stable_map_point_normalized_construction"]
theorem stableMapPoint_normalizedConstruction
    (K : Type) [Field K] [IsAlgClosed K] (Y : Over (Spec (.of K))) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of K))) n) :
    ∃ (V : Type) (hV : Fintype V)
      (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K))) ⟶ Y)),
        stableMapPointNormalizedFactorization K Y n ξ V g := by
  classical
  let C := ξ.of.obj.curve
  let gN := Limits.Sigma.desc fun W : irreducibleComponents C.total =>
    C.total.fromSpecResidueField W.property.1.genericPoint
  have h := Stack.markedMapFibreNodalAndNormalizationComponents K Y.hom n ξ
  have : AlgebraicGeometry.IsReduced C.total := h.2.2.1
  have hqc : QuasiCompact gN := h.2.2.2.2.1
  have hqs : QuasiSeparated gN := h.2.2.2.2.2.1
  let N := gN.normalization
  let ν : N ⟶ C.total := gN.fromNormalization
  have hN : AlgebraicGeometry.IsNoetherian N := h.2.2.2.2.2.2.1 hqc hqs
  let V := ↥(irreducibleComponents N)
  have : Finite V := finite_irreducibleComponents_of_isNoetherian.to_subtype
  let i (v : V) := N.irreducibleComponentι v.1 v.2 ≫ ν
  let L := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))
  have hex (v : V) : Nonempty (Over.mk (i v ≫ C.toBase) ≅ L) := by
    have hZ := h.2.2.2.2.2.2.2 hqc hqs hN v
    have : SmoothOfRelativeDimension 1 (i v ≫ C.toBase) := hZ.1
    have : IsProjective (i v ≫ C.toBase) := hZ.2.1
    exact smoothGenusZeroProjectiveSpaceIso K (i v ≫ C.toBase)
      (normalizedMarkedSourceH1 K C.toBase h.2.2.2.1 v)
  let e (v : V) : Over.mk (i v ≫ C.toBase) ≅ L := Classical.choice (hex v)
  let m := ξ.of.obj.map ≫ pullback.fst Y.hom (𝟙 _)
  have hm : m ≫ Y.hom = C.toBase := by
    dsimp only [m]
    rw [Category.assoc, pullback.condition, Category.comp_id]
    exact ξ.of.obj.w
  let f (v : V) : Over.mk (i v ≫ C.toBase) ⟶ Y :=
    Over.homMk (i v ≫ m) ((Category.assoc (i v) m Y.hom).trans
      ((congrArg (i v ≫ ·) hm).trans (Over.mk_hom _).symm))
  have hf (v : V) : (f v).left = i v ≫ m := by simp only [f, Over.homMk_left]
  let g (v : V) : L ⟶ Y := (e v).inv ≫ f v
  refine ⟨V, Fintype.ofFinite V, g,
    (stableMapPointNormalizedFactorization_iff K Y n ξ V g).mpr ?_⟩
  refine ⟨id, Function.bijective_id, e, fun v => ?_⟩
  exact (Over.comp_left (e v).inv (f v)).trans (congrArg ((e v).inv.left ≫ ·) (hf v))

end HodgeAtoms
