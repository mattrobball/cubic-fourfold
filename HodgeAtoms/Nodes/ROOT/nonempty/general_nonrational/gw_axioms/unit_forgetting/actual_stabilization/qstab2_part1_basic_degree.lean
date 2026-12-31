module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.fibre_degree_off_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.model_degree_open_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.def.concept.gw.finite_type_complex_point_in_component
import HodgeAtoms.Nodes.def.concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import Hironaka.Scheme.Snc.TotalTransformOnCentre
import StacksFrontier.AlgebraicGeometry.Spaces.InfiniteFibreContractedPiece
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Nonexceptional geometric fibre: if the pulled-back contraction `ρ` at a complex point is an
isomorphism, the two fibres have the same fibre degree. -/
private theorem qstab2FibreDegreeEqOfIso
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (s : ComplexPoint S)
    (hiso : IsIso (pullback.map ξ.obj.of.obj.curve.toBase s.left ζ.obj.of.obj.curve.toBase s.left
      ρ (𝟙 _) (𝟙 _) (by simpa using hbase.symm) (by simp))) :
    markedMapFibreDegree V.scheme V.structureMap n
        (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).map
          s.op.toLoc).toFunctor.obj ξ.obj) =
      markedMapFibreDegree V.scheme V.structureMap (n - 1)
        (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap (n - 1)).map
          s.op.toLoc).toFunctor.obj ζ.obj) := by
  haveI := hiso
  set r : pullback ξ.obj.of.obj.curve.toBase s.left ⟶
      pullback ζ.obj.of.obj.curve.toBase s.left :=
    pullback.map ξ.obj.of.obj.curve.toBase s.left ζ.obj.of.obj.curve.toBase s.left
      ρ (𝟙 _) (𝟙 _) (by simpa using hbase.symm) (by simp) with hr_def
  haveI : IsIso r := hiso
  have hr_fst : r ≫ pullback.fst ζ.obj.of.obj.curve.toBase s.left =
      pullback.fst ξ.obj.of.obj.curve.toBase s.left ≫ ρ := by
    simp only [hr_def, pullback.map, pullback.lift_fst]
  have hr_snd : r ≫ pullback.snd ζ.obj.of.obj.curve.toBase s.left =
      pullback.snd ξ.obj.of.obj.curve.toBase s.left := by
    simp only [hr_def, pullback.map, pullback.lift_snd, Category.comp_id]
  have htξ : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).map
        s.op.toLoc).toFunctor.obj ξ.obj).of.obj.curve.toBase =
      pullback.snd ξ.obj.of.obj.curve.toBase s.left := rfl
  have htζ : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap (n - 1)).map
        s.op.toLoc).toFunctor.obj ζ.obj).of.obj.curve.toBase =
      pullback.snd ζ.obj.of.obj.curve.toBase s.left := rfl
  have mapProjξ : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).map
        s.op.toLoc).toFunctor.obj ξ.obj).of.obj.map ≫
        pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst ξ.obj.of.obj.curve.toBase s.left ≫ ξ.obj.of.obj.map ≫
        pullback.fst V.structureMap S.hom := by
    change ((ξ.obj.of.obj.pullback s.left).map ≫
      pullback.map (pullback.snd V.structureMap S.hom) s.left V.structureMap
        (𝟙 (Spec (.of ℂ))) (pullback.fst V.structureMap S.hom) (𝟙 _) S.hom
        (by simp [pullback.condition]) (by simp)) ≫ _ = _
    simp only [Category.assoc, pullback.map, pullback.lift_fst,
      PrestableMap.pullback_map_fst_assoc]
    exact Category.assoc _ _ _
  have mapProjζ : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap (n - 1)).map
        s.op.toLoc).toFunctor.obj ζ.obj).of.obj.map ≫
        pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst ζ.obj.of.obj.curve.toBase s.left ≫ ζ.obj.of.obj.map ≫
        pullback.fst V.structureMap S.hom := by
    change ((ζ.obj.of.obj.pullback s.left).map ≫
      pullback.map (pullback.snd V.structureMap S.hom) s.left V.structureMap
        (𝟙 (Spec (.of ℂ))) (pullback.fst V.structureMap S.hom) (𝟙 _) S.hom
        (by simp [pullback.condition]) (by simp)) ≫ _ = _
    simp only [Category.assoc, pullback.map, pullback.lift_fst,
      PrestableMap.pullback_map_fst_assoc]
    exact Category.assoc _ _ _
  have hcompat : r ≫ (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap (n - 1)).map
        s.op.toLoc).toFunctor.obj ζ.obj).of.obj.map ≫
        pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) =
      (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).map
        s.op.toLoc).toFunctor.obj ξ.obj).of.obj.map ≫
        pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) := by
    exact (congrArg (fun q : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor
            V.structureMap (n - 1)).map s.op.toLoc).toFunctor.obj ζ.obj).of.obj.curve.total ⟶
          V.scheme => r ≫ q) mapProjζ).trans
      ((show r ≫ (pullback.fst ζ.obj.of.obj.curve.toBase s.left ≫ ζ.obj.of.obj.map ≫
            pullback.fst V.structureMap S.hom) =
          pullback.fst ξ.obj.of.obj.curve.toBase s.left ≫ ξ.obj.of.obj.map ≫
            pullback.fst V.structureMap S.hom from by
        simp only [← Category.assoc, hr_fst]
        simp only [Category.assoc, hmap]).trans mapProjξ.symm)
  refine markedMapFibreDegree_eq_of_source_curve_iso V.scheme V.structureMap n (n - 1)
    (Over.isoMk (@CategoryTheory.asIso _ _ _ _ r (show IsIso r from hiso))
      (by rw [htξ, htζ]; exact hr_snd)) ?_
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  exact hcompat

/-- The universal homological degree condition is preserved by the forgotten-mark contraction. -/
@[blueprint "qstab2_part1_basic_degree"]
theorem qstab2Part1BasicDegree
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hn : 0 < n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hfiber : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase) :
    HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β := by
  classical
  haveI : IsIntegral V.scheme := V.isIntegral
  haveI : ConnectedSpace V.scheme := inferInstance
  let sY : V.scheme ⟶ Spec (.of ℂ) := V.structureMap
  haveI : Smooth sY := V.smooth
  haveI : IsGrothendieckProjective sY :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  let Fξ := Stack.markedMapSlicePseudofunctor sY n
  let Fζ := Stack.markedMapSlicePseudofunctor sY (n - 1)
  let ξ0 : Fξ.obj (LocallyDiscrete.mk (op S)) := ξ.obj
  let ζ0 : Fζ.obj (LocallyDiscrete.mk (op S)) := ζ.obj
  have hξtop : Stack.markedMapDescendedDegreeOpen sY n S ξ0 β = ⊤ := by
    have h := (Stack.homologicalDegreeSubstackCondition_iff V.scheme sY n S ξ0 β).mp hβ
    change Stack.markedMapDescendedDegreeOpen sY n S ξ0 β = ⊤ at h
    exact h
  rw [Stack.homologicalDegreeSubstackCondition_iff V.scheme sY (n - 1) S ζ0 β]
  change Stack.markedMapDescendedDegreeOpen sY (n - 1) S ζ0 β = ⊤
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨-, -, hζcover, -, -, -⟩ :=
    (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V (n - 1)).2.2 S ζ0
  have hxcover : x ∈ ⋃ γ, (Stack.markedMapDescendedDegreeOpen sY (n - 1) S ζ0 γ : Set S.left) := by
    rw [hζcover]
    trivial
  obtain ⟨γ, hxγ⟩ := Set.mem_iUnion.mp hxcover
  have hγβ : γ = β := by
    let K := AlgebraicClosure (S.left.residueField x)
    let t0 : Spec (.of K) ⟶ S.left := S.left.fromSpecAlgebraicClosure x
    let e : CommRingCat.of ℂ ⟶ CommRingCat.of K := Spec.preimage (t0 ≫ S.hom)
    letI : Algebra ℂ K := e.hom.toAlgebra
    have ht0 : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = t0 ≫ S.hom := by
      change Spec.map e = t0 ≫ S.hom
      exact Spec.map_preimage (t0 ≫ S.hom)
    let SK : Over (Spec (.of ℂ)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    let g : SK ⟶ S := Over.homMk t0 ht0.symm
    let ξK : Fξ.obj (LocallyDiscrete.mk (op SK)) :=
      (Fξ.map g.op.toLoc).toFunctor.obj ξ0
    let ζK : Fζ.obj (LocallyDiscrete.mk (op SK)) :=
      (Fζ.map g.op.toLoc).toFunctor.obj ζ0
    let C := ξ0.of.obj.curve
    let D := ζ0.of.obj.curve
    haveI : PrestableFamily C.toBase := inferInstance
    haveI : PrestableFamily D.toBase := inferInstance
    haveI hDpf : PrestableFamily (Limits.pullback.snd D.toBase t0) :=
      PrestableFamily.pullback_snd D.toBase t0
    haveI hDprop : IsProper (Limits.pullback.snd D.toBase t0) := hDpf.toIsProper
    haveI hDlft : LocallyOfFiniteType (Limits.pullback.snd D.toBase t0) :=
      hDprop.toLocallyOfFiniteType
    haveI hDgc : GeometricallyConnected (Limits.pullback.snd D.toBase t0) :=
      hDpf.toGeometricallyConnected
    haveI hDsurj : Surjective (Limits.pullback.snd D.toBase t0) := inferInstance
    haveI hDsep : IsSeparated (Limits.pullback.snd D.toBase t0) := hDprop.toIsSeparated
    have hξbase : ξK.of.obj.curve.toBase = Limits.pullback.snd C.toBase t0 := rfl
    have hζbase : ζK.of.obj.curve.toBase = Limits.pullback.snd D.toBase t0 := rfl
    have hξKtop : Stack.markedMapDescendedDegreeOpen sY n SK ξK β = ⊤ := by
      have hbc := Stack.homdeg_base_loci_base_change_open V n S ξ0 SK g β
      have hbc' : Stack.markedMapDescendedDegreeOpen sY n SK ξK β =
          g.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY n S ξ0 β := hbc
      rw [hbc', hξtop, Scheme.Hom.preimage_top]
    have hζKtop : Stack.markedMapDescendedDegreeOpen sY (n - 1) SK ζK γ = ⊤ := by
      have hbc := Stack.homdeg_base_loci_base_change_open V (n - 1) S ζ0 SK g γ
      have hbc' : Stack.markedMapDescendedDegreeOpen sY (n - 1) SK ζK γ =
          g.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY (n - 1) S ζ0 γ := hbc
      rw [hbc']
      apply TopologicalSpace.Opens.ext
      apply Set.eq_univ_of_forall
      intro y
      change g.left y ∈ (Stack.markedMapDescendedDegreeOpen sY (n - 1) S ζ0 γ : Set S.left)
      have hgy : g.left y = x := by
        change t0 y = x
        exact S.left.fromSpecAlgebraicClosure_apply x y
      rw [hgy]
      exact hxγ
    let rK : Limits.pullback C.toBase t0 ⟶ Limits.pullback D.toBase t0 :=
      pullback.map C.toBase t0 D.toBase t0 ρ (𝟙 (Spec (.of K))) (𝟙 S.left)
        (by simpa using hbase.symm) (by simp)
    have hbaseK : rK ≫ ζK.of.obj.curve.toBase = ξK.of.obj.curve.toBase := by
      rw [hζbase, hξbase]
      exact pullback.lift_snd _ _ _
    have hrK_fst : rK ≫ pullback.fst D.toBase t0 =
        pullback.fst C.toBase t0 ≫ ρ := pullback.lift_fst _ _ _
    have hmapK : rK ≫ ζK.of.obj.map ≫ pullback.fst sY SK.hom =
        ξK.of.obj.map ≫ pullback.fst sY SK.hom := by
      have hζmap := HodgeAtoms.HilbertGraph.markedMapPull_map_fst sY (n - 1) g ζ0
      have hξmap := HodgeAtoms.HilbertGraph.markedMapPull_map_fst sY n g ξ0
      have hζmap' :
          (ζK.of.obj.map ≫ pullback.fst sY SK.hom :
            Limits.pullback D.toBase t0 ⟶ V.scheme) =
          (pullback.fst D.toBase t0 ≫ ζ0.of.obj.map ≫ pullback.fst sY S.hom :
            Limits.pullback D.toBase t0 ⟶ V.scheme) := hζmap
      have hξmap' :
          (ξK.of.obj.map ≫ pullback.fst sY SK.hom :
            Limits.pullback C.toBase t0 ⟶ V.scheme) =
          (pullback.fst C.toBase t0 ≫ ξ0.of.obj.map ≫ pullback.fst sY S.hom :
            Limits.pullback C.toBase t0 ⟶ V.scheme) := hξmap
      have hρ : ρ ≫ (ζ0.of.obj.map ≫ pullback.fst sY S.hom) =
          ξ0.of.obj.map ≫ pullback.fst sY S.hom := by
        calc ρ ≫ (ζ0.of.obj.map ≫ pullback.fst sY S.hom)
            = (ρ ≫ ζ0.of.obj.map) ≫ pullback.fst sY S.hom :=
                (CategoryTheory.Category.assoc ρ (ζ0.of.obj.map)
                  (pullback.fst sY S.hom)).symm
          _ = ξ0.of.obj.map ≫ pullback.fst sY S.hom :=
                congrArg (fun q => q ≫ pullback.fst sY S.hom) hmap
      calc rK ≫ ζK.of.obj.map ≫ pullback.fst sY SK.hom
          = rK ≫ (ζK.of.obj.map ≫ pullback.fst sY SK.hom) := rfl
        _ = rK ≫ (pullback.fst D.toBase t0 ≫ ζ0.of.obj.map ≫ pullback.fst sY S.hom) :=
              congrArg (fun q => rK ≫ q) hζmap'
        _ = (rK ≫ pullback.fst D.toBase t0) ≫
              (ζ0.of.obj.map ≫ pullback.fst sY S.hom) :=
              (CategoryTheory.Category.assoc rK (pullback.fst D.toBase t0)
                (ζ0.of.obj.map ≫ pullback.fst sY S.hom)).symm
        _ = (pullback.fst C.toBase t0 ≫ ρ) ≫
              (ζ0.of.obj.map ≫ pullback.fst sY S.hom) :=
              congrArg (fun q => q ≫ (ζ0.of.obj.map ≫ pullback.fst sY S.hom)) hrK_fst
        _ = pullback.fst C.toBase t0 ≫
              (ρ ≫ (ζ0.of.obj.map ≫ pullback.fst sY S.hom)) :=
              CategoryTheory.Category.assoc (pullback.fst C.toBase t0) ρ
                (ζ0.of.obj.map ≫ pullback.fst sY S.hom)
        _ = pullback.fst C.toBase t0 ≫
              (ξ0.of.obj.map ≫ pullback.fst sY S.hom) :=
              congrArg (fun q => pullback.fst C.toBase t0 ≫ q) hρ
        _ = (ξK.of.obj.map ≫ pullback.fst sY SK.hom :
              Limits.pullback C.toBase t0 ⟶ V.scheme) := by
              exact hξmap'.symm
    have hfiberK := (HodgeAtoms.isForgottenMarkFiberContraction_iff
      ξ0.of.obj ζ0.of.obj ⟨0, hn⟩ ρ hbase).mp hfiber K t0
    obtain ⟨hcases, -, hthird⟩ := hfiberK
    have h_exists_p : ∃ (pK : Spec (.of K) ⟶ ζK.of.obj.curve.total)
        (hpK : pK ≫ ζK.of.obj.curve.toBase = 𝟙 (Spec (.of K)))
        (U_K : ζK.of.obj.curve.total.Opens),
        (U_K : Set ζK.of.obj.curve.total) = (Set.range pK)ᶜ ∧
        IsIso (pullback.snd rK U_K.ι) := by
      rcases hcases with hiso | hexc
      · haveI : IsIso rK := by
          change IsIso rK
          exact hiso
        haveI : LocallyOfFiniteType ζK.of.obj.curve.toBase := by
          rw [hζbase]
          exact hDlft
        haveI : Surjective ζK.of.obj.curve.toBase := by
          rw [hζbase]
          exact hDsurj
        have hsurj : Function.Surjective ζK.of.obj.curve.toBase :=
          (inferInstance : Surjective ζK.of.obj.curve.toBase).surj
        obtain ⟨z, -⟩ := hsurj (IsLocalRing.closedPoint K)
        haveI : JacobsonSpace ζK.of.obj.curve.total :=
          Stacks.AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType_over_field
            (k := K) ζK.of.obj.curve.toBase
        obtain ⟨z0, -, hzclosed⟩ := AlgebraicGeometry.exists_closedPoint_specializes z
        let pK : Spec (.of K) ⟶ ζK.of.obj.curve.total :=
          AlgebraicGeometry.pointOfClosedPoint ζK.of.obj.curve.toBase z0 hzclosed
        have hpK : pK ≫ ζK.of.obj.curve.toBase = 𝟙 (Spec (.of K)) :=
          AlgebraicGeometry.pointOfClosedPoint_comp ζK.of.obj.curve.toBase z0 hzclosed
        haveI : IsSeparated ζK.of.obj.curve.toBase := by
          rw [hζbase]
          exact hDsep
        have hclosedR : IsClosed (Set.range (pK : Spec (.of K) → ζK.of.obj.curve.total)) :=
          (HodgeAtoms.Stack.isClosedImmersion_of_isSeparated_section
            ζK.of.obj.curve.toBase pK hpK).isClosedEmbedding.isClosed_range
        let U_K : ζK.of.obj.curve.total.Opens :=
          ⟨(Set.range (pK : Spec (.of K) → ζK.of.obj.curve.total))ᶜ,
            hclosedR.isOpen_compl⟩
        refine ⟨pK, hpK, U_K, rfl, ?_⟩
        exact CategoryTheory.Limits.pullback_snd_iso_of_left_iso rK U_K.ι
      · rcases hexc with ⟨E, hE, hmark, hsp⟩
        obtain ⟨p, hp, -, -, hiso⟩ := hthird E hE hmark hsp
        haveI : LocallyOfFiniteType ζK.of.obj.curve.toBase := by
          rw [hζbase]
          exact hDlft
        let pK : Spec (.of K) ⟶ ζK.of.obj.curve.total :=
          AlgebraicGeometry.pointOfClosedPoint ζK.of.obj.curve.toBase p hp
        have hpK : pK ≫ ζK.of.obj.curve.toBase = 𝟙 (Spec (.of K)) :=
          AlgebraicGeometry.pointOfClosedPoint_comp ζK.of.obj.curve.toBase p hp
        have hrange : Set.range (pK : Spec (.of K) → ζK.of.obj.curve.total) = {p} :=
          Set.range_eq_singleton (fun a =>
            AlgebraicGeometry.pointOfClosedPoint_apply ζK.of.obj.curve.toBase p hp a)
        let U_K : ζK.of.obj.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
        refine ⟨pK, hpK, U_K, ?_, ?_⟩
        · change ({p}ᶜ : Set ζK.of.obj.curve.total) =
            (Set.range (pK : Spec (.of K) → ζK.of.obj.curve.total))ᶜ
          rw [hrange]
        · change IsIso (pullback.snd rK U_K.ι)
          exact hiso
    obtain ⟨pK, hpK, U_K, hUK, hIsoK⟩ := h_exists_p
    obtain ⟨B, hB, ξB, ζB, ⟨eξ0⟩, ⟨eζ0⟩, rB, hbaseB, hmapB, pB, hpB,
      U_B, hUB, hIsoB⟩ :=
      HodgeAtoms.exists_finite_type_contraction_model V n (n - 1) K ξK ζK rK
        hbaseK hmapK pK hpK U_K hUK hIsoK
    let TB : Over (Spec (.of ℂ)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
    let ι : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) ⟶ TB :=
      Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
        (by
          show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
          rw [← Spec.map_comp]
          congr 2)
    have hBft : Algebra.FiniteType ℂ B := (Subalgebra.fg_iff_finiteType B).mp hB
    haveI : LocallyOfFiniteType TB.hom := by
      dsimp [TB]
      infer_instance
    haveI : QuasiCompact TB.hom := by
      dsimp [TB]
      infer_instance
    have hξ_iso_bc_top :
        Stack.markedMapDescendedDegreeOpen sY n SK
          ((Fξ.map ι.op.toLoc).toFunctor.obj ξB) β = ⊤ := by
      obtain ⟨-, -, -, hiso, -, -⟩ :=
        (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V n).2.2 SK ξK
      have heq := hiso ((Fξ.map ι.op.toLoc).toFunctor.obj ξB)
        ⟨eξ0.symm⟩ β
      rw [← heq]
      exact hξKtop
    have hζ_iso_bc_top :
        Stack.markedMapDescendedDegreeOpen sY (n - 1) SK
          ((Fζ.map ι.op.toLoc).toFunctor.obj ζB) γ = ⊤ := by
      obtain ⟨-, -, -, hiso, -, -⟩ :=
        (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V (n - 1)).2.2 SK ζK
      have heq := hiso ((Fζ.map ι.op.toLoc).toFunctor.obj ζB)
        ⟨eζ0.symm⟩ γ
      rw [← heq]
      exact hζKtop
    have hξ_pre_top :
        ι.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY n TB ξB β = ⊤ := by
      have hbc := Stack.homdeg_base_loci_base_change_open V n TB ξB SK ι β
      exact hbc.symm.trans hξ_iso_bc_top
    have hζ_pre_top :
        ι.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY (n - 1) TB ζB γ = ⊤ := by
      have hbc := Stack.homdeg_base_loci_base_change_open V (n - 1) TB ζB SK ι γ
      exact hbc.symm.trans hζ_iso_bc_top
    let x_B : TB.left := ι.left (IsLocalRing.closedPoint K)
    have hxBdescξ : x_B ∈ Stack.markedMapDescendedDegreeOpen sY n TB ξB β := by
      have hmem : (IsLocalRing.closedPoint K) ∈
          ι.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY n TB ξB β := by
        rw [hξ_pre_top]
        trivial
      exact hmem
    have hxBdescζ : x_B ∈ Stack.markedMapDescendedDegreeOpen sY (n - 1) TB ζB γ := by
      have hmem : (IsLocalRing.closedPoint K) ∈
          ι.left ⁻¹ᵁ Stack.markedMapDescendedDegreeOpen sY (n - 1) TB ζB γ := by
        rw [hζ_pre_top]
        trivial
      exact hmem
    have hfin_eq_ξ : finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β =
        Stack.markedMapDescendedDegreeOpen sY n TB ξB β := by
      let m : Stack.FiniteTypeModelData sY n TB
          (((Fξ.map (𝟙 TB).op.toLoc).toFunctor.obj ξB)) :=
        { T := TB
          finiteType := ⟨inferInstance, inferInstance⟩
          eta := ξB
          phi := 𝟙 TB
          theta := Iso.refl _ }
      have h := Stack.modelDegreeOpen_pullback V.scheme sY n TB ξB β TB (𝟙 TB) m
      simpa [m] using h
    have hfin_eq_ζ : finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ =
        Stack.markedMapDescendedDegreeOpen sY (n - 1) TB ζB γ := by
      let m : Stack.FiniteTypeModelData sY (n - 1) TB
          (((Fζ.map (𝟙 TB).op.toLoc).toFunctor.obj ζB)) :=
        { T := TB
          finiteType := ⟨inferInstance, inferInstance⟩
          eta := ζB
          phi := 𝟙 TB
          theta := Iso.refl _ }
      have h := Stack.modelDegreeOpen_pullback V.scheme sY (n - 1) TB ζB γ TB (𝟙 TB) m
      simpa [m] using h
    have hxBfinξ : x_B ∈ finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β := by
      rw [hfin_eq_ξ]
      exact hxBdescξ
    have hxBfinζ : x_B ∈ finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ := by
      rw [hfin_eq_ζ]
      exact hxBdescζ
    obtain ⟨u, hucomp⟩ := HodgeAtoms.finiteTypeComplexPointInComponent TB x_B
    have hu_finξ : u.underlying ∈ finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β := by
      change u.underlying ∈ (finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β : Set TB.left)
      rw [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen]
      have hxloc : x_B ∈ Stack.markedMapDegreeLocus V.scheme sY n TB inferInstance ξB β := by
        have h := hxBfinξ
        change x_B ∈ (finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β : Set TB.left) at h
        rwa [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen] at h
      obtain ⟨Z, ⟨z, rfl⟩, hxZ, hprop⟩ := hxloc
      refine ⟨connectedComponent z, ⟨z, rfl⟩, ?_, hprop⟩
      have hcu : connectedComponent z = connectedComponent u.underlying :=
        (connectedComponent_eq hxZ).trans (connectedComponent_eq hucomp)
      rw [hcu]
      exact mem_connectedComponent
    have hu_finζ : u.underlying ∈ finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ := by
      change u.underlying ∈
        (finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ : Set TB.left)
      rw [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen]
      have hxloc : x_B ∈ Stack.markedMapDegreeLocus V.scheme sY (n - 1) TB inferInstance ζB γ := by
        have h := hxBfinζ
        change x_B ∈
          (finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ : Set TB.left) at h
        rwa [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen] at h
      obtain ⟨Z, ⟨z, rfl⟩, hxZ, hprop⟩ := hxloc
      refine ⟨connectedComponent z, ⟨z, rfl⟩, ?_, hprop⟩
      have hcu : connectedComponent z = connectedComponent u.underlying :=
        (connectedComponent_eq hxZ).trans (connectedComponent_eq hucomp)
      rw [hcu]
      exact mem_connectedComponent
    have hξu_fibre : markedMapFibreDegree V.scheme sY n
        ((Fξ.map u.op.toLoc).toFunctor.obj ξB) = β := by
      have hmem : u.underlying ∈ Stack.markedMapDegreeLocus V.scheme sY n TB inferInstance ξB β := by
        have h := hu_finξ
        change u.underlying ∈
          (finiteTypeHomologicalDegreeOpen V.scheme sY n TB ξB β : Set TB.left) at h
        rwa [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen] at h
      have hclass := HodgeAtoms.complexFiberClass_eq_of_mem_markedMapDegreeLocus
        (Over.mk sY) TB n ξB β u hmem
      have hcf := HodgeAtoms.complexFiberClass_eq_markedMapFibreDegree
        V.scheme sY TB n ξB u
      exact hcf.symm.trans hclass
    have hζu_fibre : markedMapFibreDegree V.scheme sY (n - 1)
        ((Fζ.map u.op.toLoc).toFunctor.obj ζB) = γ := by
      have hmem : u.underlying ∈
          Stack.markedMapDegreeLocus V.scheme sY (n - 1) TB inferInstance ζB γ := by
        have h := hu_finζ
        change u.underlying ∈
          (finiteTypeHomologicalDegreeOpen V.scheme sY (n - 1) TB ζB γ : Set TB.left) at h
        rwa [HodgeAtoms.coe_finiteTypeHomologicalDegreeOpen] at h
      have hclass := HodgeAtoms.complexFiberClass_eq_of_mem_markedMapDegreeLocus
        (Over.mk sY) TB (n - 1) ζB γ u hmem
      have hcf := HodgeAtoms.complexFiberClass_eq_markedMapFibreDegree
        V.scheme sY TB (n - 1) ζB u
      exact hcf.symm.trans hclass
    let C_B : PointedPrestableFamily TB.left n := ξB.of.obj.curve
    let D_B : PointedPrestableFamily TB.left (n - 1) := ζB.of.obj.curve
    have hbaseB' : rB ≫ D_B.toBase = C_B.toBase := hbaseB
    have hmapB' : rB ≫ ζB.of.obj.map ≫ pullback.fst sY TB.hom =
        ξB.of.obj.map ≫ pullback.fst sY TB.hom := hmapB
    have hpB' : pB ≫ D_B.toBase = 𝟙 TB.left := hpB
    let X_u : Scheme.{0} := Limits.pullback C_B.toBase u.left
    let Y_u : Scheme.{0} := Limits.pullback D_B.toBase u.left
    let r_u : X_u ⟶ Y_u :=
      pullback.map C_B.toBase u.left D_B.toBase u.left rB
        (𝟙 (Spec (.of ℂ))) (𝟙 TB.left)
        (by simpa using hbaseB'.symm) (by simp)
    have hηbase :
        ((Fξ.map u.op.toLoc).toFunctor.obj ξB).of.obj.curve.toBase =
          Limits.pullback.snd C_B.toBase u.left := rfl
    have hη'base :
        ((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.curve.toBase =
          Limits.pullback.snd D_B.toBase u.left := rfl
    have hbase_u :
        r_u ≫ ((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.curve.toBase =
          ((Fξ.map u.op.toLoc).toFunctor.obj ξB).of.obj.curve.toBase := by
      rw [hη'base, hηbase]
      exact pullback.lift_snd _ _ _
    have hη'map :
        (((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.map ≫
            pullback.fst sY (𝟙 (Spec (.of ℂ))) : Y_u ⟶ V.scheme) =
        (pullback.fst D_B.toBase u.left ≫ ζB.of.obj.map ≫ pullback.fst sY TB.hom :
            Y_u ⟶ V.scheme) :=
      HodgeAtoms.HilbertGraph.markedMapPull_map_fst sY (n - 1) u ζB
    have hηmap :
        (((Fξ.map u.op.toLoc).toFunctor.obj ξB).of.obj.map ≫
            pullback.fst sY (𝟙 (Spec (.of ℂ))) : X_u ⟶ V.scheme) =
        (pullback.fst C_B.toBase u.left ≫ ξB.of.obj.map ≫ pullback.fst sY TB.hom :
            X_u ⟶ V.scheme) :=
      HodgeAtoms.HilbertGraph.markedMapPull_map_fst sY n u ξB
    have hr_u_fst : r_u ≫ pullback.fst D_B.toBase u.left =
        pullback.fst C_B.toBase u.left ≫ rB := pullback.lift_fst _ _ _
    have hmap_u :
        r_u ≫ ((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.map ≫
            pullback.fst sY (𝟙 (Spec (.of ℂ))) =
          ((Fξ.map u.op.toLoc).toFunctor.obj ξB).of.obj.map ≫
            pullback.fst sY (𝟙 (Spec (.of ℂ))) := by
      calc r_u ≫ ((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.map ≫
              pullback.fst sY (𝟙 (Spec (.of ℂ)))
          = r_u ≫ (((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.map ≫
              pullback.fst sY (𝟙 (Spec (.of ℂ)))) := rfl
        _ = r_u ≫ (pullback.fst D_B.toBase u.left ≫ ζB.of.obj.map ≫
              pullback.fst sY TB.hom) := congrArg (fun q => r_u ≫ q) hη'map
        _ = (r_u ≫ pullback.fst D_B.toBase u.left) ≫
              (ζB.of.obj.map ≫ pullback.fst sY TB.hom) :=
              (CategoryTheory.Category.assoc r_u (pullback.fst D_B.toBase u.left)
                (ζB.of.obj.map ≫ pullback.fst sY TB.hom)).symm
        _ = (pullback.fst C_B.toBase u.left ≫ rB) ≫
              (ζB.of.obj.map ≫ pullback.fst sY TB.hom) :=
              congrArg (fun q => q ≫ (ζB.of.obj.map ≫ pullback.fst sY TB.hom)) hr_u_fst
        _ = pullback.fst C_B.toBase u.left ≫
              (rB ≫ (ζB.of.obj.map ≫ pullback.fst sY TB.hom)) :=
              CategoryTheory.Category.assoc (pullback.fst C_B.toBase u.left) rB
                (ζB.of.obj.map ≫ pullback.fst sY TB.hom)
        _ = pullback.fst C_B.toBase u.left ≫
              (ξB.of.obj.map ≫ pullback.fst sY TB.hom) :=
              congrArg (fun q => pullback.fst C_B.toBase u.left ≫ q) hmapB'
        _ = (((Fξ.map u.op.toLoc).toFunctor.obj ξB).of.obj.map ≫
              pullback.fst sY (𝟙 (Spec (.of ℂ))) : X_u ⟶ V.scheme) := by
              exact hηmap.symm
    let p_u : Spec (.of ℂ) ⟶ Y_u :=
      pullback.lift (u.left ≫ pB) (𝟙 (Spec (.of ℂ))) (by
        calc (u.left ≫ pB) ≫ D_B.toBase = u.left ≫ (pB ≫ D_B.toBase) :=
              CategoryTheory.Category.assoc u.left pB D_B.toBase
          _ = u.left ≫ 𝟙 TB.left := by rw [hpB']
          _ = u.left := Category.comp_id _
          _ = 𝟙 (Spec (.of ℂ)) ≫ u.left := (Category.id_comp _).symm)
    let U_u : Y_u.Opens := pullback.fst D_B.toBase u.left ⁻¹ᵁ U_B
    have hp_u : p_u ≫ Limits.pullback.snd D_B.toBase u.left = 𝟙 (Spec (.of ℂ)) := by
      simp only [p_u, pullback.lift_snd]
    have hU_u : (U_u : Set Y_u) = (Set.range (p_u : Spec (.of ℂ) → Y_u))ᶜ := by
      let sq : IsPullback (pullback.fst D_B.toBase u.left)
          (pullback.snd D_B.toBase u.left) D_B.toBase u.left :=
        IsPullback.of_hasPullback D_B.toBase u.left
      have hsq : IsPullback p_u u.left (pullback.fst D_B.toBase u.left) pB :=
        Stacks.Chow.isPullback_section (f := D_B.toBase) (g := u.left)
          (a := pullback.fst D_B.toBase u.left)
          (p := pullback.snd D_B.toBase u.left) sq
          hpB' (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
      have hrange : Set.range (p_u : Spec (.of ℂ) → Y_u) =
          (pullback.fst D_B.toBase u.left : Y_u → D_B.total) ⁻¹'
            Set.range (pB : TB.left → D_B.total) :=
        Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback hsq
      calc (U_u : Set Y_u)
          = (pullback.fst D_B.toBase u.left).base ⁻¹' (U_B : Set D_B.total) := rfl
        _ = (pullback.fst D_B.toBase u.left).base ⁻¹'
              (Set.range (pB : TB.left → D_B.total))ᶜ := by rw [hUB]
        _ = ((pullback.fst D_B.toBase u.left).base ⁻¹'
              Set.range (pB : TB.left → D_B.total))ᶜ := Set.preimage_compl
        _ = (Set.range (p_u : Spec (.of ℂ) → Y_u))ᶜ := by rw [hrange]
    have hIso_u : IsIso (pullback.snd r_u U_u.ι) := by
      haveI : IsIso (pullback.snd rB U_B.ι) := hIsoB
      refine (HodgeAtoms.isIso_baseChange_open_pullback_iff u.left C_B.toBase
        D_B.toBase rB hbaseB' U_B).mp ?_
      infer_instance
    have hp_u' : p_u ≫ ((Fζ.map u.op.toLoc).toFunctor.obj ζB).of.obj.curve.toBase =
        𝟙 (Spec (.of ℂ)) := by
      rw [hη'base]
      exact hp_u
    have hpartA :
        markedMapFibreDegree V.scheme sY n
            ((Fξ.map u.op.toLoc).toFunctor.obj ξB) =
          markedMapFibreDegree V.scheme sY (n - 1)
            ((Fζ.map u.op.toLoc).toFunctor.obj ζB) := by
      refine markedMapFibreDegree_eq_of_isIso_off_point
        (Y := V.scheme) (sY := sY) (n := n) (n' := n - 1)
        (η := ((Fξ.map u.op.toLoc).toFunctor.obj ξB))
        (η' := ((Fζ.map u.op.toLoc).toFunctor.obj ζB))
        r_u hbase_u hmap_u p_u hp_u' U_u hU_u ?_
      exact hIso_u
    have hβγ : β = γ := hξu_fibre.symm.trans (hpartA.trans hζu_fibre)
    exact hβγ.symm
  rw [hγβ] at hxγ
  exact hxγ

end HodgeAtoms
