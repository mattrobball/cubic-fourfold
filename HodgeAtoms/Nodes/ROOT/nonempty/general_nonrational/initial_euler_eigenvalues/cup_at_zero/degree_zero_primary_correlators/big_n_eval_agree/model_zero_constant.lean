module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_point_constant
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleDiagonalComplement
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.JacobsonSpace

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Over the degree-zero open of a finite-type model, the map is constant on fibres. -/
@[blueprint "model_zero_constant"]
theorem model_zero_constant
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (η : MarkedMapObject Y.structureMap T.hom n)
    (x y : η.of.obj.curve.total)
    (hx : η.of.obj.curve.toBase x ∈ finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n T η
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hxy : η.of.obj.curve.toBase x = η.of.obj.curve.toBase y) :
    (η.of.obj.map ≫ pullback.fst Y.structureMap T.hom) x =
      (η.of.obj.map ≫ pullback.fst Y.structureMap T.hom) y := by
  by_contra hne
  set π : η.of.obj.curve.total ⟶ T.left := η.of.obj.curve.toBase with hπdef
  set f : η.of.obj.curve.total ⟶ Y.scheme :=
    η.of.obj.map ≫ pullback.fst Y.structureMap T.hom with hfdef
  have hfT : f ≫ Y.structureMap = π ≫ T.hom := by
    rw [hfdef, hπdef, Category.assoc, pullback.condition, ← Category.assoc, η.of.obj.w]
  haveI : IsSeparated Y.structureMap := inferInstance
  set W0 : T.left.Opens := finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n T η
    (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) with hW0def
  set Φ : pullback π π ⟶ pullback Y.structureMap Y.structureMap :=
    pullback.lift (pullback.fst π π ≫ f) (pullback.snd π π ≫ f) (by
      simp only [Category.assoc, hfT, pullback.condition_assoc]) with hΦdef
  set U : (pullback π π).Opens := (Φ ⁻¹ᵁ Stacks.AlgebraicGeometry.diagonalComplement Y.structureMap) ⊓
    ((pullback.fst π π ≫ π) ⁻¹ᵁ W0) with hUdef
  have hΦfst : Φ ≫ pullback.fst Y.structureMap Y.structureMap = pullback.fst π π ≫ f := by
    rw [hΦdef]; exact pullback.lift_fst _ _ _
  have hΦsnd : Φ ≫ pullback.snd Y.structureMap Y.structureMap = pullback.snd π π ≫ f := by
    rw [hΦdef]; exact pullback.lift_snd _ _ _
  obtain ⟨q, hqfst, hqsnd⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  have hqU : q ∈ U := by
    rw [hUdef]
    apply TopologicalSpace.Opens.mem_inf.mpr
    constructor
    · show Φ q ∈ Stacks.AlgebraicGeometry.diagonalComplement Y.structureMap
      simp only [Stacks.AlgebraicGeometry.diagonalComplement, TopologicalSpace.Opens.mem_mk,
        Set.mem_compl_iff]
      rintro ⟨a, ha⟩
      have hfstΦ : pullback.fst Y.structureMap Y.structureMap (Φ q) = f x := by
        have h2 := congr($(hΦfst) q)
        simp only [Scheme.Hom.comp_apply] at h2
        rw [hqfst] at h2
        exact h2
      have hsndΦ : pullback.snd Y.structureMap Y.structureMap (Φ q) = f y := by
        have h2 := congr($(hΦsnd) q)
        simp only [Scheme.Hom.comp_apply] at h2
        rw [hqsnd] at h2
        exact h2
      have hdfst : pullback.fst Y.structureMap Y.structureMap
          (pullback.diagonal Y.structureMap a) = a := by
        rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
        simp
      have hdsnd : pullback.snd Y.structureMap Y.structureMap
          (pullback.diagonal Y.structureMap a) = a := by
        rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
        simp
      have h3 : pullback.fst Y.structureMap Y.structureMap (Φ q) = a := by
        rw [← ha]; exact hdfst
      have h4 : pullback.snd Y.structureMap Y.structureMap (Φ q) = a := by
        rw [← ha]; exact hdsnd
      exact hne (hfstΦ.symm.trans (h3.trans (h4.symm.trans hsndΦ)))
    · show (pullback.fst π π ≫ π) q ∈ W0
      have e : (pullback.fst π π ≫ π) q = π x := by
        simp only [Scheme.Hom.comp_apply, hqfst]
      rw [e]; exact hx
  haveI : LocallyOfFiniteType ((pullback.fst π π ≫ π) ≫ T.hom) := inferInstance
  haveI : JacobsonSpace ↥(pullback π π) :=
    LocallyOfFiniteType.jacobsonSpace ((pullback.fst π π ≫ π) ≫ T.hom)
  obtain ⟨p, hpU, hpclosed⟩ := nonempty_inter_closedPoints (Z := (U : Set ↥(pullback π π)))
    ⟨q, hqU⟩ U.isOpen.isLocallyClosed
  have hpclosed' : IsClosed ({p} : Set ↥(pullback π π)) := hpclosed
  have hpU1 : Φ p ∈ Stacks.AlgebraicGeometry.diagonalComplement Y.structureMap :=
    (TopologicalSpace.Opens.mem_inf.mp hpU).1
  have hpU2 : (pullback.fst π π ≫ π) p ∈ W0 :=
    (TopologicalSpace.Opens.mem_inf.mp hpU).2
  set ptP : Spec (.of ℂ) ⟶ pullback π π :=
    pointOfClosedPoint ((pullback.fst π π ≫ π) ≫ T.hom) p hpclosed' with hptPdef
  have hptP_apply : ∀ a : ↥(Spec (.of ℂ)), ptP a = p :=
    fun a => pointOfClosedPoint_apply _ p hpclosed' a
  set a₀ : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ with ha₀def
  set gT : Spec (.of ℂ) ⟶ T.left := ptP ≫ (pullback.fst π π ≫ π) with hgTdef
  have hgT : gT ≫ T.hom = 𝟙 (Spec (.of ℂ)) := by
    rw [hgTdef, Category.assoc]
    exact pointOfClosedPoint_comp _ p hpclosed'
  set α : Spec (.of ℂ) ⟶ Y.scheme := ptP ≫ pullback.fst π π ≫ f with hαdef
  set β : Spec (.of ℂ) ⟶ Y.scheme := ptP ≫ pullback.snd π π ≫ f with hβdef
  have hα : α ≫ Y.structureMap = 𝟙 (Spec (.of ℂ)) := by
    have h1 : α ≫ Y.structureMap = gT ≫ T.hom := by
      rw [hαdef, hgTdef]
      simp only [Category.assoc, hfT]
    rw [h1, hgT]
  have hβ : β ≫ Y.structureMap = 𝟙 (Spec (.of ℂ)) := by
    have h1 : β ≫ Y.structureMap = gT ≫ T.hom := by
      rw [hβdef, hgTdef]
      simp only [Category.assoc, hfT, pullback.condition_assoc]
    rw [h1, hgT]
  have hpt : α a₀ ≠ β a₀ := by
    intro hpoint
    have hEq : (⟨α, hα⟩ :
        {p : Spec (.of ℂ) ⟶ Y.scheme // p ≫ Y.structureMap = 𝟙 (Spec (.of ℂ))}) = ⟨β, hβ⟩ := by
      apply (pointEquivClosedPoint Y.structureMap).injective
      apply Subtype.ext
      exact hpoint
    have hαβm : α = β := congrArg Subtype.val hEq
    have hΦ : ptP ≫ Φ = α ≫ pullback.diagonal Y.structureMap := by
      apply pullback.hom_ext
      · simp only [hΦdef, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id, hαdef]
      · simp only [hΦdef, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, hβdef, hαβm]
    have hptΦ : Φ p = pullback.diagonal Y.structureMap (α a₀) := by
      have h2 := congr($(hΦ) a₀)
      simp only [Scheme.Hom.comp_apply, hptP_apply] at h2
      exact h2
    have hpU1' : Φ p ∉ Set.range (pullback.diagonal Y.structureMap).base := by
      simpa only [Stacks.AlgebraicGeometry.diagonalComplement, TopologicalSpace.Opens.mem_mk,
        Set.mem_compl_iff] using hpU1
    exact hpU1' ⟨α a₀, hptΦ.symm⟩
  haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of ℂ)))
    infer_instance
  haveI : QuasiCompact (Over.mk (𝟙 (Spec (.of ℂ)))).hom := by
    change QuasiCompact (𝟙 (Spec (.of ℂ)))
    infer_instance
  set ι : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ T := Over.homMk gT hgT with hιdef
  set ξ' := ((markedMapSlicePseudofunctor Y.structureMap n).map ι.op.toLoc).toFunctor.obj η
    with hξ'def
  have hopen : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) ξ'
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) =
      gT ⁻¹ᵁ W0 :=
    (finiteTypeHomologicalDegreeOpen_pullback Y.scheme Y.structureMap n T
      (Over.mk (𝟙 (Spec (.of ℂ)))) ι η
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))).1
  have hpre : gT ⁻¹ᵁ W0 = ⊤ := by
    apply le_antisymm le_top
    intro a _
    show gT a ∈ W0
    have e : gT a = (pullback.fst π π ≫ π) p := by
      rw [hgTdef]
      simp only [Scheme.Hom.comp_apply, hptP_apply]
    rw [e]; exact hpU2
  have hU' : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) ξ'
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) = ⊤ :=
    hopen.trans hpre
  have hdeg' : (markedMapDegreeObjectProperty Y.structureMap n
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))).prop
        ⟨op (Over.mk (𝟙 (Spec (.of ℂ))))⟩ ξ' := by
    have h := congrFun (homdeg_base_finite_type Y n (Over.mk (𝟙 (Spec (.of ℂ))))
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))) ξ'
    rw [h]
    exact hU'
  have hsing := degreeZero_point_constant Y n ξ' hdeg'
  have hbase1 : π (pullback.fst π π p) = gT a₀ := by
    rw [hgTdef]
    simp only [Scheme.Hom.comp_apply, hptP_apply]
  have hbase2 : π (pullback.snd π π p) = gT a₀ := by
    have hc : π (pullback.snd π π p) = π (pullback.fst π π p) := by
      have h2 := congr($(pullback.condition (f := π) (g := π)) p)
      simp only [Scheme.Hom.comp_apply] at h2
      exact h2.symm
    rw [hc]; exact hbase1
  obtain ⟨z1, hz1fst, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (pullback.fst π π p) a₀ hbase1
  obtain ⟨z2, hz2fst, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (pullback.snd π π p) a₀ hbase2
  have hm' : ξ'.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst π gT ≫ f :=
    MarkedMapPrestack.pull_map_fst ι η
  have hf1 : (ξ'.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))))
      (z1 : ↥ξ'.of.obj.curve.total) = f (pullback.fst π π p) := by
    have h2 := congr($(hm') (z1 : ↥ξ'.of.obj.curve.total))
    simp only [Scheme.Hom.comp_apply] at h2
    rw [hz1fst] at h2
    exact h2
  have hf2 : (ξ'.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))))
      (z2 : ↥ξ'.of.obj.curve.total) = f (pullback.snd π π p) := by
    have h2 := congr($(hm') (z2 : ↥ξ'.of.obj.curve.total))
    simp only [Scheme.Hom.comp_apply] at h2
    rw [hz2fst] at h2
    exact h2
  have hcontra := hsing ⟨(z1 : ↥ξ'.of.obj.curve.total), rfl⟩
    ⟨(z2 : ↥ξ'.of.obj.curve.total), rfl⟩
  rw [hf1, hf2] at hcontra
  have hαpt : α a₀ = f (pullback.fst π π p) := by
    simp only [hαdef, Scheme.Hom.comp_apply, hptP_apply]
  have hβpt : β a₀ = f (pullback.snd π π p) := by
    simp only [hβdef, Scheme.Hom.comp_apply, hptP_apply]
  rw [hαpt, hβpt] at hpt
  exact hpt hcontra

end HodgeAtoms
