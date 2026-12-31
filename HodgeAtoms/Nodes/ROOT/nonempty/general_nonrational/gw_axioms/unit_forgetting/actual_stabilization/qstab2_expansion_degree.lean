module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The homological degree is preserved under section expansion: a stable prestable
expansion contracting onto a degree-β stable map, preserving the map to `Y` and the shifted
markings and sending the first marking to the section, itself has homological degree β. -/
@[blueprint "qstab2_expansion_degree"]
theorem qstab2ExpansionDegree
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (S : Over (Spec (.of ℂ))) (D : Section S n)
      (F : MarkedMapObject sY S.hom (n + 1))
      (p : F.of.obj.curve.total ⟶ (underlying D.right).curve.total)
      (hbase : p ≫ (underlying D.right).curve.toBase = F.of.obj.curve.toBase),
      (p ≫ (underlying D.right).map = F.of.obj.map) →
      (∀ i : Fin n,
        F.of.obj.curve.marking i.succ ≫ p = (underlying D.right).curve.marking i) →
      (D.hom.left = F.of.obj.curve.marking 0 ≫ p) →
      IsForgottenMarkFiberContraction F.of.obj (underlying D.right) 0 p hbase →
      PrestableMap.IsStableMap F.of.obj →
      (markedMapDegreeObjectProperty sY (n + 1) β).prop (LocallyDiscrete.mk (op S)) F := by
  intro sY Stable curve Section underlying S D F p hbase hmap hmarks hsec hfiber hFstable
  haveI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  -- Slice-typed copies of `F` and `G = D.right`.
  let ξF : (markedMapSlicePseudofunctor sY (n + 1)).obj (LocallyDiscrete.mk (op S)) := F
  let ζ0 : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)) := D.right.obj
  have hξFstable : (stableMapObjectProperty sY (n + 1)).prop
      (LocallyDiscrete.mk (op S)) ξF :=
    stableMapObjectProperty_prop_iff.mpr hFstable
  have hζstable : (stableMapObjectProperty sY n).prop (LocallyDiscrete.mk (op S)) ζ0 :=
    degreeStableMapProperty_stable D.right.property
  -- `G` has degree `β` by assumption on `D`.
  have hGdeg : (markedMapDegreeObjectProperty sY n β).prop
      (LocallyDiscrete.mk (op S)) ζ0 :=
    degreeStableMapProperty_degree D.right.property
  have hGcond : homologicalDegreeSubstackCondition Y.scheme sY n S ζ0 β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme sY n S ζ0 β).mpr hGdeg
  have hVGβ : markedMapDescendedDegreeOpen sY n S ζ0 β = ⊤ := hGdeg
  -- The contraction pulled back to any base change keeps `G` of degree `β` there.
  have hcompat := qstab2Part1CompatBaseChange Y (n + 1) S
    ⟨ξF, hξFstable⟩ β (Nat.succ_pos n)
    ⟨ζ0, hζstable⟩ hGcond p hbase hmap
    (fun i => hmarks i) hfiber
  -- Degree-open partitions of `F` and of `G` over `S`.
  obtain ⟨hFopen, -, hFcover, -, -, -⟩ :=
    (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y (n + 1)).2.2 S ξF
  obtain ⟨-, hGdisj, -, -, hGbc, -⟩ :=
    (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.2 S ζ0
  -- The object underlying a stable-slice base change is the marked-slice base change.
  have hobj : ∀ {m : ℕ} {T : Over (Spec (.of ℂ))} (a : T ⟶ S)
      (ξ : (markedMapSlicePseudofunctor sY m).obj (LocallyDiscrete.mk (op S)))
      (hξ : (stableMapObjectProperty sY m).prop (LocallyDiscrete.mk (op S)) ξ),
      (((stableMapSlicePseudofunctor sY m).map a.op.toLoc).toFunctor.obj ⟨ξ, hξ⟩).obj =
        ((markedMapSlicePseudofunctor sY m).map a.op.toLoc).toFunctor.obj ξ :=
    fun _ _ _ => rfl
  -- It suffices: every point of `S` lies in the degree-`β` open of `F`.
  show markedMapDescendedDegreeOpen sY (n + 1) S ξF β = ⊤
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro x
  have hxcover : x ∈ ⋃ γ, (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ : Set S.left) := by
    rw [hFcover]
    exact Set.mem_univ x
  obtain ⟨γ, hxγ⟩ := Set.mem_iUnion.mp hxcover
  -- The class `γ` at `x` must be `β`: otherwise `G` would have degrees `β` and `γ`
  -- at `x`, contradicting disjointness of its degree opens.
  have hγβ : γ = β := by
    by_contra hne
    obtain ⟨-, -, hFγ⟩ := hFopen γ
    obtain ⟨hζTβcond, hrbase, hrmap, -, hrfiber⟩ :=
      hcompat (Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom))
        (Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl)
    have hξTγ : homologicalDegreeSubstackCondition Y.scheme sY (n + 1)
        (Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom))
        (((stableMapSlicePseudofunctor sY (n + 1)).map
          (Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl).op.toLoc).toFunctor.obj
          ⟨ξF, hξFstable⟩).obj γ := by
      rw [hobj]
      exact (homologicalDegreeSubstackCondition_iff Y.scheme sY (n + 1) _ _ γ).mpr hFγ
    have hζTγcond := qstab2Part1BasicDegree Y (n + 1) _ _ γ hξTγ (Nat.succ_pos n)
      _ _ hrbase hrmap hrfiber
    rw [hobj] at hζTγcond
    have hγprop : (markedMapDegreeObjectProperty sY n γ).prop
        (LocallyDiscrete.mk (op (Over.mk
          ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom))))
        (((markedMapSlicePseudofunctor sY n).map
          (Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl).op.toLoc).toFunctor.obj
          ζ0) :=
      (homologicalDegreeSubstackCondition_iff Y.scheme sY n _ _ γ).mp hζTγcond
    have hU'γ : markedMapDescendedDegreeOpen sY n
        (Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom))
        (((markedMapSlicePseudofunctor sY n).map
          (Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl).op.toLoc).toFunctor.obj
          ζ0) γ = ⊤ := hγprop
    have hpre := (((hGbc (Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom))
      (Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl)).1 γ).1).symm
    rw [hU'γ] at hpre
    have htU : (⟨x, hxγ⟩ :
        ↥(Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom)).left) ∈
        ((Over.homMk (markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι rfl :
          (Over.mk ((markedMapDescendedDegreeOpen sY (n + 1) S ξF γ).ι ≫ S.hom)) ⟶ S)).left ⁻¹ᵁ
          (markedMapDescendedDegreeOpen Y.structureMap n S ζ0 γ) := by
      rw [hpre]
      trivial
    have hxVGγ : x ∈ (markedMapDescendedDegreeOpen sY n S ζ0 γ : Set S.left) := htU
    have hxVGβ : x ∈ (markedMapDescendedDegreeOpen sY n S ζ0 β : Set S.left) := by
      rw [hVGβ]
      exact Set.mem_univ x
    exact Set.disjoint_left.mp (hGdisj hne) hxVGγ hxVGβ
  rw [hγβ] at hxγ
  exact hxγ

end HodgeAtoms.Stack
