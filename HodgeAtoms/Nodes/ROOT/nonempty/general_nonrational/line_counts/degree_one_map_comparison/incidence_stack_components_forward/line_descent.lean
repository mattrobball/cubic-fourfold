module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.unique_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pull_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_cartesian_comparison
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Gluing

public section
open CategoryTheory AlgebraicGeometry Limits Opposite
namespace HodgeAtoms
open Stack
attribute [local instance] IncidencePatchData.commRing IncidencePatchData.algebraC
local notation:max "S(" A ")" => Spec (CommRingCat.of A)
local notation:max "B(" A ")" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
local notation:max "π(" A ")" => ProjectiveSpace.toBase (Fin 2) S(A)
local notation "pr₀" => pullback.fst incidenceToBaseP5 incidenceToBaseP5
local notation "pr₁" => pullback.snd incidenceToBaseP5 incidenceToBaseP5

theorem incidenceLineDescent (V : SmoothProjectiveComplexVariety)
    (iP5 : V.scheme ⟶ incidenceP5) [Mono iP5]
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (I : Inc.IdealSheafData) {Λ : Type} (P : Λ → IncidencePatchData I)
    (hcov : ∀ z : I.subscheme, ∃ (i : Λ) (w : S((P i).A)), (P i).cov.base w = z)
    (D : ∀ i, LocalLineFamilyData V.scheme iP5 (P i).A (P i).x (P i).y
      (P i).i (P i).j (P i).d)
    (hb : ∀ i, (D i).lV ≫ V.structureMap = π((P i).A) ≫ B((P i).A).hom)
    (hx : ∀ i, (degreeStableMapProperty V 2 β).prop ⟨op B((P i).A)⟩
      (p1LineMarkedMap V (D i).lV (hb i) ((P i).x (P i).j) ((P i).y (P i).i)
        ((P i).y (P i).j) (P i).d (P i).hd)) :
    letI := degreeStableMapProperty_isClosed V 2 β
    let K := (degreeStableMapProperty V 2 β).fullsubcategory
    ∃ y : K.obj ⟨op (Over.mk (I.subschemeι ≫ structureInc))⟩,
      (markedMapMark 2 0 y.obj).left ≫ iP5 = I.subschemeι ≫ openImmP5 ≫ pr₀ ∧
      (markedMapMark 2 1 y.obj).left ≫ iP5 = I.subschemeι ≫ openImmP5 ≫ pr₁ := by
  let _ := degreeStableMapProperty_isClosed V 2 β
  let K := (degreeStableMapProperty V 2 β).fullsubcategory
  let S₀ := Over.mk (I.subschemeι ≫ structureInc)
  let U : Λ → Over S(ℂ) := fun i => B((P i).A)
  let f : ∀ i, U i ⟶ S₀ := fun i => Over.homMk (P i).cov (P i).overC
  let C : I.subscheme.OpenCover := Scheme.Cover.mkOfCovers Λ
    (fun i => S((P i).A)) (fun i => (P i).cov) hcov (fun i => (P i).isOpen)
  have hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology.over S(ℂ) S₀ := by
    apply (GrothendieckTopology.ofArrows_mem_over_iff Scheme.fppfTopology U f).mpr
    apply Scheme.zariskiTopology_le_fppfTopology _
    exact C.mem_grothendieckTopology
  let x (i : Λ) := p1LineMarkedMap V (D i).lV (hb i) ((P i).x (P i).j)
    ((P i).y (P i).i) ((P i).y (P i).j) (P i).d (P i).hd
  let η : ∀ i, K.obj ⟨op (U i)⟩ := fun i => ⟨x i, hx i⟩
  let J := Scheme.fppfTopology.over S(ℂ)
  let _ : K.IsStack J := HilbertGraph.homologicalDegreeComponent_isStack.{0} V 2 β
  have overlap {T : Over S(ℂ)} {i j : Λ} (a : T ⟶ U i) (b : T ⟶ U j)
      (e : a ≫ f i = b ≫ f j) :
      let A := (K.map a.op.toLoc).toFunctor.obj (η i)
      let B' := (K.map b.op.toLoc).toFunctor.obj (η j)
      Nonempty (A ⟶ B') ∧ Subsingleton (A ⟶ B') := by
    intro A B'
    have eq : a.left ≫ (P i).cov = b.left ≫ (P j).cov :=
      congrArg (fun u : T ⟶ S₀ => u.left) e
    obtain ⟨r, hr, er, r₀, r₁⟩ := incidenceLinePullData V iP5 (P i) (D i) (hb i) a
    obtain ⟨s, hs, es, s₀, s₁⟩ := incidenceLinePullData V iP5 (P j) (D j) (hb j) b
    have h : Nonempty (A.obj ≅ B'.obj) ∧ Subsingleton (A.obj ⟶ B'.obj) := by
      change Nonempty (((markedMapSlicePseudofunctor V.structureMap 2).map a.op.toLoc).toFunctor.obj
        (x i) ≅ ((markedMapSlicePseudofunctor V.structureMap 2).map b.op.toLoc).toFunctor.obj
          (x j)) ∧ Subsingleton (
          ((markedMapSlicePseudofunctor V.structureMap 2).map a.op.toLoc).toFunctor.obj (x i) ⟶
          ((markedMapSlicePseudofunctor V.structureMap 2).map b.op.toLoc).toFunctor.obj (x j))
      erw [markedMapSlicePseudofunctor_map_obj V.structureMap 2 a (x i),
        markedMapSlicePseudofunctor_map_obj V.structureMap 2 b (x j)]
      refine incidenceLineMarkedComparison (P i) (P j) (D i) (D j) a.left b.left eq
        ((markedMapPull V.structureMap 2 a).obj (x i))
        ((markedMapPull V.structureMap 2 b).obj (x j)) r s hr hs er es ?_
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [r₀, s₀, ← Category.assoc, ← Category.assoc b.left, eq]
      · rw [r₁, s₁, ← Category.assoc, ← Category.assoc b.left, eq]
    obtain ⟨⟨iso⟩, uniq⟩ := h
    exact ⟨⟨ObjectProperty.homMk iso.hom⟩, ⟨fun p q => ObjectProperty.hom_ext _ (uniq.elim p.hom q.hom)⟩⟩
  obtain ⟨y, hy⟩ := exists_glued_of_unique_overlap K (J := J) f hf η overlap
  have marks (i : Λ) (k : Fin 2) :
      (P i).cov ≫ (markedMapMark 2 k y.obj).left =
        (markedMapMark 2 k ((markedMapPull V.structureMap 2 (𝟙 (U i))).obj (x i))).left := by
    obtain ⟨e⟩ := hy i
    have m : ((markedMapSlicePseudofunctor V.structureMap 2).map
        (f i).op.toLoc).toFunctor.obj y.obj ⟶ x i := e.hom.hom
    rw [markedMapSlicePseudofunctor_map_obj] at m
    have q := markedMapMark_eq_of_hom 2 k m
    have e₁ := markedMapMark_pull 2 k (f i) y.obj
    have e₂ := markedMapMark_pull 2 k (𝟙 (U i)) (x i)
    exact congrArg (fun u : U i ⟶ Over.mk V.structureMap => u.left)
      (e₁.symm.trans (q.trans ((Category.id_comp _).symm.trans e₂.symm)))
  refine ⟨y, C.hom_ext _ _ ?_, C.hom_ext _ _ ?_⟩
  · intro (i : Λ)
    obtain ⟨r, _, er, h₀, h₁⟩ := incidenceLinePullData V iP5 (P i) (D i) (hb i) (𝟙 (U i))
    change (P i).cov ≫ (markedMapMark 2 0 y.obj).left ≫ iP5 = _
    erw [← Category.assoc, marks i, markedMapMark_left, Category.assoc, Category.assoc, er]
    exact h₀.trans (Category.id_comp _)
  · intro (i : Λ)
    obtain ⟨r, _, er, h₀, h₁⟩ := incidenceLinePullData V iP5 (P i) (D i) (hb i) (𝟙 (U i))
    change (P i).cov ≫ (markedMapMark 2 1 y.obj).left ≫ iP5 = _
    erw [← Category.assoc, marks i, markedMapMark_left, Category.assoc, Category.assoc, er]
    exact h₁.trans (Category.id_comp _)

end HodgeAtoms
