module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components_contra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_input_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_h1_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.incidence_bound
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleSectionComplement
import StacksFrontier.AlgebraicGeometry.Spaces.BranchCount
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.AttachingPointStalk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Geometry of the first-mark contractions and their naturality for family isomorphisms.
These conditions apply to the fixed-base functors before their assembly over the slice. -/
structure FirstMarkSliceQSliceFibers
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (q : ∀ S : Over (Spec (.of ℂ)), (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
        (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
    (r : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total) : Prop where
  fiber : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
    let F := η.obj.of.obj
    let G := ((q S).obj η).obj.of.obj
    ∃ (hbase : r S η ≫ G.curve.toBase = F.curve.toBase),
      r S η ≫ G.map = F.map ∧
      (∀ i : Fin (n - 1),
        F.curve.marking (Fin.cast (by omega) i.succ) ≫ r S η = G.curve.marking i) ∧
      extraMarkFiberDescription hn F G (Iso.refl _) (r S η) hbase
        (F.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ r S η)
        (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase])
  naturality : ∀ (S : Over (Spec (.of ℂ)))
      {η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩} (φ : η ⟶ η'),
    r S η ≫ ((q S).map φ).hom.iso.hom.hom.curve.hom =
      φ.hom.iso.hom.hom.curve.hom ≫ r S η'

/-- The designated base-change comparisons are exactly the natural isomorphisms
that identify the two contractions. Quantifying over all candidates retains uniqueness. -/
structure FirstMarkSliceQSliceBaseChange
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (q : ∀ S : Over (Spec (.of ℂ)), (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
        (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
    (r : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total)
    (h : FirstMarkSliceQSliceFibers Y β n hn q r)
    (c : ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S),
      (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor ⋙ q T) ≅
        (q S ⋙ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map a.op.toLoc).toFunctor)) : Prop where
  compatible_iff : ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S)
      (α : (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor ⋙ q T) ≅
        (q S ⋙ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map a.op.toLoc).toFunctor)),
    (∀ (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      let ηT := ((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor.obj η
      let F := η.obj.of.obj
      let G := ((q S).obj η).obj.of.obj
      r T ηT ≫ (α.app η).hom.hom.iso.hom.hom.curve.hom =
        Limits.pullback.map F.curve.toBase a.left G.curve.toBase a.left
          (r S η) (𝟙 _) (𝟙 _)
          (by obtain ⟨hbase, _⟩ := h.fiber S η; simpa using hbase.symm)
          (by simp)) ↔ α = c S T a

/-- The fixed-base first-mark stabilization functors, their contractions, and naturality. -/
private theorem firstMarkSliceFunctorData
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj] :
    ∃ (q : ∀ S : Over (Spec (.of ℂ)),
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
          (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
      (r : ∀ (S : Over (Spec (.of ℂ)))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total),
      (∀ (S : Over (Spec (.of ℂ)))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
        ∃ hbase : r S η ≫ ((q S).obj η).obj.of.obj.curve.toBase =
            η.obj.of.obj.curve.toBase,
          r S η ≫ ((q S).obj η).obj.of.obj.map = η.obj.of.obj.map ∧
          (∀ i : Fin (n - 1),
            η.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r S η =
              ((q S).obj η).obj.of.obj.curve.marking i) ∧
          IsForgottenMarkFiberContraction η.obj.of.obj ((q S).obj η).obj.of.obj
            ⟨0, by omega⟩ (r S η) hbase) ∧
      ∀ (S : Over (Spec (.of ℂ)))
        {η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩} (φ : η ⟶ η'),
        r S η ≫ ((q S).map φ).hom.iso.hom.hom.curve.hom =
          φ.hom.iso.hom.hom.curve.hom ≫ r S η' := by
  haveI := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hobj : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      ∃ (ζ : (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
        (ρ : η.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
        (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = η.obj.of.obj.curve.toBase),
        ρ ≫ ζ.obj.of.obj.map = η.obj.of.obj.map ∧
        (∀ i : Fin (n - 1), η.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
          ζ.obj.of.obj.curve.marking i) ∧
        IsForgottenMarkFiberContraction η.obj.of.obj ζ.obj.of.obj ⟨0, by omega⟩ ρ hbase ∧
        (∀ (ξ' : (stableMapSlicePseudofunctor Y.structureMap n).obj
            (LocallyDiscrete.mk (op S)))
          (_hξ' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n S ξ'.obj β)
          (φs : (⟨η.obj, degreeStableMapProperty_stable η.property⟩ :
              (stableMapSlicePseudofunctor Y.structureMap n).obj
                (LocallyDiscrete.mk (op S))) ⟶ ξ')
          (ζ' : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
            (LocallyDiscrete.mk (op S)))
          (_hζ' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n - 1) S
            ζ'.obj β)
          (ρ' : ξ'.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
          (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase = ξ'.obj.of.obj.curve.toBase),
          ρ' ≫ ζ'.obj.of.obj.map = ξ'.obj.of.obj.map →
          (∀ i : Fin (n - 1),
            ξ'.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ' =
              ζ'.obj.of.obj.curve.marking i) →
          IsForgottenMarkFiberContraction ξ'.obj.of.obj ζ'.obj.of.obj ⟨0, by omega⟩ ρ'
            hbase' →
          ∃! e : (⟨ζ.obj, degreeStableMapProperty_stable ζ.property⟩ :
              (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
                (LocallyDiscrete.mk (op S))) ≅ ζ',
            ρ ≫ e.hom.hom.iso.hom.hom.curve.hom =
              φs.hom.iso.hom.hom.curve.hom ≫ ρ') := by
    intro S η
    have hβ : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n S η.obj β :=
      (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n S η.obj β).mpr
        (degreeStableMapProperty_degree η.property)
    obtain ⟨ζs, hζdeg, ρ, hbase, hmap, hmarks, hfiber, _huniq, _hbc, hinput⟩ :=
      qstab2Part1 Y n S ⟨η.obj, degreeStableMapProperty_stable η.property⟩ β hβ (by omega) hβn
    let ζd : (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩ :=
      ⟨ζs.obj, degreeStableMapProperty_intro
        ((homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) S ζs.obj β).mp
          hζdeg) ζs.property⟩
    exact ⟨ζd, ρ, hbase, hmap, hmarks, hfiber, hinput⟩
  choose ζd ρ hbase hmap hmarks hfiber hinput using hobj
  let ξsOf : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      (stableMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op S)) :=
    fun S η => ⟨η.obj, degreeStableMapProperty_stable η.property⟩
  let ζsOf : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj (LocallyDiscrete.mk (op S)) :=
    fun S η => ⟨(ζd S η).obj, degreeStableMapProperty_stable (ζd S η).property⟩
  have hmapE : ∀ (S : Over (Spec (.of ℂ)))
      (η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩) (φ : η ⟶ η'),
      ∃! e : ζsOf S η ≅ ζsOf S η',
        ρ S η ≫ e.hom.hom.iso.hom.hom.curve.hom =
          (ObjectProperty.homMk φ.hom).hom.iso.hom.hom.curve.hom ≫ ρ S η' := by
    intro S η η' φ
    exact hinput S η (ξsOf S η')
      ((homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n S η'.obj β).mpr
        (degreeStableMapProperty_degree η'.property))
      (ObjectProperty.homMk φ.hom) (ζsOf S η')
      ((homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) S
        (ζd S η').obj β).mpr (degreeStableMapProperty_degree (ζd S η').property))
      (ρ S η') (hbase S η') (hmap S η') (hmarks S η') (hfiber S η')
  choose e he using hmapE
  refine ⟨fun S =>
    { obj := ζd S,
      map := fun φ => ObjectProperty.homMk (e S _ _ φ).hom.hom,
      map_id := ?_,
      map_comp := ?_ }, fun S η => ρ S η, ?_, ?_⟩
  · intro X
    show (ObjectProperty.homMk (e S X X (𝟙 X)).hom.hom : ζd S X ⟶ ζd S X) = 𝟙 (ζd S X)
    have heq : e S X X (𝟙 X) = Iso.refl (ζsOf S X) :=
      ((he S X X (𝟙 X)).2 (Iso.refl (ζsOf S X)) (by
        have hid2 : ∀ (m : ℕ) (A : (markedMapSlicePseudofunctor Y.structureMap m).obj ⟨op S⟩),
            (CategoryTheory.CoreHom.iso (𝟙 A)).hom.hom.curve.hom =
              𝟙 A.of.obj.curve.total := fun m A => rfl
        change ρ S X ≫ (CategoryTheory.CoreHom.iso (𝟙 (ζsOf S X).obj)).hom.hom.curve.hom =
          (CategoryTheory.CoreHom.iso (𝟙 X.obj)).hom.hom.curve.hom ≫ ρ S X
        simp only [hid2, Category.id_comp]
        exact Category.comp_id _)).symm
    rw [heq]
    apply ObjectProperty.hom_ext
    show (Iso.refl (ζsOf S X)).hom.hom = 𝟙 (ζd S X).obj
    simp only [Iso.refl_hom]
    exact ObjectProperty.FullSubcategory.id_hom _ (ζsOf S X)
  · intro X Y Z φ ψ
    show (ObjectProperty.homMk (e S X Z (φ ≫ ψ)).hom.hom : ζd S X ⟶ ζd S Z) =
      (ObjectProperty.homMk (e S X Y φ).hom.hom : ζd S X ⟶ ζd S Y) ≫
        (ObjectProperty.homMk (e S Y Z ψ).hom.hom : ζd S Y ⟶ ζd S Z)
    have hcurve : ((e S X Y φ).trans (e S Y Z ψ)).hom.hom.iso.hom.hom.curve.hom =
        (e S X Y φ).hom.hom.iso.hom.hom.curve.hom ≫
          (e S Y Z ψ).hom.hom.iso.hom.hom.curve.hom := by
      simp only [Iso.trans_hom]
      exact MarkedMapPrestack.crv_comp _ _
    have hcurveφψ : (ObjectProperty.homMk (φ ≫ ψ).hom).hom.iso.hom.hom.curve.hom =
        φ.hom.iso.hom.hom.curve.hom ≫ ψ.hom.iso.hom.hom.curve.hom :=
      MarkedMapPrestack.crv_comp _ _
    have hcand : ρ S X ≫ ((e S X Y φ).trans (e S Y Z ψ)).hom.hom.iso.hom.hom.curve.hom =
        (ObjectProperty.homMk (φ ≫ ψ).hom).hom.iso.hom.hom.curve.hom ≫ ρ S Z := by
      have h1 : ρ S X ≫ (e S X Y φ).hom.hom.iso.hom.hom.curve.hom =
          φ.hom.iso.hom.hom.curve.hom ≫ ρ S Y := (he S X Y φ).1
      have h2 : ρ S Y ≫ (e S Y Z ψ).hom.hom.iso.hom.hom.curve.hom =
          ψ.hom.iso.hom.hom.curve.hom ≫ ρ S Z := (he S Y Z ψ).1
      calc ρ S X ≫ ((e S X Y φ).trans (e S Y Z ψ)).hom.hom.iso.hom.hom.curve.hom
          = (ρ S X ≫ (e S X Y φ).hom.hom.iso.hom.hom.curve.hom) ≫
              (e S Y Z ψ).hom.hom.iso.hom.hom.curve.hom := by
            rw [hcurve, ← Category.assoc]
        _ = (φ.hom.iso.hom.hom.curve.hom ≫ ρ S Y) ≫
              (e S Y Z ψ).hom.hom.iso.hom.hom.curve.hom := by
            rw [h1]
        _ = φ.hom.iso.hom.hom.curve.hom ≫
              (ρ S Y ≫ (e S Y Z ψ).hom.hom.iso.hom.hom.curve.hom) :=
            Category.assoc _ _ _
        _ = φ.hom.iso.hom.hom.curve.hom ≫
              (ψ.hom.iso.hom.hom.curve.hom ≫ ρ S Z) := by
            rw [h2]
        _ = (φ.hom.iso.hom.hom.curve.hom ≫ ψ.hom.iso.hom.hom.curve.hom) ≫ ρ S Z :=
            (Category.assoc _ _ _).symm
        _ = (ObjectProperty.homMk (φ ≫ ψ).hom).hom.iso.hom.hom.curve.hom ≫ ρ S Z := by
            rw [hcurveφψ]
    have heq : e S X Z (φ ≫ ψ) = (e S X Y φ).trans (e S Y Z ψ) :=
      ((he S X Z (φ ≫ ψ)).2 _ hcand).symm
    rw [heq]
    apply ObjectProperty.hom_ext
    show ((e S X Y φ).trans (e S Y Z ψ)).hom.hom =
      (e S X Y φ).hom.hom ≫ (e S Y Z ψ).hom.hom
    simp only [Iso.trans_hom]
    exact ObjectProperty.FullSubcategory.comp_hom _ _ _
  · intro S η
    exact ⟨hbase S η, hmap S η, hmarks S η, hfiber S η⟩
  · intro S X Y φ
    exact (he S X Y φ).1

/-- The unique objectwise base-change comparison for one contraction. -/
private theorem firstMarkSliceObjectwiseComparison
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (q : ∀ S : Over (Spec (.of ℂ)),
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
        (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
    (r : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total)
    (hcompat : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      ∃ hbase : r S η ≫ ((q S).obj η).obj.of.obj.curve.toBase =
          η.obj.of.obj.curve.toBase,
        r S η ≫ ((q S).obj η).obj.of.obj.map = η.obj.of.obj.map ∧
        (∀ i : Fin (n - 1),
          η.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r S η =
            ((q S).obj η).obj.of.obj.curve.marking i) ∧
        IsForgottenMarkFiberContraction η.obj.of.obj ((q S).obj η).obj.of.obj
          ⟨0, by omega⟩ (r S η) hbase)
    (S T : Over (Spec (.of ℂ))) (a : T ⟶ S)
    (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩) :
    ∃! e : (q T).obj (((degreeStableMapProperty Y n β).fullsubcategory.map
          a.op.toLoc).toFunctor.obj η) ≅
        (((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
          a.op.toLoc).toFunctor.obj ((q S).obj η)),
      r T (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.obj η) ≫
          e.hom.hom.iso.hom.hom.curve.hom =
        Limits.pullback.map η.obj.of.obj.curve.toBase a.left
          ((q S).obj η).obj.of.obj.curve.toBase a.left (r S η) (𝟙 _) (𝟙 _)
          (by obtain ⟨hbase, _⟩ := hcompat S η; simpa using hbase.symm)
          (by simp) := by
  haveI := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨hbaseS, hmapS, hmarksS, hfiberS⟩ := hcompat S η
  set ηT := ((degreeStableMapProperty Y n β).fullsubcategory.map
    a.op.toLoc).toFunctor.obj η with hηTdef
  obtain ⟨hbaseT, hmapT, hmarksT, hfiberT⟩ := hcompat T ηT
  have hn0 : 0 < n := by omega
  let ξS : (stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op S)) :=
    ⟨η.obj, degreeStableMapProperty_stable η.property⟩
  let ζS : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)) :=
    ⟨((q S).obj η).obj, degreeStableMapProperty_stable ((q S).obj η).property⟩
  let ξT : (stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op T)) :=
    ((stableMapSlicePseudofunctor Y.structureMap n).map a.op.toLoc).toFunctor.obj ξS
  let ζpullT : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op T)) :=
    ((stableMapSlicePseudofunctor Y.structureMap (n - 1)).map
      a.op.toLoc).toFunctor.obj ζS
  let ζqT : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op T)) :=
    ⟨((q T).obj ηT).obj, degreeStableMapProperty_stable ((q T).obj ηT).property⟩
  have hζS : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n - 1) S
      ζS.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) S
      ζS.obj β).mpr (degreeStableMapProperty_degree ((q S).obj η).property)
  have hξTdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n T
      ξT.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n T
      ξT.obj β).mpr (degreeStableMapProperty_degree ηT.property)
  have hζqT : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n - 1) T
      ζqT.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) T
      ζqT.obj β).mpr (degreeStableMapProperty_degree ((q T).obj ηT).property)
  obtain ⟨hζpullT, hrbasePull, hmapPull, hmarksPull, hfiberPull⟩ :=
    qstab2Part1CompatBaseChange Y n S ξS β hn0 ζS hζS (r S η) hbaseS hmapS
      hmarksS hfiberS T a
  let rPull : ξT.obj.of.obj.curve.total ⟶ ζpullT.obj.of.obj.curve.total :=
    Limits.pullback.map ξS.obj.of.obj.curve.toBase a.left
      ζS.obj.of.obj.curve.toBase a.left (r S η) (𝟙 _) (𝟙 _)
      (by simpa using hbaseS.symm) (by simp)
  obtain ⟨eS, heS, huniqS⟩ :=
    qstab2Part1CompatInputIso Y n T ξT β hn0 ζqT hζqT (r T ηT) hbaseT hmapT
      hmarksT hfiberT ξT hξTdeg (𝟙 ξT) ζpullT hζpullT rPull hrbasePull hmapPull
      hmarksPull hfiberPull
  have heS' : r T ηT ≫ eS.hom.hom.iso.hom.hom.curve.hom = rPull := by
    refine heS.trans ?_
    change 𝟙 ξT.obj.of.obj.curve.total ≫ rPull = rPull
    exact Category.id_comp _
  let eD : (q T).obj ηT ≅
      (((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
        a.op.toLoc).toFunctor.obj ((q S).obj η)) :=
    ((degreeStableMapProperty Y (n - 1) β).prop ⟨op T⟩).isoMk
      (((stableMapObjectProperty Y.structureMap (n - 1)).prop ⟨op T⟩).ι.mapIso eS)
  refine ⟨eD, ?_, ?_⟩
  · exact heS'
  · intro f hf
    let fS : ζqT ≅ ζpullT :=
      ((stableMapObjectProperty Y.structureMap (n - 1)).prop ⟨op T⟩).isoMk
        (((degreeStableMapProperty Y (n - 1) β).prop ⟨op T⟩).ι.mapIso f)
    have hfeq : fS = eS := by
      apply huniqS
      change r T ηT ≫ fS.hom.hom.iso.hom.hom.curve.hom =
        𝟙 ξT.obj.of.obj.curve.total ≫ rPull
      rw [Category.id_comp]
      exact hf
    apply Iso.ext
    apply ObjectProperty.hom_ext
    have hhom : f.hom.hom = eS.hom.hom :=
      congrArg (fun i : ζqT ≅ ζpullT => i.hom.hom) hfeq
    exact hhom

/-- Two comparison arrows from `q_T(a*η)` to `a*(q_S η')` that carry the contraction of
`a*η`, followed by the pulled-back family isomorphism `a*φ`, to the pullback of the
contraction of `η'` are equal. -/
private theorem firstMarkSliceComparisonUnique
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (q : ∀ S : Over (Spec (.of ℂ)),
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
        (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
    (r : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total)
    (hcompat : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      ∃ hbase : r S η ≫ ((q S).obj η).obj.of.obj.curve.toBase =
          η.obj.of.obj.curve.toBase,
        r S η ≫ ((q S).obj η).obj.of.obj.map = η.obj.of.obj.map ∧
        (∀ i : Fin (n - 1),
          η.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r S η =
            ((q S).obj η).obj.of.obj.curve.marking i) ∧
        IsForgottenMarkFiberContraction η.obj.of.obj ((q S).obj η).obj.of.obj
          ⟨0, by omega⟩ (r S η) hbase)
    (S T : Over (Spec (.of ℂ))) (a : T ⟶ S)
    {η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩} (φ : η ⟶ η')
    (m₁ m₂ : (q T).obj (((degreeStableMapProperty Y n β).fullsubcategory.map
          a.op.toLoc).toFunctor.obj η) ⟶
        ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
          a.op.toLoc).toFunctor.obj ((q S).obj η'))
    (hm₁ : r T (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.obj η) ≫ m₁.hom.iso.hom.hom.curve.hom =
        (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.map φ).hom.iso.hom.hom.curve.hom ≫
          Limits.pullback.map η'.obj.of.obj.curve.toBase a.left
            ((q S).obj η').obj.of.obj.curve.toBase a.left (r S η') (𝟙 _) (𝟙 _)
            (by obtain ⟨hbase, _⟩ := hcompat S η'; simpa using hbase.symm)
            (by simp))
    (hm₂ : r T (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.obj η) ≫ m₂.hom.iso.hom.hom.curve.hom =
        (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.map φ).hom.iso.hom.hom.curve.hom ≫
          Limits.pullback.map η'.obj.of.obj.curve.toBase a.left
            ((q S).obj η').obj.of.obj.curve.toBase a.left (r S η') (𝟙 _) (𝟙 _)
            (by obtain ⟨hbase, _⟩ := hcompat S η'; simpa using hbase.symm)
            (by simp)) :
    m₁ = m₂ := by
  have := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hn0 : 0 < n := by omega
  let ηT := ((degreeStableMapProperty Y n β).fullsubcategory.map
    a.op.toLoc).toFunctor.obj η
  let ηT' := ((degreeStableMapProperty Y n β).fullsubcategory.map
    a.op.toLoc).toFunctor.obj η'
  obtain ⟨hbaseT, hmapT, hmarksT, hfiberT⟩ := hcompat T ηT
  obtain ⟨hbaseS', hmapS', hmarksS', hfiberS'⟩ := hcompat S η'
  let ξT : (stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op T)) :=
    ⟨ηT.obj, degreeStableMapProperty_stable ηT.property⟩
  let ξS' : (stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op S)) :=
    ⟨η'.obj, degreeStableMapProperty_stable η'.property⟩
  let ξT' : (stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op T)) :=
    ((stableMapSlicePseudofunctor Y.structureMap n).map a.op.toLoc).toFunctor.obj ξS'
  let ζS' : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)) :=
    ⟨((q S).obj η').obj, degreeStableMapProperty_stable ((q S).obj η').property⟩
  let ζpullT' : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op T)) :=
    ((stableMapSlicePseudofunctor Y.structureMap (n - 1)).map
      a.op.toLoc).toFunctor.obj ζS'
  let ζqT : (stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op T)) :=
    ⟨((q T).obj ηT).obj, degreeStableMapProperty_stable ((q T).obj ηT).property⟩
  have hζS' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n - 1) S
      ζS'.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) S
      ζS'.obj β).mpr (degreeStableMapProperty_degree ((q S).obj η').property)
  have hξT'deg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n T
      ξT'.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n T
      ξT'.obj β).mpr (degreeStableMapProperty_degree ηT'.property)
  have hζqT : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n - 1) T
      ζqT.obj β :=
    (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap (n - 1) T
      ζqT.obj β).mpr (degreeStableMapProperty_degree ((q T).obj ηT).property)
  obtain ⟨hζpullT', hrbasePull, hmapPull, hmarksPull, hfiberPull⟩ :=
    qstab2Part1CompatBaseChange Y n S ξS' β hn0 ζS' hζS' (r S η') hbaseS' hmapS'
      hmarksS' hfiberS' T a
  let rPull : ξT'.obj.of.obj.curve.total ⟶ ζpullT'.obj.of.obj.curve.total :=
    Limits.pullback.map ξS'.obj.of.obj.curve.toBase a.left
      ζS'.obj.of.obj.curve.toBase a.left (r S η') (𝟙 _) (𝟙 _)
      (by simpa using hbaseS'.symm) (by simp)
  let φT : ξT ⟶ ξT' := ObjectProperty.homMk
    (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor.map φ).hom
  obtain ⟨eS, _heS, huniqS⟩ :=
    qstab2Part1CompatInputIso Y n T ξT β hn0 ζqT hζqT (r T ηT) hbaseT hmapT
      hmarksT hfiberT ξT' hξT'deg φT ζpullT' hζpullT' rPull hrbasePull hmapPull
      hmarksPull hfiberPull
  have key : ∀ m : (q T).obj ηT ⟶
        ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
          a.op.toLoc).toFunctor.obj ((q S).obj η'),
      r T ηT ≫ m.hom.iso.hom.hom.curve.hom =
        (((degreeStableMapProperty Y n β).fullsubcategory.map
            a.op.toLoc).toFunctor.map φ).hom.iso.hom.hom.curve.hom ≫
          Limits.pullback.map η'.obj.of.obj.curve.toBase a.left
            ((q S).obj η').obj.of.obj.curve.toBase a.left (r S η') (𝟙 _) (𝟙 _)
            (by obtain ⟨hbase, _⟩ := hcompat S η'; simpa using hbase.symm)
            (by simp) →
      m.hom = eS.hom.hom := by
    intro m hm
    let E : ζqT ≅ ζpullT' :=
      ((stableMapObjectProperty Y.structureMap (n - 1)).prop ⟨op T⟩).isoMk
        (Core.isoMk (x := ζqT.obj) (y := ζpullT'.obj) m.hom.iso)
    have hE : E = eS := huniqS E hm
    exact congrArg (fun i : ζqT ≅ ζpullT' => i.hom.hom) hE
  apply ObjectProperty.hom_ext
  exact (key m₁ hm₁).trans (key m₂ hm₂).symm

/-- The base-change comparisons of the fixed-base first-mark functors: for every `a : T ⟶ S`
there is a natural isomorphism from `q_T` after pullback to pullback after `q_S`, and it is
the only one carrying the contraction of each `a*η` to the pullback of the contraction of
`η`. -/
private theorem firstMarkSliceBaseChangeNatIso
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (q : ∀ S : Over (Spec (.of ℂ)),
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩ ⥤
        (degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj ⟨op S⟩)
    (r : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶ ((q S).obj η).obj.of.obj.curve.total)
    (hcompat : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      ∃ hbase : r S η ≫ ((q S).obj η).obj.of.obj.curve.toBase =
          η.obj.of.obj.curve.toBase,
        r S η ≫ ((q S).obj η).obj.of.obj.map = η.obj.of.obj.map ∧
        (∀ i : Fin (n - 1),
          η.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r S η =
            ((q S).obj η).obj.of.obj.curve.marking i) ∧
        IsForgottenMarkFiberContraction η.obj.of.obj ((q S).obj η).obj.of.obj
          ⟨0, by omega⟩ (r S η) hbase)
    (hnatural : ∀ (S : Over (Spec (.of ℂ)))
      {η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩} (φ : η ⟶ η'),
      r S η ≫ ((q S).map φ).hom.iso.hom.hom.curve.hom =
        φ.hom.iso.hom.hom.curve.hom ≫ r S η') :
    ∃ c : ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S),
        (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor ⋙ q T) ≅
          (q S ⋙ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
            a.op.toLoc).toFunctor),
      ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S)
        (α : (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor ⋙
            q T) ≅
          (q S ⋙ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
            a.op.toLoc).toFunctor)),
        (∀ (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
          r T (((degreeStableMapProperty Y n β).fullsubcategory.map
              a.op.toLoc).toFunctor.obj η) ≫ (α.app η).hom.hom.iso.hom.hom.curve.hom =
            Limits.pullback.map η.obj.of.obj.curve.toBase a.left
              ((q S).obj η).obj.of.obj.curve.toBase a.left (r S η) (𝟙 _) (𝟙 _)
              (by obtain ⟨hbase, _⟩ := hcompat S η; simpa using hbase.symm)
              (by simp)) ↔ α = c S T a := by
  have hobj := firstMarkSliceObjectwiseComparison Y β n hn q r hcompat
  choose e he using hobj
  have hnat : ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S)
      {η η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩} (φ : η ⟶ η'),
      (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor ⋙
          q T).map φ ≫ (e S T a η').hom =
        (e S T a η).hom ≫ (q S ⋙ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
          a.op.toLoc).toFunctor).map φ := by
    intro S T a η η' φ
    have hpull : ∀ (m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
        {X X' : (degreeStableMapProperty Y m β).fullsubcategory.obj ⟨op S⟩} (ψ : X ⟶ X'),
        (((degreeStableMapProperty Y m β).fullsubcategory.map
            a.op.toLoc).toFunctor.map ψ).hom.iso.hom.hom.curve.hom =
          Limits.pullback.map X.obj.of.obj.curve.toBase a.left
            X'.obj.of.obj.curve.toBase a.left ψ.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
            (by simp) (by simp) :=
      fun m _ _ _ ψ => MarkedMapPrestack.pull_map_curve a ψ.hom
    apply firstMarkSliceComparisonUnique Y β n hn q r hcompat S T a φ
    · change r T _ ≫ (((q T).map _).hom.iso.hom.hom.curve.hom ≫
          (e S T a η').hom.hom.iso.hom.hom.curve.hom) = _
      rw [← Category.assoc, hnatural, Category.assoc, (he S T a η').1]
      rfl
    · change r T _ ≫ ((e S T a η).hom.hom.iso.hom.hom.curve.hom ≫
          (((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map
            a.op.toLoc).toFunctor.map ((q S).map φ)).hom.iso.hom.hom.curve.hom) = _
      rw [← Category.assoc, (he S T a η).1, hpull (n - 1), hpull n]
      have hsq : ∀ {A B C D Sb Tb : Scheme.{0}} (pA : A ⟶ Sb) (pB : B ⟶ Sb) (pC : C ⟶ Sb)
          (pD : D ⟶ Sb) (t : Tb ⟶ Sb) (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
          (hf : pA ≫ 𝟙 Sb = f ≫ pB) (hg : pB ≫ 𝟙 Sb = g ≫ pD)
          (hf' : pA ≫ 𝟙 Sb = f' ≫ pC) (hg' : pC ≫ 𝟙 Sb = g' ≫ pD),
          f ≫ g = f' ≫ g' →
          Limits.pullback.map pA t pB t f (𝟙 _) (𝟙 _) hf (by simp) ≫
              Limits.pullback.map pB t pD t g (𝟙 _) (𝟙 _) hg (by simp) =
            Limits.pullback.map pA t pC t f' (𝟙 _) (𝟙 _) hf' (by simp) ≫
              Limits.pullback.map pC t pD t g' (𝟙 _) (𝟙 _) hg' (by simp) := by
        intro A B C D Sb Tb pA pB pC pD t f g f' g' hf hg hf' hg' h
        apply Limits.pullback.hom_ext
        · simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.map,
            Limits.pullback.lift_fst_assoc]
          rw [h]
        · simp
      exact hsq _ _ _ _ _ _ _ _ _ _ _ _ _ (hnatural S φ)
  refine ⟨fun S T a => NatIso.ofComponents (e S T a) (fun φ => hnat S T a φ), ?_⟩
  intro S T a α
  constructor
  · intro hα
    apply Iso.ext
    apply NatTrans.ext
    funext η
    exact congrArg Iso.hom ((he S T a η).2 (α.app η) (hα η))
  · rintro rfl η
    exact (he S T a η).1

/-- Nonexceptional geometric fibre: if a contraction over a field is already an
isomorphism, carries the forgotten marking to the chosen section and sends the
remaining markings to the markings of the target, with no remaining marking
equal to the forgotten one, then it satisfies the extra-mark geometric fibre
description for every extra condition. The section point is smooth and
unmarked, transported across the isomorphism from the forgotten marking, so
the exceptional antecedent is impossible. -/
private theorem extraMarkGeometricFiberDescription_of_isIso
    {K : Type} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) m}
    {C : PointedPrestableFamily (Spec (.of K)) n}
    {r : C'.total ⟶ C.total} [IsIso r] (hrbase : r ≫ C.toBase = C'.toBase)
    {δ : Spec (.of K) ⟶ C.total} {forgotten : Fin m} {remaining : Fin n → Fin m}
    (hδ : C'.marking forgotten ≫ r = δ)
    (hrem : ∀ i : Fin n, C'.marking (remaining i) ≫ r = C.marking i)
    (hne : ∀ i : Fin n, remaining i ≠ forgotten)
    (extra : Set C'.total → {Z : Scheme.{0}} → (Z ⟶ C'.total) →
      Set C'.total → Prop) :
    ExtraMarkGeometricFiberDescription C' C r δ forgotten remaining extra := by
  have hq_smooth : C'.marking forgotten (IsLocalRing.closedPoint K) ∈
      C'.toBase.smoothLocus :=
    C'.range_marking_subset_smoothLocus forgotten ⟨IsLocalRing.closedPoint K, rfl⟩
  have hδpt : δ (IsLocalRing.closedPoint K) =
      r (C'.marking forgotten (IsLocalRing.closedPoint K)) := by
    rw [← hδ]
    exact Scheme.Hom.comp_apply _ _ _
  have hsmooth : C'.toBase.smoothLocus = r ⁻¹ᵁ C.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (CategoryTheory.asIso r)
      (Iso.refl (Spec (.of K))) C'.toBase C.toBase (by simpa using hrbase)
    simpa using h
  have hmem : r (C'.marking forgotten (IsLocalRing.closedPoint K)) ∈
      C.toBase.smoothLocus := by
    have h2 : C'.marking forgotten (IsLocalRing.closedPoint K) ∈
        r ⁻¹ᵁ C.toBase.smoothLocus := by
      rw [← hsmooth]
      exact hq_smooth
    exact h2
  have hsmooth_pt : δ (IsLocalRing.closedPoint K) ∈ C.toBase.smoothLocus := by
    rw [hδpt]
    exact hmem
  have hunmarked : ¬ ∃ i : Fin n, C.marking i (IsLocalRing.closedPoint K) =
      δ (IsLocalRing.closedPoint K) := by
    rintro ⟨i, hi⟩
    have hrempt : C.marking i (IsLocalRing.closedPoint K) =
        r (C'.marking (remaining i) (IsLocalRing.closedPoint K)) := by
      have h := Scheme.Hom.comp_apply (C'.marking (remaining i)) r
        (IsLocalRing.closedPoint K)
      rw [hrem i] at h
      exact h
    have heq : C'.marking (remaining i) (IsLocalRing.closedPoint K) =
        C'.marking forgotten (IsLocalRing.closedPoint K) := by
      have hinj : Function.Injective r := by
        intro a b hab
        have h := congrArg (⇑(CategoryTheory.inv r)) hab
        simpa [← Scheme.Hom.comp_apply] using h
      apply hinj
      rw [← hrempt, hi, hδpt]
    exact C'.marking_apply_ne (hne i) _ heq
  refine ⟨?_, ?_⟩
  · intro _
    infer_instance
  · intro _ _ h
    have h' : δ (IsLocalRing.closedPoint K) ∉ C.toBase.smoothLocus ∨
        (∃ i : Fin n, C.marking i (IsLocalRing.closedPoint K) =
          δ (IsLocalRing.closedPoint K)) := h
    rcases h' with h' | h'
    · exact absurd hsmooth_pt h'
    · exact absurd h' hunmarked

/-- Pullback characterization of the nonexceptional case: let `rₜ` and `δₜ`
be the base changes along `t : Spec K ⟶ S`, characterized by their first and
second pullback components (`rₜ` lies over `r`, and `δₜ` lies over `t ≫ δ`).
If `rₜ` is an isomorphism, the base-changed pointed prestable curves with
`rₜ` and `δₜ` satisfy the extra-mark geometric fibre description for every
extra condition. The marking equations are checked componentwise from the
characterizing equations and the pullback marking equations. -/
private theorem extraMarkGeometricFiberDescription_pullback_of_isIso
    {S : Scheme.{0}} {K : Type} [Field K] {m n : ℕ}
    {F : PointedPrestableFamily S m} {G : PointedPrestableFamily S n}
    {r : F.total ⟶ G.total} (hbase : r ≫ G.toBase = F.toBase)
    {δ : S ⟶ G.total} (hδsec : δ ≫ G.toBase = 𝟙 S)
    {forgotten : Fin m} {remaining : Fin n → Fin m}
    (hδmark : F.marking forgotten ≫ r = δ)
    (hrem : ∀ i : Fin n, F.marking (remaining i) ≫ r = G.marking i)
    (hne : ∀ i : Fin n, remaining i ≠ forgotten)
    (t : Spec (.of K) ⟶ S)
    {rₜ : (F.pullback t).total ⟶ (G.pullback t).total}
    {δₜ : Spec (.of K) ⟶ (G.pullback t).total} [IsIso rₜ]
    (hrfst : rₜ ≫ pullback.fst G.toBase t = pullback.fst F.toBase t ≫ r)
    (hrsnd : rₜ ≫ pullback.snd G.toBase t = pullback.snd F.toBase t)
    (hδfst : δₜ ≫ pullback.fst G.toBase t = t ≫ δ)
    (hδsnd : δₜ ≫ pullback.snd G.toBase t = 𝟙 (Spec (.of K)))
    (extra : Set (F.pullback t).total → {Z : Scheme.{0}} →
      (Z ⟶ (F.pullback t).total) → Set (F.pullback t).total → Prop) :
    ExtraMarkGeometricFiberDescription (F.pullback t) (G.pullback t)
      rₜ δₜ forgotten remaining extra := by
  have hfstcalc : ∀ j : Fin m,
      ((F.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.toBase t =
        (t ≫ F.marking j) ≫ r := by
    intro j
    calc ((F.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.toBase t
        = (F.pullback t).marking j ≫ (pullback.fst F.toBase t ≫ r) :=
          (Category.assoc _ _ _).trans (congrArg _ hrfst)
      _ = (t ≫ F.marking j) ≫ r :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun f ↦ f ≫ r)
              (PointedPrestableFamily.pullback_marking_fst F t j))
  have hsndcalc : ∀ j : Fin m,
      ((F.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.toBase t =
        𝟙 (Spec (.of K)) := by
    intro j
    calc ((F.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.toBase t
        = (F.pullback t).marking j ≫ pullback.snd F.toBase t :=
          (Category.assoc _ _ _).trans (congrArg _ hrsnd)
      _ = 𝟙 (Spec (.of K)) :=
          PointedPrestableFamily.pullback_marking_snd F t j
  refine extraMarkGeometricFiberDescription_of_isIso ?_ ?_ ?_ hne extra
  · rw [PointedPrestableFamily.pullback_toBase,
      PointedPrestableFamily.pullback_toBase]
    exact hrsnd
  · apply pullback.hom_ext
    · calc ((F.pullback t).marking forgotten ≫ rₜ) ≫
            pullback.fst G.toBase t
          = (t ≫ F.marking forgotten) ≫ r := hfstcalc forgotten
        _ = t ≫ δ :=
            (Category.assoc _ _ _).trans (congrArg _ hδmark)
        _ = δₜ ≫ pullback.fst G.toBase t := hδfst.symm
    · calc ((F.pullback t).marking forgotten ≫ rₜ) ≫
            pullback.snd G.toBase t
          = 𝟙 (Spec (.of K)) := hsndcalc forgotten
        _ = δₜ ≫ pullback.snd G.toBase t := hδsnd.symm
  · intro i
    apply pullback.hom_ext
    · calc ((F.pullback t).marking (remaining i) ≫ rₜ) ≫
            pullback.fst G.toBase t
          = (t ≫ F.marking (remaining i)) ≫ r := hfstcalc (remaining i)
        _ = t ≫ G.marking i :=
            (Category.assoc _ _ _).trans (congrArg _ (hrem i))
        _ = (G.pullback t).marking i ≫ pullback.fst G.toBase t :=
            (PointedPrestableFamily.pullback_marking_fst G t i).symm
    · calc ((F.pullback t).marking (remaining i) ≫ rₜ) ≫
            pullback.snd G.toBase t
          = 𝟙 (Spec (.of K)) := hsndcalc (remaining i)
        _ = (G.pullback t).marking i ≫ pullback.snd G.toBase t :=
            (PointedPrestableFamily.pullback_marking_snd G t i).symm

/-- A forgotten-mark fibre contraction of genus-zero prestable maps satisfies the
extra-mark fibre description over every geometric base point. -/
private theorem extraMarkGeometricFiberDescription_of_isForgotten
    {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ} (hn : 1 ≤ n)
    {F : PrestableMap q n} {G : PrestableMap q (n - 1)}
    {r : F.curve.total ⟶ G.curve.total} (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    {δ : S ⟶ G.curve.total} (hδsec : δ ≫ G.curve.toBase = 𝟙 S)
    (hδmark : F.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ r = δ)
    (hrem : ∀ i : Fin (n - 1),
      F.curve.marking (Fin.cast (by omega) i.succ) ≫ r = G.curve.marking i)
    (hmap : r ≫ G.map = F.map)
    (hgenus : GenusZero F.curve.toBase)
    (hgenusG : GenusZero G.curve.toBase)
    (hfiber : IsForgottenMarkFiberContraction F G ⟨0, by omega⟩ r hbase) :
    extraMarkFiberDescription hn F G (Iso.refl _) r hbase δ hδsec := by
  rw [extraMarkFiberDescription_iff]
  refine ⟨by simp, by simpa using hmap, hδmark, hrem, ?_⟩
  intro K _ _ t
  simp only [PrestableMap.pullback_curve]
  obtain ⟨hcases, _hexc_iff, hthird⟩ :=
    (isForgottenMarkFiberContraction_iff F G ⟨0, by omega⟩ r hbase).mp hfiber K t
  rcases hcases with hiso | hexc
  · have hiso' : IsIso (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)) := hiso
    exact @extraMarkGeometricFiberDescription_pullback_of_isIso _ _ _ _ _ _ _ _ hbase _
      hδsec _ _ hδmark hrem (fun i => by simp [Fin.ext_iff]) t _ _ hiso'
      (Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _)
      (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _)
      (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
      _
  · obtain ⟨E, hEcontr, hmarkE, hcount⟩ := hexc
    obtain ⟨π, hπclosed, hpre, hsub, hisoU⟩ := hthird E hEcontr hmarkE hcount
    set x0 : Fin n := Fin.cast (by omega) (0 : Fin (n - 1 + 1)) with hx0def
    set rₜ : (F.curve.pullback t).total ⟶ (G.curve.pullback t).total :=
      pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hbase]) (by simp) with hrₜdef
    set δₜ : Spec (.of K) ⟶ (G.curve.pullback t).total :=
      pullback.lift (t ≫ δ) (𝟙 _)
        (by rw [Category.assoc, hδsec, Category.comp_id, Category.id_comp]) with hδₜdef
    have hX : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (F.pullback t).curve.total.ringCatSheaf) 1) := hgenus K t
    haveI : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
      Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.pullback t).curve.toBase
    have hEmem : E ∈ irreducibleComponents (F.pullback t).curve.total :=
      hEcontr.mem_irreducibleComponents
    have hfstcalc : ∀ j : Fin n,
        (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.curve.toBase t) =
          (t ≫ F.curve.marking j) ≫ r := by
      intro j
      have h1 : rₜ ≫ pullback.fst G.curve.toBase t =
          pullback.fst F.curve.toBase t ≫ r := by
        rw [hrₜdef]
        exact Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
      calc (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.curve.toBase t)
          = (F.curve.pullback t).marking j ≫ (pullback.fst F.curve.toBase t ≫ r) :=
            (Category.assoc _ _ _).trans (congrArg _ h1)
        _ = (t ≫ F.curve.marking j) ≫ r :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (fun f => f ≫ r)
                (PointedPrestableFamily.pullback_marking_fst F.curve t j))
    have hsndcalc : ∀ j : Fin n,
        (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.curve.toBase t) =
          𝟙 (Spec (.of K)) := by
      intro j
      have h1 : rₜ ≫ pullback.snd G.curve.toBase t =
          pullback.snd F.curve.toBase t := by
        rw [hrₜdef]
        exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
      calc (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.curve.toBase t)
          = (F.curve.pullback t).marking j ≫ pullback.snd F.curve.toBase t :=
            (Category.assoc _ _ _).trans (congrArg _ h1)
        _ = 𝟙 (Spec (.of K)) := PointedPrestableFamily.pullback_marking_snd F.curve t j
    have hmarkδ : (F.curve.pullback t).marking x0 ≫ rₜ = δₜ := by
      apply pullback.hom_ext
      · calc (((F.curve.pullback t).marking x0 ≫ rₜ) ≫ pullback.fst G.curve.toBase t)
            = (t ≫ F.curve.marking x0) ≫ r := hfstcalc x0
          _ = t ≫ δ := (Category.assoc _ _ _).trans (congrArg _ hδmark)
          _ = δₜ ≫ pullback.fst G.curve.toBase t := (pullback.lift_fst _ _ _).symm
      · calc (((F.curve.pullback t).marking x0 ≫ rₜ) ≫ pullback.snd G.curve.toBase t)
            = 𝟙 (Spec (.of K)) := hsndcalc x0
          _ = δₜ ≫ pullback.snd G.curve.toBase t := (pullback.lift_snd _ _ _).symm
    have hmarkrem : ∀ i : Fin (n - 1),
        (F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ =
          (G.curve.pullback t).marking i := by
      intro i
      apply pullback.hom_ext
      · calc (((F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ) ≫
              pullback.fst G.curve.toBase t)
            = (t ≫ F.curve.marking (Fin.cast (by omega) i.succ)) ≫ r := hfstcalc _
          _ = t ≫ G.curve.marking i :=
              (Category.assoc _ _ _).trans (congrArg _ (hrem i))
          _ = (G.curve.pullback t).marking i ≫ pullback.fst G.curve.toBase t :=
              (PointedPrestableFamily.pullback_marking_fst G.curve t i).symm
      · calc (((F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ) ≫
              pullback.snd G.curve.toBase t)
            = 𝟙 (Spec (.of K)) := hsndcalc _
          _ = (G.curve.pullback t).marking i ≫ pullback.snd G.curve.toBase t :=
              (PointedPrestableFamily.pullback_marking_snd G.curve t i).symm
    have hpre' : rₜ ⁻¹' {π} = E := hpre
    have hx0mem : (F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K) ∈ E :=
      Set.singleton_subset_iff.mp hmarkE
    have hδpt : δₜ (IsLocalRing.closedPoint K) = π := by
      have h1 : (F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K) ∈
          rₜ ⁻¹' {π} := by
        rw [hpre']
        exact hx0mem
      have h2 := Scheme.Hom.comp_apply ((F.curve.pullback t).marking x0) rₜ
        (IsLocalRing.closedPoint K)
      rw [hmarkδ] at h2
      rw [h2]
      exact Set.mem_singleton_iff.mp h1
    have hcompIso : ∃ u : (F.pullback t).curve.total.irreducibleComponent E hEmem ≅
        projectiveLine K,
        u.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
          (F.pullback t).curve.total.irreducibleComponentι E hEmem ≫
            (F.pullback t).curve.toBase := by
      let Z := (F.pullback t).curve.total.irreducibleComponent E hEmem
      let e := (F.pullback t).curve.total.irreducibleComponentι E hEmem
      letI : Z.Over (Spec (.of K)) := ⟨e ≫ (F.pullback t).curve.toBase⟩
      haveI hsm : Smooth (e ≫ (F.pullback t).curve.toBase) :=
        smooth_irreducibleComponent_of_prestable_genusZero K
          (F.pullback t).curve.toBase hX hEmem
      haveI : Smooth (Z ↘ Spec (.of K)) :=
        inferInstanceAs (Smooth (e ≫ (F.pullback t).curve.toBase))
      obtain ⟨_νmod, hCcurve, _⟩ :=
        HodgeAtoms.component_generic_normalization_is_modification K
          (F.pullback t).curve.toBase hEmem
      haveI : Scheme.IsCurveOver (X := Z) K := hCcurve
      haveI : ∀ y : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (y : Z)) :=
        fun y => TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth K y
      have hZcomp : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Z.ringCatSheaf) 1) :=
        HodgeAtoms.subsingleton_cohomology_one_irreducibleComponent_of_subsingleton
          K (F.pullback t).curve.toBase hX hEmem
      haveI hH1' : Subsingleton
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Z).obj 1) :=
        @Equiv.subsingleton _ _
          ((Scheme.Modules.cohomologyFunctor Z 1).mapIso
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit Z)).addCommGroupIsoToAddEquiv.toEquiv
          hZcomp
      obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion e
        ((F.pullback t).curve.marking ⟨0, by omega⟩) (by
          intro y hy
          obtain ⟨w, rfl⟩ := hy
          have hw : w = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          have hrangeι : Set.range e = E :=
            Stacks.AlgebraicGeometry.range_irreducibleComponentι _ _ _
          rw [hw, hrangeι]
          exact Set.singleton_subset_iff.mp hmarkE)
      have hssec : s ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
        show s ≫ e ≫ (F.pullback t).curve.toBase = 𝟙 _
        rw [← Category.assoc, hs]
        exact (F.pullback t).curve.marking_comp_toBase _
      obtain ⟨u, hu⟩ := Z.exists_iso_projectiveLine_of_genus_eq_zero_of_section (k := K)
        Module.finrank_zero_of_subsingleton hssec
      exact ⟨u, hu.comp_over⟩
    have hinterior : interior E ⊆ (F.pullback t).curve.toBase.smoothLocus := by
      have _hred : AlgebraicGeometry.IsReduced (F.pullback t).curve.total :=
        isReduced_of_prestableFamily_field K (F.pullback t).curve.toBase
      let i := (F.pullback t).curve.total.irreducibleComponentι E hEmem
      let U : (F.pullback t).curve.total.Opens := ⟨interior E, isOpen_interior⟩
      have hsurj : Surjective (pullback.snd i U.ι) := by
        refine ⟨?_⟩
        rw [← Set.range_eq_univ, Scheme.Pullback.range_snd,
          Stacks.AlgebraicGeometry.range_irreducibleComponentι]
        ext y
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hy : U.ι y ∈ (U : Set (F.pullback t).curve.total) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact interior_subset (show U.ι y ∈ interior E from hy)
      have _hiso : IsIso (pullback.snd i U.ι) := isIso_of_isClosedImmersion_of_surjective _
      have hsm : Smooth (i ≫ (F.pullback t).curve.toBase) :=
        smooth_irreducibleComponent_of_prestable_genusZero K
          (F.pullback t).curve.toBase hX hEmem
      have hU : Smooth (U.ι ≫ (F.pullback t).curve.toBase) := by
        have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
          rw [pullback.condition, IsIso.inv_hom_id_assoc]
        rw [h, Category.assoc, Category.assoc]
        infer_instance
      have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus
        (F.pullback t).curve.toBase U).mp hU
      intro x hx
      exact hle hx
    have hnotatt_interior : ∀ {z : (F.pullback t).curve.total}, z ∈ E →
        z ∉ E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 →
        z ∈ interior E := by
      intro z hzE hzatt
      haveI : Finite {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E} := by
        have hfin : (irreducibleComponents (F.pullback t).curve.total).Finite :=
          TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
        have hfin' : {Z : Set (F.pullback t).curve.total |
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}.Finite :=
          hfin.subset (fun Z hZ => hZ.1)
        haveI := hfin'.fintype
        infer_instance
      have hclosed : IsClosed (⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) :=
        isClosed_iUnion_of_finite (fun Z => isClosed_of_mem_irreducibleComponents Z.1 Z.2.1)
      have hUsub : (⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1)ᶜ ⊆ E := by
        intro w hw
        by_contra hwE
        have hcompmem : irreducibleComponent w ∈
            irreducibleComponents (F.pullback t).curve.total :=
          irreducibleComponent_mem_irreducibleComponents w
        have hne : irreducibleComponent w ≠ E :=
          fun h => hwE (h ▸ mem_irreducibleComponent (x := w))
        exact hw (Set.mem_iUnion.mpr
          ⟨⟨irreducibleComponent w, hcompmem, hne⟩, mem_irreducibleComponent (x := w)⟩)
      exact interior_maximal hUsub hclosed.isOpen_compl (by
        rw [Set.mem_compl_iff]
        intro hzU
        exact hzatt ⟨hzE, hzU⟩)
    have hattach_eq : E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 =
        {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzE, hzU⟩ := hz
        obtain ⟨Z, hzZ⟩ := Set.mem_iUnion.mp hzU
        refine ⟨hzE, ?_⟩
        intro hzsm
        have hreg : IsRegularLocalRing ((F.pullback t).curve.total.presheaf.stalk z) :=
          AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus _ hzsm
        obtain ⟨p, q, hpq⟩ :=
          Stacks.AlgebraicGeometry.exists_ne_mem_minimalPrimes_stalk_of_irreducibleComponents
            (F.pullback t).curve.total z hEmem Z.2.1 (fun h => Z.2.2 h.symm) hzE hzZ
        haveI := hreg
        haveI : IsDomain ((F.pullback t).curve.total.presheaf.stalk z) := inferInstance
        have hp0 : (p.1 : Ideal _) = ⊥ :=
          le_antisymm (p.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
        have hq0 : (q.1 : Ideal _) = ⊥ :=
          le_antisymm (q.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
        exact hpq (Subtype.ext (hp0.trans hq0.symm))
      · intro hz
        obtain ⟨hzE, hzsm⟩ := hz
        by_contra hzatt
        exact hzsm (hinterior (hnotatt_interior hzE hzatt))
    have hν := component_fromNormalization_injective_range K
      (F.pullback t).curve.toBase hX hEmem
    set ν := ((F.pullback t).curve.total.fromSpecResidueField
      hEmem.1.genericPoint).fromNormalization with hνdef
    have hScount : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard = 3 := by
      have hseq : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
            ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} =
          ν '' {y | ν y ∉ (F.pullback t).curve.toBase.smoothLocus ∨
            ∃ i, ν y ∈ Set.range ((F.pullback t).curve.marking i)} := by
        ext z
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_sep_iff]
        constructor
        · rintro ⟨hzE, hz⟩
          obtain ⟨y, hy⟩ : ∃ y, ν y = z := by
            have hzrange : z ∈ Set.range ν := by
              rw [hν.2]
              exact hzE
            exact hzrange
          exact ⟨y, by rw [hy]; exact hz, hy⟩
        · rintro ⟨y, hy, rfl⟩
          have hmem : ν y ∈ Set.range ν := ⟨y, rfl⟩
          rw [hν.2] at hmem
          exact ⟨hmem, hy⟩
      rw [hseq, Set.ncard_image_of_injective _ hν.1]
      exact hcount
    have hmarksE : ∀ j : Fin (n - 1),
        (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E ↔
          π = (G.curve.pullback t).marking j (IsLocalRing.closedPoint K) := by
      intro j
      have h2 := Scheme.Hom.comp_apply
        ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)) rₜ
        (IsLocalRing.closedPoint K)
      rw [hmarkrem j] at h2
      constructor
      · intro hj
        have h3 : rₜ ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K)) = π := by
          have h4 : (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ rₜ ⁻¹' {π} := by
            rw [hpre']; exact hj
          exact Set.mem_singleton_iff.mp h4
        rw [h3] at h2
        exact h2.symm
      · intro hj
        have h3 : rₜ ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K)) = π := by
          rw [← h2]; exact hj.symm
        have h4 : (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ rₜ ⁻¹' {π} :=
          Set.mem_singleton_iff.mpr h3
        rwa [hpre'] at h4
    have hSdecomp : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
          ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} =
        (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) ∪
          {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} := by
      ext z
      constructor
      · rintro ⟨hzE, hz | hz⟩
        · exact Or.inl (by rw [hattach_eq]; exact ⟨hzE, hz⟩)
        · exact Or.inr ⟨hzE, hz⟩
      · rintro (hz | ⟨hzE, hz⟩)
        · have hz' : z ∈ {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
            rw [← hattach_eq]; exact hz
          exact ⟨hz'.1, Or.inl hz'.2⟩
        · exact ⟨hzE, Or.inr hz⟩
    have hdisj : Disjoint
        (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1)
        {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} := by
      rw [Set.disjoint_left]
      rintro z hzattach ⟨_hzE, i, hi⟩
      have hns : z ∉ (F.pullback t).curve.toBase.smoothLocus := by
        have hz' : z ∈ {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
          rw [← hattach_eq]; exact hzattach
        exact hz'.2
      obtain ⟨w, rfl⟩ := hi
      exact hns ((F.curve.pullback t).range_marking_subset_smoothLocus i ⟨w, rfl⟩)
    have hmarkset : {z ∈ E | ∃ i, z ∈ Set.range ((F.curve.pullback t).marking i)} =
        insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
          ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
            {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ E}) := by
      ext z
      simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hzE, i, w, rfl⟩
        have hw : w = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        rw [hw] at hzE ⊢
        by_cases hi : i = x0
        · subst hi
          exact Or.inl rfl
        · have hiv : i.val ≠ 0 := by
            intro hv
            apply hi
            exact Fin.ext hv
          obtain ⟨j, rfl⟩ : ∃ j : Fin (n - 1), Fin.cast (by omega) j.succ = i := by
            refine ⟨⟨i.val - 1, by have h2 := i.2; omega⟩, ?_⟩
            apply Fin.ext
            simp only [Fin.val_cast, Fin.val_succ]
            omega
          exact Or.inr ⟨j, hzE, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨hx0mem, x0, IsLocalRing.closedPoint K, rfl⟩
        · exact ⟨hj, _, IsLocalRing.closedPoint K, rfl⟩
    have hinjmark : Function.Injective
        (fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) := by
      intro a b hab
      by_contra hne
      have hidx : Fin.cast (show n - 1 + 1 = n by omega) a.succ ≠ Fin.cast (show n - 1 + 1 = n by omega) b.succ := by
        intro h
        apply hne
        have hv := congrArg Fin.val h
        exact Fin.ext (Nat.add_right_cancel hv)
      exact (F.curve.pullback t).marking_apply_ne hidx _ hab
    have hfinS : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.Finite :=
      Set.finite_of_ncard_pos (by omega)
    have hcountAttach : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
        (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
          ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
            {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ E})).ncard = 3 := by
      have hfin1 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).Finite := by
        rw [hattach_eq]
        exact hfinS.subset (fun z hz => ⟨hz.1, Or.inl hz.2⟩)
      have hfin2 : (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
          ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
            {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ E})).Finite := by
        rw [← hmarkset]
        exact hfinS.subset (fun z hz => ⟨hz.1, Or.inr hz.2⟩)
      have hfin2' : {z ∈ E | ∃ i, z ∈ Set.range ((F.curve.pullback t).marking i)}.Finite := by
        rw [hmarkset]
        exact hfin2
      calc (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
              Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
            (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
              ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
                (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
                {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
                  (IsLocalRing.closedPoint K) ∈ E})).ncard
          = (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
              Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
            {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard :=
            congrArg (fun s => (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
              Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
              s.ncard) hmarkset.symm
        _ = ((E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
              Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) ∪
              {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}).ncard :=
            (Set.ncard_union_eq hdisj hfin1 hfin2').symm
        _ = {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
              ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard := by
            rw [← hSdecomp]
        _ = 3 := hScount
    have hmarkncard : (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
          ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
            {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ E})).ncard =
        1 + {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K) ∈ E}.ncard := by
      have hx0not : (F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K) ∉
          (fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
            {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
              (IsLocalRing.closedPoint K) ∈ E} := by
        rintro ⟨j, _hj, hj⟩
        have hidx : Fin.cast (by omega) j.succ ≠ x0 := by
          rw [hx0def]
          simp [Fin.ext_iff]
        exact (F.curve.pullback t).marking_apply_ne hidx _ hj
      have hfinimg : ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E}).Finite :=
        (Set.toFinite _).image _
      rw [Set.ncard_insert_of_notMem hx0not hfinimg,
        Set.ncard_image_of_injective _ hinjmark, add_comm]
    have hEmem' : E ∈ irreducibleComponents (F.curve.pullback t).total := hEmem
    haveI : AlgebraicGeometry.IsNoetherian (F.curve.pullback t).total :=
      Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.curve.pullback t).toBase
    have hextra_eq : (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫ rₜ =
        (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
          (F.curve.pullback t).toBase ≫ δₜ := by
      have hδsecₜ : δₜ ≫ (G.curve.pullback t).toBase = 𝟙 (Spec (.of K)) := by
        calc δₜ ≫ (G.curve.pullback t).toBase
            = δₜ ≫ pullback.snd G.curve.toBase t := by
              rw [PointedPrestableFamily.pullback_toBase]
          _ = 𝟙 (Spec (.of K)) := pullback.lift_snd _ _ _
      have hδclosed : IsClosedImmersion δₜ :=
        Stacks.AlgebraicGeometry.isClosedImmersion_section _ _ hδsecₜ
      haveI : IsReduced ((F.curve.pullback t).total.irreducibleComponent E hEmem') := by
        haveI hsm : Smooth ((F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
            (F.curve.pullback t).toBase) :=
          smooth_irreducibleComponent_of_prestable_genusZero K
            (F.curve.pullback t).toBase hX hEmem'
        exact Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field K
          ((F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
            (F.curve.pullback t).toBase)
      obtain ⟨φ, hφ⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion δₜ
        ((F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫ rₜ) (by
          intro y hy
          obtain ⟨z, rfl⟩ := hy
          rw [Scheme.Hom.comp_apply]
          have hzE : (F.curve.pullback t).total.irreducibleComponentι E hEmem' z ∈ E := by
            have hr : Set.range
                ((F.curve.pullback t).total.irreducibleComponentι E hEmem') = E :=
              Stacks.AlgebraicGeometry.range_irreducibleComponentι _ _ _
            have hmem : (F.curve.pullback t).total.irreducibleComponentι E hEmem' z ∈
                Set.range ((F.curve.pullback t).total.irreducibleComponentι E hEmem') :=
              ⟨z, rfl⟩
            rwa [hr] at hmem
          have h1 : (F.curve.pullback t).total.irreducibleComponentι E hEmem' z ∈
              rₜ ⁻¹' {π} := by
            rw [hpre']; exact hzE
          have h2 : rₜ ((F.curve.pullback t).total.irreducibleComponentι E hEmem' z) = π :=
            Set.mem_singleton_iff.mp h1
          rw [h2]
          exact ⟨IsLocalRing.closedPoint K, hδpt⟩)
      have hrbaseₜ : rₜ ≫ (G.curve.pullback t).toBase = (F.curve.pullback t).toBase := by
        rw [PointedPrestableFamily.pullback_toBase, PointedPrestableFamily.pullback_toBase,
          hrₜdef]
        exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
      have hφeq : φ = (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
          (F.curve.pullback t).toBase := by
        calc φ = (φ ≫ δₜ) ≫ (G.curve.pullback t).toBase := by
              rw [Category.assoc, hδsecₜ, Category.comp_id]
          _ = ((F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫ rₜ) ≫
              (G.curve.pullback t).toBase := by rw [hφ]
          _ = (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
              (F.curve.pullback t).toBase := by
              rw [Category.assoc, hrbaseₜ]
      calc (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫ rₜ
          = φ ≫ δₜ := hφ.symm
        _ = (F.curve.pullback t).total.irreducibleComponentι E hEmem' ≫
            (F.curve.pullback t).toBase ≫ δₜ := by rw [hφeq, Category.assoc]
    have hcontra : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 2 →
        π ∈ (G.curve.pullback t).toBase.smoothLocus → False :=
      not_mem_smoothLocus_of_contraction_two_attachments hn hbase hgenus hgenusG hfiber K t
        hEcontr hmarkE hcount hπclosed hpre' hsub hisoU
    have hattach : π ∉ (G.curve.pullback t).toBase.smoothLocus →
        ∃ (q₀ q₁ : (F.curve.pullback t).total), q₀ ≠ q₁ ∧
          (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) = {q₀, q₁} ∧
          q₀ ∉ (F.curve.pullback t).toBase.smoothLocus ∧
          q₁ ∉ (F.curve.pullback t).toBase.smoothLocus := fun hpns =>
      attachments_eq_two_of_contraction_nonsmooth hn hbase hgenus hgenusG hfiber K t
        hEcontr hmarkE hcount hπclosed hpre' hsub hisoU hpns hrem
    refine ⟨?_, ?_⟩
    · intro _k _p hsm
      exfalso
      have hπsm : π ∈ (G.curve.pullback t).toBase.smoothLocus := by
        have h1 : δₜ (IsLocalRing.closedPoint K) ∈
            (G.curve.pullback t).toBase.smoothLocus := hsm.1
        rwa [hδpt] at h1
      have hpπ : _p = π := hδpt
      have hempty : {j : Fin (n - 1) | (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K) ∈ E} = ∅ := by
        ext j
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hj
        have hjπ : π = (G.curve.pullback t).marking j (IsLocalRing.closedPoint K) :=
          (hmarksE j).mp hj
        exact hsm.2 ⟨j, hjπ.symm.trans hpπ.symm⟩
      have h2 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 2 := by
        have h3 := hcountAttach
        rw [hmarkncard, hempty] at h3
        simp at h3
        omega
      exact hcontra h2 hπsm
    · intro _k _p _hex
      have hpπ : _p = π := hδpt
      refine ⟨E, hEmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpπ]
        exact hπclosed
      · exact hcompIso
      · exact hx0mem
      · rw [hpπ]
        exact hpre'
      · have hUeq : (⟨{_p}ᶜ, by rw [hpπ]; exact hπclosed.isOpen_compl⟩ :
            (G.curve.pullback t).total.Opens) =
            ⟨{π}ᶜ, hπclosed.isOpen_compl⟩ := by
          apply TopologicalSpace.Opens.ext
          show ({_p}ᶜ : Set (G.curve.pullback t).total) = {π}ᶜ
          rw [hpπ]
        have hisoU' : IsIso (pullback.snd rₜ
            (AlgebraicGeometry.Scheme.Opens.ι ⟨{π}ᶜ, hπclosed.isOpen_compl⟩)) := hisoU
        exact hUeq.symm ▸ hisoU'
      · intro i hi
        have hip : π = (G.curve.pullback t).marking i (IsLocalRing.closedPoint K) := by
          rw [hpπ] at hi
          exact hi.symm
        refine ⟨(hmarksE i).mpr hip, ?_⟩
        have hsett : {j : Fin (n - 1) | (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K) ∈ E} = {i} := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          rw [hmarksE j]
          constructor
          · intro hj
            by_contra hji
            exact (G.curve.pullback t).marking_apply_ne hji _ (hj.symm.trans hip)
          · rintro rfl
            exact hip
        have h3 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 1 := by
          have h4 := hcountAttach
          rw [hmarkncard, hsett, Set.ncard_singleton] at h4
          omega
        exact h3
      · intro hpns
        have hpns' : π ∉ (G.curve.pullback t).toBase.smoothLocus := by
          rw [hpπ] at hpns
          exact hpns
        have hempty : {j : Fin (n - 1) | (F.curve.pullback t).marking
            (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K) ∈ E} = ∅ := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hj
          apply hpns'
          rw [(hmarksE j).mp hj]
          exact (G.curve.pullback t).range_marking_subset_smoothLocus j
            ⟨IsLocalRing.closedPoint K, rfl⟩
        have h3 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 2 := by
          have h4 := hcountAttach
          rw [hmarkncard, hempty, Set.ncard_empty] at h4
          omega
        exact h3
      · refine ⟨?_, ?_⟩
        · exact hextra_eq
        · intro hpns
          have hpns' : π ∉ (G.curve.pullback t).toBase.smoothLocus := by
            have h1 : δₜ (IsLocalRing.closedPoint K) ∉
                (G.curve.pullback t).toBase.smoothLocus := hpns
            rwa [hδpt] at h1
          exact hattach hpns'

/-- Fixed-base stabilization functors and their contraction data. -/
@[blueprint "first_mark_slice_contraction.q_slice_components"]
theorem firstMarkSliceComponents
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    ∃ (qComponents : ∀ S : B, Mn.obj ⟨op S⟩ ⥤ Mn1.obj ⟨op S⟩)
      (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶ ((qComponents S).obj η).obj.of.obj.curve.total),
      ∃ (hData : FirstMarkSliceQSliceFibers Y β n hn qComponents rContraction)
        (c : ∀ (S T : B) (a : T ⟶ S),
          ((Mn.map a.op.toLoc).toFunctor ⋙ qComponents T) ≅
            (qComponents S ⋙ (Mn1.map a.op.toLoc).toFunctor)),
        FirstMarkSliceQSliceBaseChange Y β n hn qComponents rContraction hData c := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n - 1) β
  obtain ⟨q, r, hcompat, hnatural⟩ := firstMarkSliceFunctorData Y β n hn hβn
  obtain ⟨c, hc⟩ := firstMarkSliceBaseChangeNatIso Y β n hn q r hcompat hnatural
  refine ⟨q, r, ⟨fun S η => ?_, hnatural⟩, c, ⟨fun S T a α => hc S T a α⟩⟩
  obtain ⟨hbase, hmap, hmarks, hfiber⟩ := hcompat S η
  refine ⟨hbase, hmap, hmarks, ?_⟩
  exact extraMarkGeometricFiberDescription_of_isForgotten hn hbase
    (by rw [Category.assoc, hbase, η.obj.of.obj.curve.marking_comp_toBase])
    rfl hmarks hmap η.obj.of.property ((q S).obj η).obj.of.property hfiber

end HodgeAtoms.Stack
