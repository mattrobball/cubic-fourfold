module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.model_degree_open_pullback
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_base_change
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.finite_type_model_existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.residue_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.fibre_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.OpenSubgroup
import StacksFrontier.AlgebraicGeometry.Scheme.ProjectiveLineAutomorphismFunctor
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- At a complex point, a marked map whose degree locus is everything has fibre Euler
degree equal to the Kronecker pairing of `L` with its homology class. -/
private theorem markedPoint_fiberEulerDegree_eq_pairing
    (Y : SmoothProjectiveComplexVariety) {n : ℕ}
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (L : InvertibleSheaf Y.scheme)
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op (Over.mk (𝟙 (Spec (.of ℂ)))))))
    (hξ : markedMapDegreeLocus Y.scheme Y.structureMap n (Over.mk (𝟙 (Spec (.of ℂ))))
      (inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))) ξ β = Set.univ) :
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    fiberEulerDegree ξ.of.obj.curve.toBase
        (ξ.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) L ℂ
        (𝟙 (Spec (.of ℂ))) =
      ((Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) L))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have hproper : IsProper Y.over.hom := inferInstance
  have ht2 : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation
          (f := Y.over.hom))) z w)
  have hsc : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hdim : SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.over.hom := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap
    infer_instance
  letI := hproper
  letI := ht2
  letI := hsc
  letI := hdim
  letI : AlgebraicGeometry.IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
        (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
  obtain ⟨V, hV, g, hfac⟩ := stableMapPoint_normalizedConstruction ℂ Y.over ξ
  letI : Fintype V := hV
  let ξ₀ : MarkedMapObject Y.over.hom (𝟙 (Spec (.of ℂ))) n := ξ
  have hcycle : markedMapPointImageCycle Y.over.hom ξ₀ =
      ∑ v : V, imageCycle (g v).left := by
    apply Subtype.ext
    ext y
    let f := ξ₀.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 (Spec (.of ℂ)))
    let I {X : Scheme.{0}} (m : X ⟶ Y.over.left) : Set X :=
      {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧
        Order.height x = 1 ∧ Order.height (m x) = 1}
    have hfinite (v : V) : (I (g v).left).Finite := by
      have hc : {x : (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left |
          closure {x} ∈ irreducibleComponents
            (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left}.Finite :=
        Set.Finite.preimage (fun x _ z _ h => (inseparable_iff_closure_eq.mpr h).eq)
          TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      exact hc.subset (fun x hx => hx.2.1)
    let (v : V) : Fintype (I (g v).left) := (hfinite v).fintype
    let ev : oneCycleGroup Y.over.left →+ ℤ :=
      { toFun := fun z => z.1 y
        map_zero' := by simp
        map_add' := by intro z w; simp }
    change ev (markedMapPointImageCycle Y.over.hom ξ₀) = ev (∑ v : V, imageCycle (g v).left)
    rw [map_sum]
    change (markedMapPointImageCycle Y.over.hom ξ₀).1 y = ∑ v : V, (imageCycle (g v).left).1 y
    calc
      _ = ∑ᶠ x : I f, (f.residueDegree x : ℤ) :=
        (markedMapPointImageCycle_apply Y.over.hom ξ₀ y).trans
          (finsum_set_coe_eq_finsum_mem (f := fun x => (f.residueDegree x : ℤ)) (I f)).symm
      _ =
          ∑ᶠ q : Σ v, I (g v).left, ((g q.1).left.residueDegree q.2 : ℤ) := by
        by_cases hy : Order.height y = 1
        · let J {X : Scheme.{0}} (m : X ⟶ Y.over.left) : Set X :=
            {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧ Order.height x = 1}
          have hI : @I = @J := by
            funext X m
            ext x
            exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
              fun h => ⟨h.1, h.2.1, h.2.2, h.1.symm ▸ hy⟩⟩
          rw [hI]
          obtain ⟨e, he⟩ := normalizedComponent_residueBijection ℂ Y.over ξ₀ g hfac y
          exact finsum_eq_of_bijective e e.bijective (fun x => congrArg NatCast.natCast (he x))
        · have empty {X : Scheme.{0}} (m : X ⟶ Y.over.left) : IsEmpty (I m) :=
            ⟨fun x => hy (x.property.1 ▸ x.property.2.2.2)⟩
          let := empty f
          let (v : V) := empty (g v).left
          rw [finsum_of_isEmpty, finsum_of_isEmpty]
      _ = ∑ v : V, ∑ x : I (g v).left, ((g v).left.residueDegree x : ℤ) := by
        rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
      _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        calc
          _ = ∑ᶠ x : I (g v).left, ((g v).left.residueDegree x : ℤ) :=
            (finsum_eq_sum_of_fintype _).symm
          _ = _ :=
            (finsum_set_coe_eq_finsum_mem
              (f := fun x => ((g v).left.residueDegree x : ℤ)) (I (g v).left)).trans
                (imageCycle_apply (g v).left y).symm
  have hdegree : markedMapFibreDegree Y.over.left Y.over.hom n ξ₀ = β := by
    let s : ComplexPoint (Over.mk (𝟙 (Spec (.of ℂ)))) := 𝟙 _
    have hmem : s.underlying ∈ markedMapDegreeLocus Y.scheme Y.structureMap n
        (Over.mk (𝟙 (Spec (.of ℂ)))) inferInstance ξ β := by
      rw [hξ]
      exact Set.mem_univ _
    obtain ⟨Z, _, hs, hZ⟩ :=
      (mem_markedMapDegreeLocus_iff Y.scheme Y.structureMap n _ _ ξ β _).mp hmem
    have hid := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n).mapId
      (.mk (Opposite.op (Over.mk (𝟙 (Spec (.of ℂ)))))))).app ξ
    exact (markedMapFibreDegree_eq_of_iso Y.scheme Y.structureMap n hid).symm.trans (hZ s hs)
  have hhom : stableMapHomologyClass Y.over V (fun v => Point.continuousMap (g v)) = β :=
    (normalizedComponents_fibreDegree Y.over ξ₀ g hfac).trans hdegree
  have hpoint := markedMapPoint_fiberEulerDegree_eq_oneCyclePairing Y.over ξ L
  refine hpoint.trans ?_
  rw [hcycle, ← hhom]
  exact homologicalClassCompatibility Y.over (TopologicalSpace.dim Y.scheme) V g L

/-- Pulling a marked map back along a morphism of bases, and then replacing it by an
isomorphic marked map, does not change the fibre Euler degree over the composite point. -/
private theorem fiberEulerDegree_pullback_obj_of_iso {S Yt : Scheme.{0}} (sY : Yt ⟶ S) {n : ℕ}
    {A B : Over S} (a : B ⟶ A)
    (X : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op A)))
    (X' : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op B)))
    (e : ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj X ≅ X')
    (H : InvertibleSheaf Yt) (K : Type) [Field K] (s : Spec (.of K) ⟶ B.left) :
    fiberEulerDegree X'.of.obj.curve.toBase (X'.of.obj.map ≫ pullback.fst sY B.hom) H K s =
      fiberEulerDegree X.of.obj.curve.toBase (X.of.obj.map ≫ pullback.fst sY A.hom) H K
        (s ≫ a.left) := by
  classical
  set Xp := ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj X with hXp
  have hcurve : Xp.of.obj.curve.toBase = pullback.snd X.of.obj.curve.toBase a.left := by
    show ((markedMapPull sY n a).obj X).of.obj.curve.toBase = _
    rfl
  have hmap : Xp.of.obj.map ≫ pullback.fst sY B.hom =
      pullback.fst X.of.obj.curve.toBase a.left ≫ X.of.obj.map ≫ pullback.fst sY A.hom := by
    show ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom = _
    exact MarkedMapPrestack.pull_map_fst a X
  let α : Xp.of.obj.curve.total ⟶ X'.of.obj.curve.total := e.hom.iso.hom.hom.curve.hom
  have hαiso : IsIso α := by
    refine ⟨⟨e.hom.iso.inv.hom.curve.hom, ?_, ?_⟩⟩
    · have h := congrArg (fun φ : Xp.of ⟶ Xp.of => φ.hom.curve.hom)
        (Iso.hom_inv_id e.hom.iso)
      simp only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
        PointedPrestableFamily.id_hom] at h
      exact h
    · have h := congrArg (fun φ : X'.of ⟶ X'.of => φ.hom.curve.hom)
        (Iso.inv_hom_id e.hom.iso)
      simp only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
        PointedPrestableFamily.id_hom] at h
      exact h
  haveI : IsIso α := hαiso
  have hp : α ≫ X'.of.obj.curve.toBase = Xp.of.obj.curve.toBase :=
    e.hom.iso.hom.hom.curve.hom_comp_toBase
  have ht : α ≫ (X'.of.obj.map ≫ pullback.fst sY B.hom) =
      Xp.of.obj.map ≫ pullback.fst sY B.hom := by
    rw [← Category.assoc, e.hom.iso.hom.hom.hom_comp_map]
  have hiso : fiberEulerDegree Xp.of.obj.curve.toBase
        (Xp.of.obj.map ≫ pullback.fst sY B.hom) H K s =
      fiberEulerDegree X'.of.obj.curve.toBase
        (X'.of.obj.map ≫ pullback.fst sY B.hom) H K s := by
    let β := pullback.map Xp.of.obj.curve.toBase s X'.of.obj.curve.toBase s α
      (𝟙 (Spec (.of K))) (𝟙 B.left) (by simpa using hp.symm) (by simp)
    haveI : IsIso β := by infer_instance
    letI : (pullback Xp.of.obj.curve.toBase s).Over (Spec (.of K)) :=
      ⟨pullback.snd Xp.of.obj.curve.toBase s⟩
    letI : (pullback X'.of.obj.curve.toBase s).Over (Spec (.of K)) :=
      ⟨pullback.snd X'.of.obj.curve.toBase s⟩
    have hβfst : β ≫ pullback.fst X'.of.obj.curve.toBase s =
        pullback.fst Xp.of.obj.curve.toBase s ≫ α :=
      pullback.lift_fst _ _ _
    have hβsnd : β ≫ pullback.snd X'.of.obj.curve.toBase s =
        pullback.snd Xp.of.obj.curve.toBase s :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    haveI : β.IsOver (Spec (.of K)) := ⟨hβsnd⟩
    have key : pullback.fst Xp.of.obj.curve.toBase s ≫
          (Xp.of.obj.map ≫ pullback.fst sY B.hom) =
        β ≫ (pullback.fst X'.of.obj.curve.toBase s ≫
          (X'.of.obj.map ≫ pullback.fst sY B.hom)) := by
      calc pullback.fst Xp.of.obj.curve.toBase s ≫ (Xp.of.obj.map ≫ pullback.fst sY B.hom)
          = (pullback.fst Xp.of.obj.curve.toBase s ≫ α) ≫
            (X'.of.obj.map ≫ pullback.fst sY B.hom) := by
            rw [← ht, Category.assoc]
        _ = β ≫ (pullback.fst X'.of.obj.curve.toBase s ≫
            (X'.of.obj.map ≫ pullback.fst sY B.hom)) := by
            rw [← hβfst, Category.assoc]
    show ((InvertibleSheaf.pullback (pullback.fst Xp.of.obj.curve.toBase s ≫
        (Xp.of.obj.map ≫ pullback.fst sY B.hom))).obj H).eulerDegree K =
      ((InvertibleSheaf.pullback (pullback.fst X'.of.obj.curve.toBase s ≫
        (X'.of.obj.map ≫ pullback.fst sY B.hom))).obj H).eulerDegree K
    rw [key]
    simp only [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.pullback_obj_obj]
    rw [Scheme.Modules.eulerCharBelow_congr K
      ((Scheme.Modules.pullbackComp β
        (pullback.fst X'.of.obj.curve.toBase s ≫
          (X'.of.obj.map ≫ pullback.fst sY B.hom))).symm.app H.obj) 2, Functor.comp_obj]
    simp only [Scheme.Hom.eulerCharBelow_pullback_of_isIso]
    rw [← Scheme.Modules.eulerCharBelow_congr K
      (InvertibleSheaf.pullbackTrivialObjIso β) 2]
    simp only [Scheme.Hom.eulerCharBelow_pullback_of_isIso]
  rw [← hiso, hcurve, hmap, ← Category.assoc]
  exact fiberEulerDegree_pullback X.of.obj.curve.toBase
    (X.of.obj.map ≫ pullback.fst sY A.hom) H K a.left s

/-- Every stable map of homology class `β` has numerical degree `⟨c₁(H), β⟩` on all geometric fibres. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical"]
theorem homologicalDegreeComponent_numerical (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left],
      let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
      letI := ComplexPoint.secondCountableTopology Y.over
      let Ttop := TopCat.of (ComplexPoint Y.over)
      let d := ((Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
      let numerical := stableMapPolarizationDegreeProperty Y.over H n d
      letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
      let Num := numerical.fullsubcategory
      letI := stableMapObjectProperty_isClosed Y.structureMap n
      (∀ (S : CSch) (x : K.obj ⟨op S⟩), numerical.prop ⟨op S⟩ ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩) := by
  intro F degree stable both K N j _ H Ttop d numerical Num
  intro S x Kf _ _ s
  classical
  have hdeg : degree.prop ⟨op S⟩ x.obj :=
    (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).1
  letI : Algebra ℂ Kf := (Stacks.AlgebraicGeometry.ringHomOfSpec (s ≫ S.hom)).toAlgebra
  let SK : CSch := Over.mk (Spec.map (CommRingCat.ofHom
    (Stacks.AlgebraicGeometry.ringHomOfSpec (s ≫ S.hom))))
  have hSK : SK.hom = s ≫ S.hom :=
    Stacks.AlgebraicGeometry.Spec_map_ringHomOfSpec (s ≫ S.hom)
  let gK : SK ⟶ S := Over.homMk s hSK.symm
  let ξK := (F.map gK.op.toLoc).toFunctor.obj x.obj
  haveI : degree.IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β).choose
  have hdegK : degree.prop ⟨op SK⟩ ξK := degree.map_obj hdeg gK.op.toLoc
  have hopenK : markedMapDescendedDegreeOpen Y.structureMap n SK ξK β = ⊤ := hdegK
  letI : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  letI : ConnectedSpace Y.scheme := inferInstance
  letI : Smooth Y.structureMap := Y.smooth
  letI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨m⟩ := exists_finite_type_model ℂ Y.scheme Y.structureMap n Kf ξK
  let m' : FiniteTypeModelData Y.structureMap n SK
      (((markedMapSlicePseudofunctor Y.structureMap n).map (𝟙 SK).op.toLoc).toFunctor.obj ξK) :=
    { T := m.T
      finiteType := m.finiteType
      eta := m.eta
      phi := m.phi
      theta := m.theta ≪≫
        ((Cat.Hom.toNatIso (F.mapId (LocallyDiscrete.mk (op SK)))).app ξK).symm }
  letI : LocallyOfFiniteType m.T.hom := m.finiteType.1
  letI : QuasiCompact m.T.hom := m.finiteType.2
  have hmodel := modelDegreeOpen_pullback Y.scheme Y.structureMap n SK ξK β SK (𝟙 SK) m'
  have hpt : m.phi.left (IsLocalRing.closedPoint Kf) ∈
      finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β := by
    have hmem : IsLocalRing.closedPoint Kf ∈
        m'.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m'.T m'.eta β := by
      rw [hmodel, hopenK]
      trivial
    exact hmem
  obtain ⟨δ, hδloc, hδ⟩ := fiberEulerDegree_locallyConstant m.eta.of.obj.curve
    (m.eta.of.obj.map ≫ pullback.fst Y.structureMap m.T.hom) H
  have hδpt : δ (m.phi.left (IsLocalRing.closedPoint Kf)) = d := by
    by_contra hne
    let W : m.T.left.Opens :=
      finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β ⊓
        ⟨δ ⁻¹' {d}ᶜ, hδloc {d}ᶜ⟩
    have hW : (W : Set m.T.left).Nonempty :=
      ⟨m.phi.left (IsLocalRing.closedPoint Kf), ⟨hpt, hne⟩⟩
    obtain ⟨c, hc⟩ := Stacks.Groupoids.exists_comp_mem_of_nonempty (k := ℂ) W hW
    obtain ⟨hcdeg, hcδ⟩ := hc
    let ηc := (F.map c.op.toLoc).toFunctor.obj m.eta
    have hηc : markedMapDegreeLocus Y.scheme Y.structureMap n (Over.mk (𝟙 (Spec (.of ℂ))))
        (inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))) ηc β = Set.univ := by
      letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
        inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
      letI : QuasiCompact (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
        inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
      rw [← coe_finiteTypeHomologicalDegreeOpen]
      have hpb := (finiteTypeHomologicalDegreeOpen_pullback Y.scheme Y.structureMap n m.T
        (Over.mk (𝟙 (Spec (.of ℂ)))) c m.eta β).1
      rw [hpb, Set.eq_univ_iff_forall]
      intro z
      letI : Subsingleton (Over.mk (𝟙 (Spec (.of ℂ)))).left :=
        inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
      have hz : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst hz
      exact hcdeg
    have hfibc : fiberEulerDegree m.eta.of.obj.curve.toBase
        (m.eta.of.obj.map ≫ pullback.fst Y.structureMap m.T.hom) H ℂ c.left = d := by
      have hB := fiberEulerDegree_pullback_obj_of_iso Y.structureMap c m.eta ηc (Iso.refl _) H ℂ
        (𝟙 (Spec (.of ℂ)))
      rw [Category.id_comp] at hB
      rw [← hB]
      exact markedPoint_fiberEulerDegree_eq_pairing Y β H ηc hηc
    have hδc := hδ ℂ c.left (IsLocalRing.closedPoint ℂ)
    exact hcδ (hδc.symm.trans hfibc)
  have hB1 := fiberEulerDegree_pullback_obj_of_iso Y.structureMap gK x.obj ξK (Iso.refl _) H Kf
    (𝟙 (Spec (.of Kf)))
  rw [Category.id_comp] at hB1
  have hB2 := fiberEulerDegree_pullback_obj_of_iso Y.structureMap m.phi m.eta ξK m.theta H Kf
    (𝟙 (Spec (.of Kf)))
  rw [Category.id_comp] at hB2
  have hδpt' := hδ Kf m.phi.left (IsLocalRing.closedPoint Kf)
  have hgoal : fiberEulerDegree x.obj.of.obj.curve.toBase
      (x.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom) H Kf gK.left = d := by
    rw [← hB1, hB2, hδpt']
    exact hδpt
  exact hgoal

end HodgeAtoms.HilbertGraph
