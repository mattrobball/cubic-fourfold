module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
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
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

/-- For a marked map over the complex point and an invertible sheaf `L` on the target, the
fibre Euler degree of `L` equals the Kronecker pairing of its first Chern class with the fibre
degree class of the marked map. -/
theorem markedMapFibreDegree_chern_pairing_eq_fiberEulerDegree
    (Y : SmoothProjectiveComplexVariety) {n : ℕ}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n) :
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    let γ := markedMapFibreDegree Y.scheme Y.structureMap n ξ
    fiberEulerDegree ξ.of.obj.curve.toBase
        (ξ.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) L ℂ
        (𝟙 (Spec (.of ℂ))) =
      ((Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) L))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 γ)) := by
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
  have hhom : stableMapHomologyClass Y.over V (fun v => Point.continuousMap (g v)) =
      markedMapFibreDegree Y.over.left Y.over.hom n ξ₀ :=
    normalizedComponents_fibreDegree Y.over ξ₀ g hfac
  have hdeg : markedMapFibreDegree Y.over.left Y.over.hom n ξ₀ =
      markedMapFibreDegree Y.scheme Y.structureMap n ξ := rfl
  have hhom' : stableMapHomologyClass Y.over V (fun v => Point.continuousMap (g v)) =
      markedMapFibreDegree Y.scheme Y.structureMap n ξ := hhom.trans hdeg
  have hpoint := markedMapPoint_fiberEulerDegree_eq_oneCyclePairing Y.over ξ₀ L
  refine hpoint.trans ?_
  rw [hcycle, ← hhom']
  exact homologicalClassCompatibility Y.over (TopologicalSpace.dim Y.scheme) V g L

end HodgeAtoms.HilbertGraph
