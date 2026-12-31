module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.genus_zero_globally_generated_acyclic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- For a globally generated bundle on the target, the dimension of sections of its
pullback to a genus-zero geometric fibre is the rank plus the first Chern pairing. -/
theorem stableMap_fibre_finrank_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank Y.scheme r)
    (hgen : ∃ s : SheafOfModules.GeneratingSections (R := Y.scheme.ringCatSheaf) E.obj.obj,
      s.IsFiniteType)
    (K : Type) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (hdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      @ComplexPoint.secondCountableTopology Y.over _ _
        (SmoothOfRelativeDimension.smooth hd.choose Y.over.hom)
    let X := TopCat.of (ComplexPoint Y.over)
    let c := algebraicVectorBundleFirstChernClass Y.over hd.choose r E
    letI : ξ.of.obj.curve.total.Over (Spec (.of K)) := ⟨ξ.of.obj.curve.toBase⟩
    (Module.finrank K (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback
        (ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom)).obj E.obj.obj) 0) : ℤ) =
      r + (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β) := by
  classical
  dsimp only
  let C : Scheme.{0} := ξ.of.obj.curve.total
  let π : C ⟶ Spec (.of K) := ξ.of.obj.curve.toBase
  let f : C ⟶ Y.scheme := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  let : C.Over (Spec (.of K)) := ⟨π⟩
  let D : Scheme.{0} := pullback π (𝟙 (Spec (.of K)))
  let : D.Over (Spec (.of K)) := ⟨pullback.snd π (𝟙 (Spec (.of K)))⟩
  have : IsProper (D ↘ Spec (.of K)) :=
    show IsProper (pullback.snd π (𝟙 (Spec (.of K)))) from inferInstance
  have hnodalD :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      π K (𝟙 (Spec (.of K)))
  have hpureD : TauCeti.IsPureDimensional 1 D := TauCeti.isPureDimensional_iff.mpr hnodalD.2.1
  have hSub1D : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit D.ringCatSheaf) 1) :=
    ξ.of.property.cohomology_fiber K (𝟙 (Spec (.of K)))
  have : IsIso (pullback.fst π (𝟙 (Spec (.of K)))) := inferInstance
  have : (pullback.fst π (𝟙 (Spec (.of K)))).IsOver (Spec (.of K)) :=
    ⟨by
      change pullback.fst π (𝟙 (Spec (.of K))) ≫ π = pullback.snd π (𝟙 (Spec (.of K)))
      simpa using pullback.condition (f := π) (g := 𝟙 (Spec (.of K)))⟩
  let l : D ⟶ C := pullback.fst π (𝟙 (Spec (.of K)))
  have hdimD := HodgeAtoms.pure_dimension_one_bound D hpureD
  have hvan : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (l ≫ f)).obj E.obj.obj) 1) :=
    (HodgeAtoms.genus_zero_globally_generated_acyclic (D ↘ Spec (.of K)) hdimD hSub1D).2
      (l ≫ f) E.obj.obj inferInstance hgen 1 le_rfl
  let M : C.Modules := (Scheme.Modules.pullback f).obj E.obj.obj
  have hzero : Module.finrank K (Scheme.Modules.Cohomology M 1) = 0 := by
    have e : (Scheme.Modules.pullback l).obj M ≅
        (Scheme.Modules.pullback (l ≫ f)).obj E.obj.obj :=
      (Scheme.Modules.pullbackComp l f).app E.obj.obj
    exact (Scheme.Hom.finrank_cohomology_pullback_of_isIso l K M 1).symm.trans
      ((Scheme.Modules.finrank_cohomology_congr K e 1).trans Module.finrank_zero_of_subsingleton)
  refine Eq.trans ?_ (stableMap_fibre_eulerChar_eq Y n β r E K g ξ hdeg)
  change (Module.finrank K (Scheme.Modules.Cohomology M 0) : ℤ) =
    Scheme.Modules.eulerCharBelow K C M 2
  rw [Scheme.Modules.eulerCharBelow_two, hzero, Nat.cast_zero, sub_zero]

end HodgeAtoms.Stack
