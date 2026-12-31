module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.bundle_atlas
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_lines.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_polarization
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.rank
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_tensor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_power
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_directImage
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_directSum

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.HilbertGraph
open scoped MonObj Bicategory
namespace HodgeAtoms
local notation "Base" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The full substack of stable maps of a fixed homology class is cut out on every stable family by an affine immersion through which every classifying map factors uniquely. -/
theorem frameHomologyFactor (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Over Base) (u : MarkedMapObject Y.structureMap S.hom n) (hu : PrestableMap.IsStableMap u.of.obj) :
    let P := degreeStableMapProperty Y n β
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ (U : Over Base) (m : U ⟶ S), IsAffineHom m.left ∧
      P.prop ⟨op U⟩ ((markedMapPull Y.structureMap n m).obj u) ∧
      ∀ (V : Over Base) (x : P.fullsubcategory.obj ⟨op V⟩) (p : V ⟶ S),
        ((markedMapPull Y.structureMap n p).obj u ⟶ x.obj) → ∃! l : V ⟶ U, l ≫ m = p := by
  intro P
  let _ := degreeStableMapProperty_isClosed Y n β
  let U := markedMapDescendedDegreeOpen Y.structureMap n S u β
  let m : Over.mk (U.ι ≫ S.hom) ⟶ S := Over.homMk U.ι
  obtain ⟨res,_,_,_,bc,_⟩ := (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.2 S u
  have : IsClosedImmersion m.left := (res β).2.1
  refine ⟨_,m,inferInstance,degreeStableMapProperty_intro (Y := Y) (β := β) (n := n) (res β).2.2 ?_,?_⟩
  · let _ := stableMapObjectProperty_isClosed Y.structureMap n
    exact (((stableMapObjectProperty Y.structureMap n).fullsubcategory.map
      m.op.toLoc).toFunctor.obj ⟨u,hu⟩).property
  · intro V x p f
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    have hdeg : degree.IsClosedUnderIsomorphisms :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β).choose_spec.1
    have : (degree.prop ⟨op V⟩).IsClosedUnderIsomorphisms := hdeg.isClosedUnderIsomorphisms _
    let i : (markedMapPull Y.structureMap n p).obj u ≅ x.obj :=
      ⟨f,Groupoid.inv f,Groupoid.comp_inv f,Groupoid.inv_comp f⟩
    apply ((bc V p).2 β).mp
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso i.symm
      (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) x.property)

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)))

include hT in
/-- For a split torus acting on the target, the canonical polarized direct image and the graph bundle with separate embedding and regularity exponents both carry linearizations. -/
theorem frameStableBundleLifts (s r : ℕ) :
    let pol := hilbertGraphPolarizationData Y N j n d hd hH
    Nonempty (FrameModuleLift T.X (MarkedLineSystem.ofPolarization pol).directImage) ∧
      Nonempty (FrameModuleLift T.X (secondBundle pol s r)) := by
  intro pol
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  obtain ⟨k,⟨i⟩⟩ := dmOrbitRank T hT
  obtain ⟨lin⟩ := stableFramePolarizationLinearization Y T i H
  obtain ⟨cube⟩ := stableFramePolarizationLinearization Y T i
    (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H)
  obtain ⟨V⟩ := frameLiftPolarization Y N j n d hd hH (G := T.X) cube
  obtain ⟨W⟩ := frameLiftTarget (G := T.X) Y.structureMap H n lin
  obtain ⟨U⟩ := frameLiftTensor V W
  obtain ⟨D⟩ := frameLiftPower U s
  obtain ⟨A⟩ := frameLiftPower D r
  refine ⟨frameLiftDirectImage V,frameLiftSum (fun o : Option (Fin n) =>
    o.elim (((graphLineSystem pol).power s).power r).directImage
      ((graphLineSystem pol).power s).evaluation) ?_⟩
  rintro (_ | i)
  · exact frameLiftDirectImage A
  · exact frameLiftEvaluation D i

/-- On the homology class with the prescribed numerical degree, quasi-affineness for affine pullbacks trivializing the second bundle on the canonical fine scheme suffices for an equivariant frame atlas. -/
theorem frameStablePositive (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    let z := ((Ttop.singularKronecker ℤ 2
      ((cochainModelComparison ℤ Ttop 2).hom
        (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
      (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
    let pol := hilbertGraphPolarizationData Y N j n d hd hH
    letI := degreeStableMapProperty_isClosed Y n β
    let M := stableMapDMRealization Y n β
    (d : ℤ) = z →
    ∀ (D : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol) (s r : ℕ),
    (∀ (V : Over Base) (p : V ⟶ D.P), IsAffineHom p.left →
      Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf)
        (ULift.{0} (Fin (r * (s * (3 * d + n - 2 + d)) + 1 + n))) ≅
          (Scheme.Modules.pullback p.left).obj ((secondBundle pol s r).obj D.P D.u_univ)) →
      V.left.IsQuasiAffine) →
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) act.descendedAction p) := by
  intro H Ttop z pol M hz D s r quasi
  let P := degreeStableMapProperty Y n β
  let _ := degreeStableMapProperty_isClosed Y n β
  let _ : (stableMapPolarizationDegreeProperty Y.over H n d).IsClosedUnderMapObj :=
    (stableMapEffectiveDescent Y N j n (d : ℤ)).2.1.choose
  have hp : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), (stableMapObjectProperty Y.structureMap n).prop ⟨op S⟩ x.obj :=
    fun _ x => degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) x.property
  have hq : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩),
      (stableMapPolarizationDegreeProperty Y.over H n d).prop ⟨op S⟩ ⟨x.obj,hp S x⟩ := by
    rw [hz]
    exact homologicalDegreeComponent_numerical.{0} Y n β N j
  let A := TargetPresheafAction.ofModObj T Y.over
  have ha : ∀ U (g : (yonedaGrp.obj T).obj (op U)) (X : MarkedMapObject Y.structureMap U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X) := by
    intro U g X hX
    exact degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
      (torus_postcomp_preserves_degree Y T hT n β U g X
        (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hX))
      ((isStableMap_postcomp_iff X.of.obj (A.act U g).hom (A.act_snd U g)).2
        (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hX))
  obtain ⟨⟨L⟩,⟨J⟩⟩ := frameStableBundleLifts Y T hT N j n d hd hH s r
  obtain ⟨U,m,hm,hu,hf⟩ := frameHomologyFactor Y n β D.P D.u_univ D.u_univ_stable
  refine frameAtlasFromBundles (Y := Y.over) (P := P) hp hq T ha D s r L J
    (homologicalDegreeComponent_isGroupoid.{0} Y n β) (homologicalDegreeComponent_isStack.{0} Y n β)
    act.descendedAction ?_ m hu hf quasi
  rw [← degreeStableMapStrictSliceAction_eq Y T hT n β ha]
  exact act.smul_is_descent

end HodgeAtoms
