module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.kernel_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_point
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.rank_difference
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem seidelDetectionAssembly (Y F : SmoothProjectiveComplexVariety)
    (s : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over]
    (i : Fin 2 → (F.over ⟶ Y.over))
    (ht : ∀ (x : ComplexPoint F.over)
      (u : letI := degreeStableMapProperty_isClosed Y 2 s
        (degreeStableMapProperty Y 2 s).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩),
      (∀ m, (degreeEvaluationOver Y 2 s (Over.mk (𝟙 S)) m u).left =
        (Point.map (i m) x).left) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (u.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S))).obj Tan.obj) 1)) :
    let Ms := stableMapEquivariantChowStack Y T₁ hT 2 s (𝟙 T₁)
    let M := Ms.toStackOver
    let hM := Ms.isDM.1
    let hS := schemeStack_isDeligneMumford S
    let hY := schemeStack_isDeligneMumford Y.scheme
    let hD := schemeStack_isDeligneMumford F.scheme
    let y := schemeStackMap Y.structureMap
    let f := fun m => (stableMapMarkedEvaluationOver Y T₁ hT 2 s (𝟙 T₁) m).left
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hM M.toBase
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    ∀ (Ob : RelativePerfectObstructionTheory M.toBase hM hS.isAlgebraicStack),
      IsStableMapAbsoluteObstructionArrow Y 2 s (M := M) hM hS.isAlgebraicStack Ob →
      (∃ a b, Ob.HasRanks a b) →
    ∀ (G : StackOver S) (hG : IsDeligneMumford G.X)
      (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ G)
      (inc : StackOver.Hom G M)
      (hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left)
      (K : FiniteLocallyFreeSheaf F.scheme)
      (_ : (K.rank (genericPoint F.scheme) : ℤ) = gwVirtualDimension Y 2 s)
      (l : ∀ m, K.obj ⟶ (Scheme.Modules.pullback (i m).left).obj Ω)
      (V : Scheme.{0}) (t : V ⟶ S) (z : Fin 2 → (S ⟶ V)) (hz : ∀ m, z m ≫ t = 𝟙 S),
      (∀ (x : ComplexPoint F.over)
        (u : letI := degreeStableMapProperty_isClosed Y 2 s
          (degreeStableMapProperty Y 2 s).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩),
        (∀ m, (degreeEvaluationOver Y 2 s (Over.mk (𝟙 S)) m u).left = (Point.map (i m) x).left) →
        ∃ (c : V ⟶ Y.scheme) (e : V ≅ u.obj.of.obj.curve.total),
          seidelEvaluationTests Ω (fun m => (i m).left) K.obj l x.left c z ∧
          e.hom ≫ u.obj.of.obj.curve.toBase = t ∧
          (∀ m, z m ≫ e.hom = u.obj.of.obj.curve.marking m) ∧
          c = e.hom ≫ u.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S) ∧
          Mono u.obj.of.obj.map) →
    ∃ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) ∧
    HasMarkedCotangentIso hG hM f w.left inc.left (fun m => (i m).left) hi Ω K.obj l A B df := by
  intro Ms M hM hS hY hD y f A B Ω Ob hOb ranks G hG w inc hi K hK l V t z hz geo
  obtain ⟨r₁,r₀,hr⟩ := ranks
  have hpt : Nonempty (GeometricPoint M.X) := by
    let κ := F.scheme.residueField (genericPoint F.scheme)
    let g : κ ⟶ CommRingCat.of (AlgebraicClosure κ) :=
      CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))
    let : Field (AlgebraicClosure κ) := inferInstance
    let : IsAlgClosed (AlgebraicClosure κ) := inferInstance
    exact ⟨⟨AlgebraicClosure κ, (schemeStackMap
      (Spec.map g ≫ F.scheme.fromSpecResidueField (genericPoint F.scheme))).vcomp
        (w.left.vcomp inc.left)⟩⟩
  have hk := (stableMapAbsolutePOT_rankDifference Y 2 s (M := M) hM hS.isAlgebraicStack
    Ob hOb r₁ r₀ hr hpt).trans hK.symm
  have hneg := seidelDetectionPoint Y F s hT i ht Ob hOb G w inc hi
  refine (seidelKernelTests Y 2 s hT hM Ob hOb).elim fun df hd => ⟨df,hd.1,?_⟩
  refine seidelDetectionCriterion (Y := Y.scheme) F M hM G hG f w.left inc.left
    (fun m => (i m).left) hi Ω K l A Ob hr hk hneg df ?_
  intro x xx pp
  let P := schemeOverStack (Over.mk (𝟙 S))
  let a : StackOver.Hom P ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ :=
    StackOver.Hom.mk' (schemeStackMap x.left) (fun U z => by
      simp only [HodgeAtoms.schemeStackMap_def]
      exact congrArg (fun t => z.down.as ≫ t) (show x.left ≫ F.structureMap = 𝟙 S from Over.w x))
  let p : StackOver.Hom P M :=
    show StackOver.toOver P ⟶ StackOver.toOver M from
      (show StackOver.toOver P ⟶
          StackOver.toOver ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ from a) ≫
        (show StackOver.toOver ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ ⟶
            StackOver.toOver G from w) ≫
          (show StackOver.toOver G ⟶ StackOver.toOver M from inc)
  let R (c : V ⟶ Y.scheme) := (∀ m, xx ≫ (i m).left = z m ≫ c) ∧
    seidelEvaluationTests Ω (fun m => (i m).left) K.obj l xx c z
  refine (hd.2 p V t z hz R ?_).elim fun c hc => ⟨V,c,z,hc.1.1,hc.1.2,hc.2⟩
  intro u hu
  have hev (m : Fin 2) : (degreeEvaluationOver Y 2 s (Over.mk (𝟙 S)) m u).left =
      (Point.map (i m) x).left := by
    refine (hu m).trans ?_
    change (((w.left.vcomp (inc.left.vcomp (f m))).app ⟨op S⟩).toFunctor.obj
      (((schemeStackMap x.left).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)).down.as = _
    rw [hi, schemeStackMap_def, schemeStackMap_def]
    change (𝟙 S ≫ x.left) ≫ (i m).left = x.left ≫ (i m).left
    rw [Category.id_comp]
  obtain ⟨c,e,tests,he,hz',hc,mono⟩ := geo x u hev
  refine ⟨c,e,⟨?_,tests⟩,he,hz',hc,mono⟩
  intro m
  refine (hev m).symm.trans ?_
  rw [degreeEvaluationOver_left, hc, ← Category.assoc (z m), hz']
  rfl
end HodgeAtoms
