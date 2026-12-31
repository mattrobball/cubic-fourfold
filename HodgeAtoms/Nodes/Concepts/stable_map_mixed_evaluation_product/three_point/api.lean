module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.three_point.api
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.degree_zero
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.equivalence.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S₀)

set_option backward.isDefEq.respectTransparency false in
theorem IsStableMapMixedEvaluationProduct.threePoint_diagonal
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S₀)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) (B : Over S₀) (Y : Over B.left)
    (hM) (hP) (br) (yr) (ev)
    (h : IsStableMapMixedEvaluationProduct X T hT ρ 3 0 a B Y hM hP br yr ev) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := stableMapEquivariantChowStack X T hT 3 0 ρ
    let W := a.mixed (stackActionQuotientForget G M.stack M.action)
    let A := Rep ((Over.map B.hom).obj Y)
    ∃ c : StackOver.Hom A W, c.left.IsFiberwiseEquiv ∧
      c.left.vcomp ev.left = schemeStackMap (Pi.lift (fun _ : Fin 3 => 𝟙 Y)).left := by
  intro G M W A
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let α := stableMapChowEvaluation X T hT 3 0 ρ 0
  let ε := stackActionMixedQuotientMapAlong G M.stack M.action a.classifying Z.stack Z.action α
  let e : StackOver.Hom W A := show W.toOver ⟶ A.toOver from ε ≫ yr
  have hα : ∀ j, (α.app j).toFunctor.IsEquivalence :=
    Stack.stableMapChowEvaluation_degreeZero_threePoint_app_isEquivalence X T hT ρ 0
  have hε : ε.left.IsFiberwiseEquiv :=
    stackActionMixedQuotientMapAlong_isFiberwiseEquiv G M.stack M.action a.classifying
      Z.stack Z.action α
  have hyr : yr.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => h.2.1 ⟨op U⟩
  have he : e.left.IsFiberwiseEquiv := hε.comp hyr
  obtain ⟨c, hc, ⟨hi⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  refine ⟨c, hc, ?_⟩
  let P := ∏ᶜ fun _ : Fin 3 => Y
  obtain ⟨f, ⟨hiso⟩⟩ := exists_schemeStackMap_iso (U := Y.left) (S := P.left)
    (c.left.vcomp ev.left)
  have hf : c.left.vcomp ev.left = schemeStackMap f := hom_schemeStack_eq_of_iso hiso
  have hi' : c.left.vcomp e.left = Pseudofunctor.StrongTrans.id (schemeStack Y.left).toSchPseudofunctor :=
    hom_schemeStack_eq_of_iso hi
  let x : (schemeStack Y.left).toSchPseudofunctor.obj ⟨op Y.left⟩ := ⟨⟨𝟙 Y.left⟩⟩
  let y := (c.left.app ⟨op Y.left⟩).toFunctor.obj x
  have hf' : ((ev.left.app ⟨op Y.left⟩).toFunctor.obj y).down.as = f := by
    exact (congrArg (fun g => ((g.app ⟨op Y.left⟩).toFunctor.obj x).down.as) hf).trans
      (Category.id_comp f)
  have hproj (j : Fin 3) : f ≫ (Pi.π (fun _ : Fin 3 => Y) j).left = 𝟙 Y.left := by
    have hj : ev.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin 3 => Y) j).left) = e.left := by
      refine (h.2.2.2.2.2 j).trans ?_
      rw [stableMapChowEvaluation_eq_of_class_zero X T hT 3 ρ j 0]
      rfl
    rw [← hf']
    exact (congrArg (fun g => ((g.app ⟨op Y.left⟩).toFunctor.obj y).down.as) hj).trans
      (congrArg (fun g => ((g.app ⟨op Y.left⟩).toFunctor.obj x).down.as) hi')
  have hw : f ≫ P.hom = Y.hom := by
    let π : P ⟶ Y := Pi.π (fun _ : Fin 3 => Y) 0
    rw [← π.w, ← Category.assoc, show f ≫ π.left = 𝟙 Y.left from hproj 0, Category.id_comp]
  let F : Y ⟶ P := Over.homMk f hw
  have hF : F = Pi.lift (fun _ : Fin 3 => 𝟙 Y) := by
    apply Pi.hom_ext
    intro j
    rw [Pi.lift_comp_π]
    exact Over.OverMorphism.ext (hproj j)
  exact hf.trans (congrArg (fun g : Y ⟶ P => schemeStackMap g.left) hF)

end HodgeAtoms
