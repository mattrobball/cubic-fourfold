module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api

public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry Opposite

open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory Classical
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

/-- On each scheme chart, evaluating a represented target map via the
coarse space agrees with analytification of the chart morphism. -/
theorem bigJFixed_projective_chart
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace U))
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 U.left π.left)
    {M : StackOver S} (ρF : StackOver.Hom M G)
    (P : Over S) (fev : StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj P)))
    (ev : StackOver.Hom M Rep(P))
    (he : ∀ x, (ev.left.app ⟨op S⟩).toFunctor.obj x =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((ρF.left.app ⟨op S⟩).toFunctor.obj x))
    (Z : Over S) (u : StackOver.Hom Rep(Z) M) (c : Z ⟶ P)
    (aZ : (Over.post AlgSpace.ofScheme).obj Z ⟶ U)
    (hc : schemeStackMap c.left = u.left.vcomp ev.left)
    (ha : HodgeAtoms.Stack.ofPresheafHom aZ.left.hom = (u.left.vcomp ρF.left).vcomp π.left) :
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap P (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id P)
    let f := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hcoarse fev).val).hom
    (complexAnalytification.map c).hom = f.comp (complexAlgebraicSpaceSchemeMap Z aZ).hom := by
  intro cmp f
  apply ContinuousMap.ext
  intro w
  let tF := (ρF.left.app ⟨op S⟩).toFunctor.obj ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)
  have hptfev : (w.left ≫ c.left) =
      pt (yoneda.obj P.left) ((fev.left.app ⟨op S⟩).toFunctor.obj tF) := by
    have ht := congrArg (fun t => ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)) hc
    rw [show (fev.left.app ⟨op S⟩).toFunctor.obj tF = _ from
      (he ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)).symm]
    rw [← show ((schemeStackMap c.left).app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩ =
        (ev.left.app ⟨op S⟩).toFunctor.obj
          ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩) from ht]
    rw [schemeStackMap_def]
    rfl
  have hpt2 : pt U.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj tF) =
      aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) := by
    have h2 := congrArg (fun t => ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)) ha
    have hpt := congrArg (pt U.left.obj) h2.symm
    have hmap : aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) =
        pt U.left.obj ((ofPresheafHom aZ.left.hom).app ⟨op S⟩ |>.toFunctor.obj ⟨⟨w.left⟩⟩) := by
      congr 1
    exact hpt.trans hmap.symm
  have hxU : U.hom.hom.app (op S)
      (pt U.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj tF)) = 𝟙 S := by
    rw [hpt2]
    have hw1 : ((aZ.left ≫ U.hom).hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) :
        S ⟶ S) = 𝟙 S := by
      rw [Over.w aZ]
      have hnat := ConcreteCategory.congr_hom
        (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.naturality w.left.op) (𝟙 Z.left)
      change (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op S)
          (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left))) =
        (yoneda.obj S).map w.left.op
          (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op Z.left) (𝟙 Z.left)) at hnat
      rw [hnat]
      have hid : (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op Z.left)
          (𝟙 Z.left)) =
          (yoneda.map Z.hom).app (op Z.left) (𝟙 Z.left) := by simp
      rw [hid]
      simp [w.w]
    exact hw1
  have hevpt := coarseModuliFactorOver_ev_pt_schemeMap hG π hcoarse tF hxU aZ w hpt2
    P fev
  apply Over.OverMorphism.ext
  exact hptfev.trans hevpt

end HodgeAtoms
