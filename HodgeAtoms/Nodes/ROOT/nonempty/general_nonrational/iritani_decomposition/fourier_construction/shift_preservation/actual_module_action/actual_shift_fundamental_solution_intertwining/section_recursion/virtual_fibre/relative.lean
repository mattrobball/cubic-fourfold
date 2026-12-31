module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.pot_cube
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.strong_slice
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target_cube.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forget_base.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.strong_relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.relative_cube

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)

section
attribute [local irreducible] sliceExtension

/-- Let `Y'` be the base change of a smooth `Y` along `b`, which need not be flat. The change of target of
stable maps carries the obstruction theory of a family of stable maps to `Y`, relative to the curves over the
parameters, to the obstruction theory of any family of stable maps to `Y'` which it maps to that family. The
map of the stacks of curves is the base change of `b` and does not depend on the families. -/
@[blueprint "HodgeAtoms.Stack.stableMapTargetChange_relative"]
theorem stableMapTargetChange_relative {B B' : Scheme.{0}}
    (Y : Over B) (Y' : Over B') (b : B' ⟶ B) (u : Y'.left ⟶ Y.left)
    (sq : IsPullback u Y'.hom Y.hom b) (n : ℕ) [Smooth Y.hom] [Smooth Y'.hom] :
    ∃ α : sliceExtension (stableMapSlicePseudofunctor Y'.hom n) ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      IsStableMapTargetChange Y Y' b u n α ∧
      ∀ (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
        (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
        (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
        (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
        (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
        (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
        (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
        (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
        (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
        (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
        (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B')),
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let qq : StackInGroupoids.Hom CC.X BB.X :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
      let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
      let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
      ∃ (i : StackInGroupoids.Hom BB'.X BB.X)
        (w : (i ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
          BB'.toBase ≫ schemeStackMap b),
        IsTwoCartesianWithCell BB.toBase (schemeStackMap b) i BB'.toBase w ∧
        ∀ (curveDim curveDim' : ℤ) {X X' : StackOver SpecC} (_ : IsSeparatedDMFiniteType X')
          (bm : StackInGroupoids.Hom X.X (schemeStack B))
          (bm' : StackInGroupoids.Hom X'.X (schemeStack B'))
          (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
          (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
          (τ : StackInGroupoids.Hom X'.X X.X)
          (_ : Nonempty ((τ ≫ Φ₁ : X'.X.toSchPseudofunctor ⟶
            sliceExtension (stableMapSlicePseudofunctor Y.hom n)) ≅ Φ₂ ≫ α)),
        let moduli : StackOver B := ⟨X.X, bm⟩
        let moduli' : StackOver B' := ⟨X'.X, bm'⟩
        let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
          Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
        let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
          Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
        ∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
              moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
              (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
              (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
          (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq') Y'.hom curveDim'
              moduli' pp₂ qq' (TauCeti.Stack.twoFiberProduct.fst pp₂ qq')
              (TauCeti.Stack.twoFiberProduct.snd pp₂ qq') (twoFibreProductComm pp₂ qq')
              (fun _ F => IsMixedStableMapTargetMap Y' n Φ₂ p₀₂ mp₂ F)),
          D₁.b = BB.toBase → D₂.b = BB'.toBase →
          ∃ e : (τ ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ i,
            D₁.pot.IsBaseChangeCompatible D₂.pot τ i e := by
  let A := stableMapSlicePseudofunctor Y'.hom n
  let D := stableMapSlicePseudofunctor Y.hom n
  refine (exists_isSliceInclusion A).elim fun i hi => ?_
  refine (exists_isSliceInclusion D).elim fun k hk => ?_
  refine (stableMapSliceBaseChange_forgetful Y'.hom b Y.hom u sq n).elim fun a ha => ?_
  refine ha.elim fun e he => ?_
  refine (stableMapStrongBaseChange_of_slice Y'.hom b Y.hom u n a e he.1 he.2.1 i k hi hk).elim
    fun α hα => ⟨α, ⟨hα.2⟩, ?_⟩
  intro p₀₁ mp₁ p₀₂ mp₂ hBG hBS hCG hCS hBG' hBS' hCG' hCS' BB CC qq BB' CC' qq'
  refine (he.2.2 p₀₂ p₀₁ mp₂ mp₁).elim fun γ hγ => ?_
  let C := universalPrestableCurve.{0} n
  refine (exists_sliceRestriction_stackMap b (markedCurveStack.{0} n) hBG' hBS' hBG hBS).elim
    fun j hj' => hj'.elim fun o ho' => ho'.2.2.elim fun g hg => hg.elim fun w hw => ?_
  refine ⟨g, w, hw.1, ?_⟩
  intro curveDim curveDim' X X' hX' bm bm' Φ₁ Φ₂ τ hl moduli moduli' pp₁ pp₂ D₁ D₂ hb₁ hb₂
  have H := stableMapRelativePOTData_of_cube_curve (X := X) (X' := X') Y Y' b u sq n curveDim curveDim' hX'
    bm bm' Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ hBG hBS hCG hCS hBG' hBS' hCG' hCS' τ D₁ D₂ hb₁ hb₂
  refine (exists_sliceRestriction_stackMap b C.data.curve hCG' hCS' hCG hCS).elim
    fun iC hi' => hi'.elim fun kC hk' => hk'.2.2.elim fun c hc => hc.elim fun v hv => ?_
  let cg : Pseudofunctor.StrongTrans (sliceExtension (C.over B')) (sliceExtension (C.over B)) := c
  let gg : Pseudofunctor.StrongTrans (sliceExtension (prestableCurveStack n B'))
      (sliceExtension (prestableCurveStack n B)) := g
  have cube₀ := mixedTargetCube_of_slice b Y' Y u n Φ₂ Φ₁ p₀₂ p₀₁ mp₂ mp₁ D₂.F D₁.F
    D₂.valid.1 D₁.valid.1 τ α cg gg hl.some a γ
  have cube := cube₀ (fun T x => ⟨(e ⟨T,x⟩).hom, hγ T x, (he.2.1 ⟨T,x⟩).2.2⟩)
    hi hk ho'.1 ho'.2.1 hk'.1 hk'.2.1 hα.1.some hw.2.some hv.2.some
  refine cube.elim fun E hE => hE.elim fun d hd => ?_
  exact ⟨E, H g c w v hw.1 hv.1 E d hd⟩

end

end HodgeAtoms.Stack
