module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.low_degree
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison

/-! # The low degree conditions from a chart by maps to the fibre

A family of stable maps to `Y` over `B` has a chart when, after the base change to `U`, the target
becomes `U × X` and the family comes from the stack of stable maps to `X`. Its obstruction morphism is
then an isomorphism on `H⁰` and an epimorphism on `H⁻¹`. -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- A 2-Cartesian square has a 2-cell for which it is, over every test, the 2-fibre product of
categories. -/
theorem exists_squareComparison_of_isTwoCartesian {A B C D : StackInGroupoids.{0}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    ∃ ρ : Cell(A, D; top ≫ right, left ≫ bottom), ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[top,T] fib[left,T] fib[right,T] fib[bottom,T]
        cell[ρ,T]).IsEquivalence := by
  obtain ⟨ρ, hρ⟩ := h.exists_lift_isEquivalence
  refine ⟨ρ, fun T => ?_⟩
  have h1 := twoFibreProductLift_app_eq_squareComparison.{0} (f := right) (g := bottom) (A := top)
    (B := left) ρ T
  exact h1 ▸ hρ T.as

/-- There is a normalized trace `system` for which every family `Φ` of stable maps to `Y` over `B` with
a chart by maps to `X` has the low degree conditions. The chart is a stack `P` with a map `p` to the
stack of stable maps to `X` and a map `z` to the base of `Φ`, both base changes along `U`, on which the
two families are the same (`hcomp`). -/
theorem exists_trace_sectionComparison_lowDegree (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    letI := degreeStableMapProperty_isClosed X n β
    ∀ (hG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((degreeStableMapProperty X n β).fullsubcategory.obj ⟨V⟩))
    (hS : (degreeStableMapProperty X n β).fullsubcategory.IsStack (Scheme.fppfTopology.over S₀)),
    ∃ (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr),
      IsNormalizedSchemeTraceFamily tr ∧
      ∀ {B : Scheme.{0}} (b : B ⟶ S₀) (U : Over S₀) [Flat U.hom] (g : U.left ⟶ B) [Smooth g]
        [Surjective g] (Y : Over B) [Smooth Y.hom] (cover : U ⊗ X.over ⟶ (Over.map b).obj Y)
        (_ : IsPullback cover.left (SemiCartesianMonoidalCategory.fst U X.over).left Y.hom g)
        {N P : StackInGroupoids.{0}}
        (Φ : N.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
        (p : StackInGroupoids.Hom P
          (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).X)
        (z : StackInGroupoids.Hom P N) (f : StackInGroupoids.Hom N (schemeStack B))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n) :
          N.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ f))
        (w : StackInGroupoids.Hom P (schemeStack U.left))
        (_ : IsTwoCartesian p w
          (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).toBase
          (schemeStackMap U.hom))
        (ρ₃ : Cell(P, schemeStack B; z ≫ f, w ≫ schemeStackMap g))
        (_ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[z,T] fib[w,T] fib[f,T]
          fib[schemeStackMap g,T] cell[ρ₃,T]).IsEquivalence)
        (_ : mixedSectionCurveComparison X n β b U Y cover z
          (fun x => (fib[w,⟨op x.base⟩].obj x.fiber).down.as) p Φ)
        (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
          forgetfulMorphism Y.hom n)
        (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
        (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
        (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
        let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
        let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
        let pp : StackInGroupoids.Hom N BB.X :=
          Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
        let qq : StackInGroupoids.Hom CC.X BB.X :=
          sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
        let UU := twoFibreProductStack pp qq
        let π : StackInGroupoids.Hom UU N := TauCeti.Stack.twoFiberProduct.fst pp qq
        let ρ : StackInGroupoids.Hom UU CC.X := TauCeti.Stack.twoFiberProduct.snd pp qq
        ∀ (F : StackInGroupoids.Hom UU (schemeStack Y.left))
          (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F)
          (hN : IsDeligneMumford N) (hU : IsDeligneMumford UU) (hB : IsAlgebraicStack BB.X)
          (hC : IsAlgebraicStack CC.X) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
          (eF : Cell(UU, schemeStack B; F.vcomp (schemeStackMap Y.hom), ρ.vcomp CC.toBase))
          (hc : hasAffineNodalSchemeCharts π),
          StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN hU hB hC hρ
              CC.toBase F eF system hc (fun condition => ∀ a a' aS, condition a a' aS)
              (fun _ _ _ _ => True) →
            StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN hU hB hC hρ
              CC.toBase F eF system hc (fun condition => ∀ a a' aS, condition a a' aS)
              (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[N]) 0).map φ) ∧
                Epi ((DerivedCategory.homologyFunctor (Mod[N]) (-1)).map φ)) := by
  have := degreeStableMapProperty_isClosed X n β
  intro hG hS
  obtain ⟨tr, system, htr, H⟩ := exists_trace_mixed_lowDegree X n β hG hS
  refine ⟨tr, system, htr, ?_⟩
  intro B b U _ g _ _ Y _ cover ht N P Φ p z f hb w hp ρ₃ hρ₃ hcomp p₀ mp hBG hBS hCG hCS BB CC pp qq UU π
    ρ F hF hN hU hB hC hρ eF hc
  have := stableMapObjectProperty_isClosed Y.hom n
  obtain ⟨ρ₁, hρ₁⟩ := exists_squareComparison_of_isTwoCartesian hp
  obtain ⟨h₁, h₃, κ, hκ, hx⟩ := hcomp.exists_curve_iso
  have hs : IsPullback (SemiCartesianMonoidalCategory.snd U X.over).left
      (SemiCartesianMonoidalCategory.fst U X.over).left X.structureMap U.hom :=
    (IsPullback.of_hasPullback U.hom X.over.hom).flip
  have hf : Nonempty (Cell(N, schemeStack B; pp ≫ sliceToBase (prestableCurveStack n B), f)) :=
    hb.map fun e => Bicategory.associator Φ (sliceExtensionMap p₀)
      (sliceToBase (prestableCurveStack n B)) ≪≫
        eqToIso (congrArg (Φ ≫ ·) (sliceExtensionMap_comp_sliceToBase p₀)) ≪≫ e
  exact H Y g U.hom _ _ cover.left hs ht Φ p₀ mp hBG hBS hCG hCS F hF w p ρ₁ hρ₁ z f hf ρ₃ hρ₃ h₃ h₁ κ
    hκ (fun x => (hx x).1) (fun x i => (hx x).2.1 i) (fun x => (hx x).2.2) hN hU hB hC hρ CC.toBase
    ⟨Iso.refl _⟩ eF hc

end HodgeAtoms
