module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.target_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.curve_iso
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.values
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.family_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.degree_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.ordinary_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
attribute [local instance] stableMapObjectProperty_isClosed
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] markedMapPull markedMapPullComp
attribute [local instance_reducible] StackOver.toOver StackOver.ofSlice stableMapDMRealization
set_option backward.isDefEq.respectTransparency true in
theorem verticalOrdinaryPullback {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] (d : ℕ)
    (Yb : Over B) [IsIntegral Yb.left] [IsProjective (Yb.hom ≫ b₀)]
    [SmoothOfRelativeDimension d (Yb.hom ≫ b₀)]
    (N : StackOver SC) (bm : StackInGroupoids.Hom N.X (schemeStack B))
    (wb : bm.vcomp (schemeStackMap b₀) = N.toBase) (n : ℕ) (m : Fin n)
    (Φ : St[N.X] ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
        (pc : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} pc ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Yb.hom n)
    (hBG : ∀ Z : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨Z⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ Z : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨Z⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)) :
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let pp : St[N.X] ⟶ St[BB.X] := Φ ≫ sliceExtensionMap pc
      let qq : St[CC.X] ⟶ St[BB.X] :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let V : SmoothProjectiveComplexVariety :=
        { scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ }
      ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
        (kO : StackOver.Hom N (stableMapDMRealization V n β))
        (Ξ : StackInGroupoids.Hom (twoFibreProductStack pp qq) (schemeStack Yb.left)),
      letI : (degreeStableMapProperty V n β).IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
      letI : Smooth V.structureMap := V.smooth
      let k' : St[N.X] ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory := kO.left
      Nonempty (k' ≫ sliceExtensionMap (degreeStableMapProperty V n β).ι ≅
        (Φ ≫ (verticalStableMapComparison Yb.hom b₀ n m).choose) ≫
          sliceExtensionMap (stableMapObjectProperty (Yb.hom ≫ b₀) n).ι) →
      IsMixedStableMapTargetMap Yb n Φ pc mp Ξ →
      bm = pp.vcomp BB.toBase →
    let M := (stableMapDMRealization V n β).X
    ∃ (D' : StackOver SC) (hD : SmoothAlgebraicStackOfDimension D' ((n : ℤ) - 3))
      (C : StackInGroupoids.{0}) (pO : StackOver.Hom (stableMapDMRealization V n β) D')
      (q : St[C] ⟶ St[D'.X])
      (A₀ : StableMapRelativePOTData (U := twoFibreProductStack pO.left q)
        V.structureMap ((n : ℤ) - 3) (stableMapDMRealization V n β) pO.left q
        (TauCeti.Stack.twoFiberProduct.fst pO.left q) (TauCeti.Stack.twoFiberProduct.snd pO.left q)
        (twoFibreProductComm pO.left q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift V n β pO.left q h F)),
      A₀.b = D'.toBase ∧
      (∀ P : ∀ {G E : StackInGroupoids.{0}},
        StackInGroupoids.Hom M G → StackInGroupoids.Hom E G → Prop,
        P pO.left q → stableMapUniversalSquareWith V n β (some P)) ∧
      (kO.left.vcomp pO.left).vcomp D'.toBase = N.toBase ∧
      let B₁ := D'.X
      let M₁ := (StackOver.ofSlice (degreeStableMapProperty V n β).fullsubcategory
        (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} V n β)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} V n β)).X
      let p : StackInGroupoids.Hom M₁ B₁ := pO.left
      let s := D'.toBase
      let t := A₀.h
      let F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Yb.left) := A₀.F
    ∃ (i : StackInGroupoids.Hom BB.X B₁) (k : StackInGroupoids.Hom CC.X C)
      (z : Cell(N.X, B₁; k' ≫ p, pp ≫ i)) (d : Cell(CC.X, B₁; k ≫ q, qq ≫ i)),
      IsRepresentableWith (HoldsViaSome @Smooth) i ∧
      IsTwoCartesian i BB.toBase s (schemeStackMap b₀) ∧
      Nonempty (Cell(BB.X, schemeStack SC; i ≫ s, BB.toBase ≫ schemeStackMap b₀)) ∧
      Nonempty (Cell(CC.X, schemeStack SC; k ≫ t, CC.toBase ≫ schemeStackMap b₀)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[qq,T] fib[q,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      Nonempty (Cell(twoFibreProductStack pp qq, schemeStack Yb.left;
        twoFiberProductCubeMap p q pp qq k' k i z d ≫ F, Ξ)) := by
  dsimp only
  intro β kO Ξ hc hΞ hf
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp : St[N.X] ⟶ St[BB.X] := Φ ≫ sliceExtensionMap pc
  let _ : (degreeStableMapProperty ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β).IsClosedUnderMapObj := degreeStableMapProperty_isClosed ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β
  let _ : Smooth ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety).structureMap := ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety).smooth
  have hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β
  have hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β
  refine Exists.elim (verticalOrdinaryValues ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β hG hS) fun D' h₀ =>
    h₀.elim fun hD h₀ => h₀.elim fun C₁ h₀ => h₀.elim fun p h₀ =>
    h₀.elim fun q₁ h₀ => h₀.elim fun A h₀ => ?_
  obtain ⟨ab, H, hvals⟩ := h₀
  have hpair := verticalDegreeBase ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β hG hS kO p b₀ bm wb BB pp hf
  refine ⟨D', hD, C₁, p, q₁, A, ab, H, hpair.1, ?_⟩

  exact verticalFamilyTarget Yb b₀ n m (degreeStableMapProperty ({ scheme := Yb.left, structureMap := Yb.hom ≫ b₀, smooth := SmoothOfRelativeDimension.smooth d _ } : SmoothProjectiveComplexVariety) n β)
    hG hS N.X Φ kO.left hc pc mp hBG hBS hCG hCS D'.X C₁ p.left q₁ D'.toBase A.h
    A.F Ξ hΞ hpair.2 hvals

end HodgeAtoms.Stack
