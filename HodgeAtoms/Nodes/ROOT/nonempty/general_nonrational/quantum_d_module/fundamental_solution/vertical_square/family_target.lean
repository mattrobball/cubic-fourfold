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

theorem verticalFamilyTarget {B S : Scheme.{0}} (Yb : Over B) (b₀ : B ⟶ S) [Smooth b₀]
    (n : ℕ) (m : Fin n) (Dd : (markedMapSlicePseudofunctor (Yb.hom ≫ b₀) n).ObjectProperty)
    [Dd.IsClosedUnderMapObj]
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (Dd.fullsubcategory.obj ⟨V⟩))
    (hS : Dd.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (N : StackInGroupoids.{0}) (Φ : St[N] ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
    (k' : St[N] ⟶ sliceExtension Dd.fullsubcategory)
    (hc : Nonempty (k' ≫ sliceExtensionMap Dd.ι ≅
      (Φ ≫ (verticalStableMapComparison Yb.hom b₀ n m).choose) ≫
        sliceExtensionMap (stableMapObjectProperty (Yb.hom ≫ b₀) n).ι))
        (pc : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} pc ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Yb.hom n)
    (hBG : ∀ Z : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨Z⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ Z : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨Z⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)) :
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let pp : St[N] ⟶ St[BB.X] := Φ ≫ sliceExtensionMap pc
      let qq : St[CC.X] ⟶ St[BB.X] :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let M₁ := (StackOver.ofSlice Dd.fullsubcategory hG hS).X
      ∀ (B₁ C : StackInGroupoids.{0}) (p : StackInGroupoids.Hom M₁ B₁)
        (q : StackInGroupoids.Hom C B₁)
        (s : StackInGroupoids.Hom B₁ (schemeStack S)) (t : StackInGroupoids.Hom C (schemeStack S))
        (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Yb.left))
        (Ξ : StackInGroupoids.Hom (twoFibreProductStack pp qq) (schemeStack Yb.left)),
        IsMixedStableMapTargetMap Yb n Φ pc mp Ξ →
        (k' ≫ p ≫ s : St[N] ⟶ St[schemeStack S]) = (pp ≫ BB.toBase) ≫ schemeStackMap b₀ →
        (      ∃ (b : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension Dd.fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension Dd.fullsubcategory)
            (Y := B₁.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod' fib[t,T]).IsEquivalence) ∧
        Nonempty (Cell(C, schemeStack S; q ≫ s, t)) ∧
        (∀ (x y : (sliceExtension Dd.fullsubcategory).CoGrothendieck)
          (f : x ⟶ y),
          markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension Dd.fullsubcategory)
            (Y := B₁.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b)).map f) ≫ (τ y).hom =
            (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap Dd
              ((sliceExtensionTotalComparison
                Dd.fullsubcategory).map f))) ∧
        (∀ x : (sliceExtension Dd.fullsubcategory).CoGrothendieck,
          (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
            (MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension Dd.fullsubcategory)
            (Y := B₁.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
        (∀ (x : (sliceExtension Dd.fullsubcategory).CoGrothendieck)
          (i : Fin n),
          yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension Dd.fullsubcategory)
            (Y := B₁.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
            yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
        (∀ (T : Scheme.{0})
          (A : M₁.toSchPseudofunctor.obj ⟨op T⟩)
          (x : C.toSchPseudofunctor.obj ⟨op T⟩) (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj x),
          (fib[F,⟨op T⟩].obj ⟨A, x, j⟩).down.as =
            yoneda.preimage ((fib[c,⟨op T⟩].obj x).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
                fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
              (show (sliceExtension Dd.fullsubcategory).obj ⟨op T⟩
                from A).1.fiber.obj.of.obj.map ≫ pullback.fst (Yb.hom ≫ b₀) (show (sliceExtension
                  Dd.fullsubcategory).obj ⟨op T⟩ from A).1.base.hom)) →
    ∃ (i : StackInGroupoids.Hom BB.X B₁) (k : StackInGroupoids.Hom CC.X C)
      (z : Cell(N, B₁; k' ≫ p, pp ≫ i)) (d : Cell(CC.X, B₁; k ≫ q, qq ≫ i)),
      IsRepresentableWith (HoldsViaSome @Smooth) i ∧
      IsTwoCartesian i BB.toBase s (schemeStackMap b₀) ∧
      Nonempty (Cell(BB.X, schemeStack S; i ≫ s, BB.toBase ≫ schemeStackMap b₀)) ∧
      Nonempty (Cell(CC.X, schemeStack S; k ≫ t, CC.toBase ≫ schemeStackMap b₀)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[qq,T] fib[q,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      Nonempty (Cell(twoFibreProductStack pp qq, schemeStack Yb.left;
        twoFiberProductCubeMap p q pp qq k' k i z d ≫ F, Ξ)) := by
  intro BB CC pp qq M₁ B₁ C p q s t F Ξ hΞ hbase hvals
  obtain ⟨h₂, h₁, κ, hκ, hrest⟩ := verticalFamilyCurveIso Yb.hom b₀ n m Dd Φ k' hc
  obtain ⟨b₂, c₂, e₂, τ₂, hb₂', hc₂, hτ₂, hτb₂, hτm₂, hv₂⟩ :=
    exists_mixedTarget_values Yb n pc mp
  obtain ⟨b₁, c₁, e₁, τ₁, hb₁, hc₁, f₁, hτ₁, hτb₁, hτm₁, hF₁⟩ := hvals
  obtain ⟨w, hw'⟩ := exists_familyCurve_iso (stableMapObjectProperty Yb.hom n)
    Dd (sliceExtensionMap pc ≫ b₂) _ τ₂ hτ₂ hτb₂ hτm₂ τ₁ hτ₁ hτb₁ hτm₁ Φ k'
    h₂ h₁ κ hκ (fun x => (hrest x).1) (fun x => (hrest x).2.1)
  let v := Bicategory.associator Φ (sliceExtensionMap pc) b₂ ≪≫ w
  have hv : ∀ (Z : Scheme.{0}) (x : N.toSchPseudofunctor.obj ⟨op Z⟩),
      (v.hom.as.app ⟨op Z⟩).toNatTrans.app x = (w.hom.as.app ⟨op Z⟩).toNatTrans.app x := by
    intro Z x
    exact Category.id_comp _
  have hqqb : qq ≫ BB.toBase = CC.toBase := sliceExtensionMap_comp_sliceToBase _
  exact verticalTargetEvaluation
    (M₁ := M₁) (B₁ := B₁) (B₂ := BB.X) (C₁ := C) (C₂ := CC.X) (P := N)
    b₀ b₁ s b₂ BB.toBase hb₁ hb₂' c₁ t c₂ CC.toBase hc₁ hc₂ q qq e₁ f₁ e₂
    ⟨eqToIso hqqb⟩ p pp k' v (eqToIso hbase) F
    (fun Z a => (show (sliceExtension Dd.fullsubcategory).obj ⟨op Z⟩ from a).1.fiber.obj.of.obj.curve.total)
    (fun Z a => (τ₁ ⟨Z, a⟩).hom)
    (fun Z a => (show (sliceExtension Dd.fullsubcategory).obj ⟨op Z⟩ from a).1.fiber.obj.of.obj.map ≫
      pullback.fst (Yb.hom ≫ b₀) _) hF₁ Ξ
    (fun Z a => (fib[Φ,⟨op Z⟩].obj a).1.fiber.obj.of.obj.curve.total)
    (fun Z a => (τ₂ ⟨Z, fib[Φ,⟨op Z⟩].obj a⟩).hom)
    (fun Z a => (fib[Φ,⟨op Z⟩].obj a).1.fiber.obj.of.obj.map ≫ pullback.fst Yb.hom _)
    (hv₂ Φ Ξ hΞ) (fun Z a => (κ ⟨Z, a⟩).hom)
    (fun Z a => (congrArg (fun t => (MarkedCurveSections.familyHom (T := Z) t).left.hom ≫
      (τ₁ ⟨Z, fib[k',⟨op Z⟩].obj a⟩).hom) (hv Z a)).trans (hw' Z a))
    (fun Z a => (hrest ⟨Z, a⟩).2.2)

end HodgeAtoms.Stack
