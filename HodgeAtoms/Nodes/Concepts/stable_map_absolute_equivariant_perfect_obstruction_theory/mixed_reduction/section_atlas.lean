module
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_product

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_family
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_reassoc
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
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.two_families_low_degree
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.values
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.low_degree
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_classifier
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.common_section
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_values.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.low_degree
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

open scoped MonObj
open Pseudofunctor.CoGrothendieck (map)
open CartesianMonoidalCategory
set_option cleanup.letToHave false

seal sliceExtensionTotalComparison in
/-- The common universal curve identifies the two evaluations and the
action on the marked curve by the same comparison of families. -/
theorem mixedSectionAtlas (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (T : Grp (Over S₀)) [ModObj T.X X.over] {U Q : Over S₀} [ModObj T.X U]
    [Flat U.hom] (g₃ : U ⟶ Q) [Flat g₃.left]
    (Y : Over Q.left) (cover : U ⊗ X.over ⟶ (Over.map Q.hom).obj Y)
    (ha : IsAlgebraicAssociatedBundle γ[T.X,U] γ[T.X,X.over] g₃ Y cover) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    ∀ (hG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((degreeStableMapProperty X n β).fullsubcategory.obj ⟨V⟩))
      (hS : (degreeStableMapProperty X n β).fullsubcategory.IsStack (Scheme.fppfTopology.over S₀)),
    let M := StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS
    ∀ {B₁ C₁ N P : StackInGroupoids.{0}}
      (p₁ : sliceExtension (degreeStableMapProperty X n β).fullsubcategory ⟶ B₁.toSchPseudofunctor) (q₁ : StackInGroupoids.Hom C₁ B₁)
      (s₁ : StackInGroupoids.Hom B₁ (schemeStack S₀))
      (_hbase : M.toBase = p₁.vcomp s₁)
      (F₁ : StackInGroupoids.Hom (twoFibreProductStack (X := M.X) p₁ q₁) (schemeStack X.scheme))
      (_hv : AbsoluteChartEvaluation X n β hG hS p₁ q₁ s₁ (q₁.vcomp s₁) F₁)
      (r₁ : StackInGroupoids.Hom M.X B₁) (ψ : Cell(M.X,B₁;p₁,r₁))
      (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (hi : act.smul.vcomp r₁ = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp r₁)
      (K : TwoFiberProductActionPackage (M := M) (B := B₁) (C := C₁) p₁ r₁ q₁ ψ act hi)
      (_mF : EquivariantDmStackMorphism (G := T.X) (twoFibreProductStack (X := M.X) p₁ q₁) (schemeStack X.scheme)
        ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).vcomp M.toBase) (schemeStackMap X.structureMap)
        F₁ K.action (schemeTargetAction T X.over).choose)
      (Φ : N.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
      (m₁ : P.toSchPseudofunctor ⟶ sliceExtension (degreeStableMapProperty X n β).fullsubcategory) (m₃ : StackInGroupoids.Hom P N)
      (u : StackInGroupoids.Hom P (schemeStack U.left))
      (_hp : IsTwoCartesian m₁ u M.toBase (schemeStackMap U.hom))
      (_hcomp : mixedSectionCurveComparison X n β Q.hom U Y cover m₃
        (fun x => (fib[u,⟨op x.base⟩].obj x.fiber).down.as) m₁ Φ)
        (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n Q.left)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n Q.left ≅
          forgetfulMorphism Y.hom n)
        (hBG : ∀ V : (Over Q.left)ᵒᵖ, IsGroupoid ((prestableCurveStack n Q.left).obj ⟨V⟩))
        (hBS : (prestableCurveStack n Q.left).IsStack (Scheme.fppfTopology.over Q.left))
        (hCG : ∀ V : (Over Q.left)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over Q.left).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over Q.left).IsStack (Scheme.fppfTopology.over Q.left)),
        let B₃ := StackOver.ofSlice (prestableCurveStack n Q.left) hBG hBS
        let C₃ := StackOver.ofSlice ((universalPrestableCurve.{0} n).over Q.left) hCG hCS
        let p₃ : StackInGroupoids.Hom N B₃.X :=
          Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
        let q₃ : StackInGroupoids.Hom C₃.X B₃.X :=
          sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver Q.left)
        let UU := twoFibreProductStack p₃ q₃

    ∀ (F₃ : StackInGroupoids.Hom UU (schemeStack Y.left))
      (_hF₃ : IsMixedStableMapTargetMap Y n Φ p₀ mp F₃)
      (_hz : IsTwoCartesian m₃ u (p₃.vcomp B₃.toBase) (schemeStackMap g₃.left)),
    let R := TauCeti.Stack.twoFiberProduct m₃ m₃
    let a := TauCeti.Stack.twoFiberProduct.fst m₃ m₃
    let b := TauCeti.Stack.twoFiberProduct.snd m₃ m₃
    let H := map a ⋙ map m₁
    let δ := fun x : P.toSchPseudofunctor.CoGrothendieck =>
      (⟨x.base,⟨x.fiber,x.fiber,Iso.refl _⟩⟩ : R.CoGrothendieck)
    ∀ (tr : R ⟶ (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
      (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R) (G := M.X.toSchPseudofunctor))
        (b.vcomp m₁) (tr.vcomp act.smul))
      (_ht : tr.vcomp (groupSchemeActionProjectionPseudofunctor T.X M) = a.vcomp m₁)
      (_diag : ∀ V (x : P.toSchPseudofunctor.obj V), ∃ h, cellAt l.hom V ⟨x,x,Iso.refl _⟩ = eqToHom h)
      (_rig : ∀ σ : H ⟶ H, (∀ x, (σ.app x).base = 𝟙 _) →
        (∀ x, σ.app (δ x) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _)
      (_coord : ∀ V (x : R.obj V),
        ∃ (s : V.as.unop ⟶ S₀) (z : Over.mk s ⟶ T.X) (v : Over.mk s ⟶ U),
          (fib[tr,V].obj x).fst.down.as = z.left ∧
          (fib[u,V].obj x.fst).down.as = v.left ∧ (fib[u,V].obj x.snd).down.as = (z • v).left),
    ∃ (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
      (b₃ : B₃.X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c₃ : C₃.X.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P.toSchPseudofunctor)
        (G := markedCurveStack.{0} n)) (m₃.vcomp (p₃.vcomp b₃)) (m₁.vcomp (p₁.vcomp b₁)))
      (t : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R) (G := B₁.toSchPseudofunctor))
        ((b.vcomp m₁).vcomp p₁) ((a.vcomp m₁).vcomp p₁)),
      (∀ V, (fib[b₁,V].prod' fib[s₁,V]).IsEquivalence) ∧
      (∀ V, (fib[c₁,V].prod' (fib[q₁,V] ⋙ fib[s₁,V])).IsEquivalence) ∧
      (∀ V (x : R.obj V),
        let z := fib[tr,V].obj x
        let i := fib[m₁,V].obj x.fst
        (∀ h : fib[r₁,V].obj (fib[act.smul,V].obj z) = fib[r₁,V].obj i,
          cellAt t.hom V x = fib[p₁,V].map (cellAt l.hom V x) ≫
            cellAt ψ.hom V (fib[act.smul,V].obj z) ≫ eqToHom h ≫ cellAt ψ.inv V i) ∧
        fib[b₁,V].map (cellAt t.inv V x) =
          cellAt w.inv V x.fst ≫ (fib[p₃,V] ⋙ fib[b₃,V]).map x.iso.hom ≫ cellAt w.hom V x.snd) ∧
    ∃ (B₂ C₂ : StackInGroupoids.{0}) (s₂ : StackInGroupoids.Hom B₂ (schemeStack U.left))
      (t₂ : StackInGroupoids.Hom C₂ (schemeStack U.left)) (q₂ : StackInGroupoids.Hom C₂ B₂),
      Nonempty (Cell(C₂,schemeStack U.left;q₂ ≫ s₂,t₂)) ∧
    ∃ (p₂ : StackInGroupoids.Hom P B₂)
      (i₁ : StackInGroupoids.Hom B₂ B₁) (k₁ : StackInGroupoids.Hom C₂ C₁)
      (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
      (i₃ : StackInGroupoids.Hom B₂ B₃.X) (k₃ : StackInGroupoids.Hom C₂ C₃.X)
      (z₃ : Cell(P, B₃.X; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃.X; k₃ ≫ q₃, q₂ ≫ i₃))
      (F : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack (U ⊗ X.over).left)),
      Nonempty (Cell(P, schemeStack U.left; p₂ ≫ s₂, u)) ∧
      (IsRepresentableWith (HoldsViaSome @Flat) i₁ ∧
        IsRepresentableWith (HoldsViaSome @Flat) k₁ ∧
        Nonempty (Cell(C₂, schemeStack S₀; k₁ ≫ (q₁.vcomp s₁), t₂ ≫ schemeStackMap U.hom)) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[m₁,T] fib[p₂,T] fib[p₁,T] fib[i₁,T] cell[z₁,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[k₁,T] fib[q₂,T] fib[q₁,T] fib[i₁,T] cell[d₁,T]).IsEquivalence) ∧
        Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack X.scheme;
          twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ ≫ F₁, F ≫ schemeStackMap (snd U X.over).left))) ∧
      (IsRepresentableWith (HoldsViaSome @Flat) i₃ ∧
        IsRepresentableWith (HoldsViaSome @Flat) k₃ ∧
        Nonempty (Cell(C₂, schemeStack Q.left; k₃ ≫ C₃.toBase, t₂ ≫ schemeStackMap g₃.left)) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[m₃,T] fib[p₂,T] fib[p₃,T] fib[i₃,T] cell[z₃,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[k₃,T] fib[q₂,T] fib[q₃,T] fib[i₃,T] cell[d₃,T]).IsEquivalence) ∧
        Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack Y.left;
          twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ ≫ F₃, F ≫ schemeStackMap cover.left))) ∧
      Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack U.left; F ≫ schemeStackMap (fst U X.over).left,
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂ : (twoFibreProductStack
          p₂ q₂).toSchPseudofunctor ⟶ C₂.toSchPseudofunctor) ≫ t₂)) ∧
      Nonempty (Cell(B₂, schemeStack S₀; i₁ ≫ s₁, s₂ ≫ schemeStackMap U.hom)) ∧
      Nonempty (Cell(B₂, schemeStack Q.left; i₃ ≫ B₃.toBase, s₂ ≫ schemeStackMap g₃.left)) ∧
      ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        let j₁ := (cell[z₁,⟨op T⟩]).app x.fst ≪≫ fib[i₁,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₁,⟨op T⟩]).app x.snd).symm
        let j₃ := (cell[z₃,⟨op T⟩]).app x.fst ≪≫ fib[i₃,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₃,⟨op T⟩]).app x.snd).symm
        ((fib[c₃,⟨op T⟩].obj (fib[k₃,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₃.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₃,⟨op T⟩].obj x.snd) ≫
              fib[b₃,⟨op T⟩].map j₃.inv)).left.hom) ≫
          (MarkedCurveSections.familyHom (T := T)
            ((w.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom =
        ((fib[c₁,⟨op T⟩].obj (fib[k₁,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₁,⟨op T⟩].obj x.snd) ≫
              fib[b₁,⟨op T⟩].map j₁.inv)).left.hom) := by
  intro hG hS M B₁ C₁ N P p₁ q₁ s₁ hbase F₁ hv r₁ ψ act hi K mF Φ m₁ m₃ u hp hcomp
    p₀ mp hBG hBS hCG hCS B₃ C₃ p₃ q₃ UU F₃ hF₃ hz R a b H δ tr l ht diag rig coord
  have := degreeStableMapProperty_isClosed X n β
  have := stableMapObjectProperty_isClosed Y.hom n
  refine ((absoluteChartEvaluation_iff X n β hG hS p₁ q₁ s₁ _ F₁).mp hv).elim fun b₁ hx => hx.elim fun c₁ hx => hx.elim fun e₁ hx => hx.elim fun τ₁ hx => ?_
  have hb₁ := hx.1
  have hct₁ := hx.2.1
  have hτ₁ := hx.2.2.1
  have hτb₁ := hx.2.2.2.1
  have hτm₁ := hx.2.2.2.2.1
  have hF₁ := hx.2.2.2.2.2
  refine (exists_mixedTarget_values Y n p₀ mp).elim fun b₃ hx => hx.elim fun c₃ hx => hx.elim fun e₃ hx => hx.elim fun τ₃ hx => ?_
  have hb₃ := hx.1
  have hct₃ := hx.2.1
  have hτ₃ := hx.2.2.1
  have hτb₃ := hx.2.2.2.1
  have hτm₃ := hx.2.2.2.2.1
  have hv₃ := hx.2.2.2.2.2 Φ F₃ hF₃
  let b₀ : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶ markedCurveStack.{0} n := sliceExtensionMap p₀ ≫ b₃
  refine (mixedChartFamilyIso X n β Y cover m₃ Φ m₁ _ hcomp
    b₀ (p₁.vcomp b₁) τ₃ hτ₃ hτb₃ hτm₃ τ₁ hτ₁ hτb₁ hτm₁).elim fun w₀ hx => hx.elim fun κ hx => hx.elim fun j hx => ?_
  have hw := hx.1
  have hjr := hx.2.1
  have hjs := hx.2.2.1
  have hjt := hx.2.2.2
  refine (mixedChartReassoc m₃ Φ (sliceExtensionMap p₀) b₃ (m₁.vcomp (p₁.vcomp b₁)) w₀).elim fun w₁ hx =>
     hx.elim fun w hww => ?_
  have hcl := mixedChartClassifier (C := P.toSchPseudofunctor) (Z := N.toSchPseudofunctor) (D := B₁) (E := C₁) T ha (degreeStableMapProperty X n β)
    (stableMapObjectProperty Y.hom n) b₀ τ₃ hτ₃ Φ hG hS m₃ m₁ p₁ b₁ w₁
  have hcl₂ := hcl τ₁ hτ₁ hτb₁ hτm₁ s₁ c₁ q₁ e₁ hb₁ hct₁
  have hcl₃ := hcl₂ r₁ ψ act hi K F₁ mF hF₁
  have hcl₄ := hcl₃ tr l ht diag rig
    (fun x => (fib[u,⟨op x.base⟩].obj x.fiber).down.as) κ j
  have hcl₅ := hcl₄ (by
    intro x
    rw [(hww ⟨op x.base⟩ x.fiber).1]
    exact hw x)
  have hcl₆ := hcl₅ hjr hjs hjt
  have res := hcl₆ (fun x => coord ⟨op x.base⟩ x.fiber)
  refine res.elim fun t ht' => ?_
  refine Exists.intro b₁ (Exists.intro c₁ (Exists.intro e₁ ?_))
  refine Exists.intro b₃ (Exists.intro c₃ (Exists.intro e₃ ?_))
  refine Exists.intro w (Exists.intro t ?_)
  refine And.intro hb₁ (And.intro hct₁ (And.intro ?_ ?_))
  · intro V x
    refine ⟨(ht' V x).1, ?_⟩
    rw [(hww V x.snd).2.1, (hww V x.fst).2.2]
    exact (ht' V x).2
  have prod := mixedSectionProduct X n β g₃ Y cover hG hS (B₁ := B₁) (C₁ := C₁) (N := N) (P := P) p₁ q₁ s₁ hbase F₁ Φ m₁ m₃ u hp
  have prod₂ := prod p₀ hBG hBS hCG hCS F₃ hz
  have p31 := prod₂ b₁ c₁ e₁
  have p32 := p31 b₃ c₃
  dsimp only [StackOver.ofSlice] at p32
  have p33 := p32 e₃
  have p34 := p33 w
  have prod₃ := p34 hb₁ hct₁ hb₃ hct₃
  have prod₄ := prod₃ τ₁ τ₃ hτb₁ hF₁ hv₃ κ j
  have prod₅ := prod₄ (by
      intro x
      rw [(hww ⟨op x.base⟩ x.fiber).2.1, (hww ⟨op x.base⟩ x.fiber).1]
      exact hw x) hjr hjs hjt
  exact prod₅
end HodgeAtoms
