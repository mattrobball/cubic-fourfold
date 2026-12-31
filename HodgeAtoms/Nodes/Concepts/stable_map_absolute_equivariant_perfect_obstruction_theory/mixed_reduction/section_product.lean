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
/-- From the chartwise evaluation formulas and the identified family,
construct both Cartesian comparisons with a single common curve. -/
theorem mixedSectionProduct (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {U Q : Over S₀}
    [Flat U.hom] (g₃ : U ⟶ Q) [Flat g₃.left]
    (Y : Over Q.left) (cover : U ⊗ X.over ⟶ (Over.map Q.hom).obj Y) :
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
      (Φ : N.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
      (m₁ : P.toSchPseudofunctor ⟶ sliceExtension (degreeStableMapProperty X n β).fullsubcategory) (m₃ : StackInGroupoids.Hom P N)
      (u : StackInGroupoids.Hom P (schemeStack U.left))
      (_hp : IsTwoCartesian m₁ u M.toBase (schemeStackMap U.hom))
        (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n Q.left)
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
      (_hz : IsTwoCartesian m₃ u (p₃.vcomp B₃.toBase) (schemeStackMap g₃.left)),
    ∀ (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
      (b₃ : B₃.X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c₃ : C₃.X.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P.toSchPseudofunctor)
        (G := markedCurveStack.{0} n)) (m₃.vcomp (p₃.vcomp b₃)) (m₁.vcomp (p₁.vcomp b₁)))

      (_hb₁ : ∀ V, (fib[b₁,V].prod' fib[s₁,V]).IsEquivalence)
      (_hct₁ : ∀ V, (fib[c₁,V].prod' (fib[q₁,V] ⋙ fib[s₁,V])).IsEquivalence)
      (_hb₃ : ∀ V, (fib[b₃,V].prod' fib[B₃.toBase,V]).IsEquivalence)
      (_hct₃ : ∀ V, (fib[c₃,V].prod' fib[C₃.toBase,V]).IsEquivalence),
    let L := fun x : M.X.toSchPseudofunctor.CoGrothendieck =>
      MarkedCurveSections.familyOf (T := x.base) (fib[p₁.vcomp b₁,⟨op x.base⟩].obj x.fiber)
    let L' := fun x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck =>
      MarkedCurveSections.familyOf (T := x.base) (fib[sliceExtensionMap p₀ ≫ b₃,⟨op x.base⟩].obj x.fiber)
    let ξ := fun x => ((map m₁).obj x).fiber.1.fiber.obj.of.obj
    let ζ := fun x => ((map (m₃ ≫ Φ)).obj x).fiber.1.fiber.obj.of.obj
    ∀ (τ₁ : ∀ x, (L x).space.left.obj ≅ yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
      (τ₃ : ∀ x, (L' x).space.left.obj ≅ yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
      (_hτb₁ : ∀ x, (τ₁ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫
        eqToHom x.fiber.2) = (L x).space.hom.hom)
      (_hF₁ : ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩)
        (c : C₁.toSchPseudofunctor.obj ⟨op T⟩)
        (i : fib[p₁,⟨op T⟩].obj x ≅ fib[q₁,⟨op T⟩].obj c),
        (fib[F₁,⟨op T⟩].obj ⟨x,c,i⟩).down.as =
          yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) (cellAt e₁.inv ⟨op T⟩ c ≫
              fib[b₁,⟨op T⟩].map i.inv)).left.hom ≫ (τ₁ ⟨T,x⟩).hom) ≫
          x.1.fiber.obj.of.obj.map ≫ pullback.fst X.structureMap x.1.base.hom)
      (_hv₃ : ∀ (T : Scheme.{0}) (x : N.toSchPseudofunctor.obj ⟨op T⟩)
        (c : C₃.X.toSchPseudofunctor.obj ⟨op T⟩)
        (i : fib[p₃,⟨op T⟩].obj x ≅ fib[q₃,⟨op T⟩].obj c),
        (fib[F₃,⟨op T⟩].obj ⟨x,c,i⟩).down.as =
          yoneda.preimage ((fib[c₃,⟨op T⟩].obj c).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) (cellAt e₃.inv ⟨op T⟩ c ≫
              fib[b₃,⟨op T⟩].map i.inv)).left.hom ≫ (τ₃ ⟨T,fib[Φ,⟨op T⟩].obj x⟩).hom) ≫
          (fib[Φ,⟨op T⟩].obj x).1.fiber.obj.of.obj.map ≫ pullback.fst Y.hom (fib[Φ,⟨op T⟩].obj x).1.base.hom)
      (κ : ∀ x, (ζ x).curve.total ⟶ (ξ x).curve.total)
      (j : ∀ x, (ξ x).curve.total ⟶ (U ⊗ X.over).left)
      (_hw : ∀ x : P.toSchPseudofunctor.CoGrothendieck,
        (MarkedCurveSections.familyHom (T := x.base) (cellAt w.hom ⟨op x.base⟩ x.fiber)).left.hom ≫
          (τ₁ ((map m₁).obj x)).hom = (τ₃ ((map (m₃ ≫ Φ)).obj x)).hom ≫ yoneda.map (κ x))
      (_hjr : ∀ x, j x ≫ (fst U X.over).left = (ξ x).curve.toBase ≫ eqToHom ((map m₁).obj x).fiber.2 ≫
        (fib[u,⟨op x.base⟩].obj x.fiber).down.as)
      (_hjs : ∀ x, j x ≫ (snd U X.over).left = (ξ x).map ≫ pullback.fst X.structureMap ((map m₁).obj x).fiber.1.base.hom)
      (_hjt : ∀ x, (ζ x).map ≫ pullback.fst Y.hom ((map (m₃ ≫ Φ)).obj x).fiber.1.base.hom =
        κ x ≫ j x ≫ cover.left),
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
  intro hG hS M B₁ C₁ N P p₁ q₁ s₁ hbase F₁ Φ m₁ m₃ u hp p₀ hBG hBS hCG hCS B₃ C₃ p₃ q₃ UU
    F₃ hz b₁ c₁ e₁ b₃ c₃ e₃ w hb₁ hct₁ hb₃ hct₃ L L' ξ ζ τ₁ τ₃ hτb₁ hF₁ hv₃ κ j hw hjr hjs hjt
  have := degreeStableMapProperty_isClosed X n β
  have := stableMapObjectProperty_isClosed Y.hom n
  refine (exists_curveStack_product n U.left).elim fun B₂ hx =>
    hx.elim fun C₂ hx => hx.elim fun b₂ hx => hx.elim fun s₂ hx => hx.elim fun c₂ hx => hx.elim fun t₂ hx => hx.elim fun q₂ hx => hx.elim fun e₂ hx => hx.elim fun hb₂ hx => hx.elim fun hct₂ f₂ => ?_

  refine Exists.intro B₂ (Exists.intro C₂ (Exists.intro s₂ (Exists.intro t₂ (Exists.intro q₂ (And.intro f₂ ?_)))))

  rw [hbase] at hp
  refine (exists_squareComparison_of_isTwoCartesian hp).elim fun ρ₁' hρ₁' => ?_
  refine (exists_squareComparison_of_isTwoCartesian hz).elim fun ρ₃ hM₃ => ?_
  have hs : IsPullback (snd U X.over).left (fst U X.over).left X.structureMap U.hom :=
    (IsPullback.of_hasPullback U.hom X.over.hom).flip
  exact exists_common_sectionCube (B₃ := B₃.X) (C₃ := C₃.X) (M₃ := N) (M₁ := M.X)
    U.hom g₃.left b₁ s₁ hb₁ c₁ (q₁.vcomp s₁) hct₁ q₁ e₁ ⟨Iso.refl _⟩
    b₂ s₂ hb₂ c₂ t₂ hct₂ q₂ e₂ f₂ b₃ B₃.toBase hb₃ c₃ C₃.toBase hct₃ q₃ e₃
    ⟨eqToIso (sliceExtensionMap_comp_sliceToBase _)⟩ u p₁ m₁ ρ₁' hρ₁' F₁
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.curve.total)
    (fun T a => (τ₁ ⟨T, a⟩).hom)
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.map ≫ pullback.fst X.structureMap _) hF₁
    p₃ m₃ ρ₃ hM₃ F₃ (fun T a => (fib[Φ,⟨op T⟩].obj a).1.fiber.obj.of.obj.curve.total)
    (fun T a => (τ₃ ⟨T, fib[Φ,⟨op T⟩].obj a⟩).hom)
    (fun T a => (fib[Φ,⟨op T⟩].obj a).1.fiber.obj.of.obj.map ≫ pullback.fst Y.hom _)
    hv₃ w (fun T y => κ ⟨T, y⟩)
    (fun T y => hw ⟨T,y⟩)
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.curve.toBase ≫ eqToHom (show (sliceExtension
        (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩ from a).2)
    (fun T a => hτb₁ ⟨T, a⟩) (fst U X.over).left (snd U X.over).left cover.left
    (fun _ _ h h' => hs.hom_ext h' h) (fun T y => j ⟨T, y⟩)
    (fun T y => (hjr ⟨T, y⟩).trans (Category.assoc _ _ _).symm)
    (fun T y => (hjs ⟨T, y⟩).symm) (fun T y => hjt ⟨T, y⟩)

end HodgeAtoms
