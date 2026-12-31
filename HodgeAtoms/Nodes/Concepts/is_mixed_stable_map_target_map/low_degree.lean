module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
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

/-! # The low degree conditions for a family of stable maps

Let `Φ` be a family of stable maps to `Y ⟶ Q` on a stack `N`. Suppose that after a smooth surjective
base change `U ⟶ Q` the target becomes `W = U ×_Q Y = U × X` for a smooth projective complex variety
`X`, and the family comes from the stack of stable maps of degree `β` to `X`. Then the obstruction
complex of `Φ` maps to the cotangent complex by an isomorphism on `H⁰` and an epimorphism on
`H⁻¹`, because this holds for `X`. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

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
local notation "pr₁[" M ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) M)
local notation "pr₂[" C ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) C)
local notation "after₂[" C ";" p "," q ";" h "]" => Pseudofunctor.StrongTrans.vcomp
  (F := StackInGroupoids.toSchPseudofunctor (twoFibreProductStack p q))
  (G := StackInGroupoids.toSchPseudofunctor C) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q) h

/-- The first map of a Cartesian square over a smooth surjective map of schemes is smooth and
surjective, and its source is Deligne–Mumford when its target is. -/
private theorem smoothSurjective_of_squareComparison {N P : StackInGroupoids.{0}}
    {U Q : Scheme.{0}} (g : U ⟶ Q) [Smooth g] [Surjective g] (hN : IsDeligneMumford N)
    (f : StackInGroupoids.Hom N (schemeStack Q)) (u : StackInGroupoids.Hom P (schemeStack U))
    (m : StackInGroupoids.Hom P N) (ρ : Cell(P, schemeStack Q; m ≫ f, u ≫ schemeStackMap g))
    (H : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m,T] fib[u,T]
      fib[f,T] fib[schemeStackMap g,T] cell[ρ,T]).IsEquivalence) :
    ∃ hP : IsDeligneMumford P, SmoothSurjectiveDMStackHom hP hN m := by
  obtain ⟨sq, -⟩ := exists_squareAt_of_squareComparison f u m (schemeStackMap g) ρ H
  have hsq : IsTwoCartesian m u f (schemeStackMap g) :=
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  have h₁ : IsRepresentableWith (HoldsViaSome @Smooth) m :=
    isRepresentableWith_fst_of_isTwoCartesian hsq
      (schemeMap_isRepresentableWith (P := @Smooth) g inferInstance)
  have h₂ : IsRepresentableWith (HoldsViaSome @Surjective) m :=
    isRepresentableWith_fst_of_isTwoCartesian hsq
      (schemeMap_isRepresentableWith (P := @Surjective) g inferInstance)
  have h₀ : IsRepresentableWith (fun _ _ _ => True) m := h₁.representable
  have hP : IsDeligneMumford P := isDeligneMumford_of_representable m h₀ hN
  exact ⟨hP, (smoothSurjectiveDMStackHom_representable_agreement hP hN m h₀).mpr ⟨h₀, h₁, h₂⟩⟩

/-- Moving the brackets in an isomorphism of composites of maps does not change its values. -/
private theorem exists_iso_reassoc {P N E B M B' G : SchPseudofunctor.{0}} (m : P ⟶ N) (φ : N ⟶ E)
    (p : E ⟶ B) (b : B ⟶ G) (m' : P ⟶ M) (p' : M ⟶ B') (b' : B' ⟶ G)
    (w : (m ≫ φ) ≫ p ≫ b ≅ m' ≫ p' ≫ b') :
    ∃ w' : (m ≫ φ ≫ p) ≫ b ≅ (m' ≫ p') ≫ b', ∀ (T : Scheme.{0}) (y : P.obj ⟨op T⟩),
      (w'.hom.as.app ⟨op T⟩).toNatTrans.app y = (w.hom.as.app ⟨op T⟩).toNatTrans.app y := by
  refine ⟨whiskerRightIso (α_ m φ p).symm b ≪≫ α_ (m ≫ φ) p b ≪≫ w ≪≫ (α_ m' p' b').symm,
    fun T y => ?_⟩
  have h1 : ((whiskerRightIso (α_ m φ p).symm b ≪≫ α_ (m ≫ φ) p b ≪≫ w ≪≫
      (α_ m' p' b').symm).hom.as.app ⟨op T⟩).toNatTrans.app y = fib[b,⟨op T⟩].map (𝟙 _) ≫
        𝟙 _ ≫ (w.hom.as.app ⟨op T⟩).toNatTrans.app y ≫ 𝟙 _ := rfl
  refine h1.trans ?_
  refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ?_
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))

set_option cleanup.letToHave false in
/-- Let `X` be a smooth projective complex variety and `M` the stack of its stable maps of degree
`β`. There is a normalized trace `system` with the following property. Let `Φ` be a family of stable
maps to `Y ⟶ Q` on `N`, with target map `F₃`, and let `P` be the base change of `N` along a smooth
surjective map `g₃ : U ⟶ Q` and of `M` along `U ⟶ Spec ℂ`. Suppose `W` is the base change of `Y` and
of `X` to `U`, the two families of curves over `P` are isomorphic by `κ`, and the two maps come from
maps to `W`. If the obstruction complex of the square of `Φ` is defined with this trace, then it maps
to the cotangent complex by an isomorphism on `H⁰` and an epimorphism on `H⁻¹`. -/
theorem exists_trace_mixed_lowDegree (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    [hClosed : (degreeStableMapProperty X n β).IsClosedUnderMapObj]
    (hG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((degreeStableMapProperty X n β).fullsubcategory.obj ⟨V⟩))
    (hS : (degreeStableMapProperty X n β).fullsubcategory.IsStack (Scheme.fppfTopology.over S₀)) :
    ∃ (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr),
      IsNormalizedSchemeTraceFamily tr ∧
      ∀ {Q U W : Scheme.{0}} (Y : Over Q) [Smooth Y.hom]
        [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj]
        (g₃ : U ⟶ Q) [Smooth g₃] [Surjective g₃] (g₁ : U ⟶ S₀) [Flat g₁]
        (r : W ⟶ U) (s : W ⟶ X.scheme) (t : W ⟶ Y.left)
        (_ : IsPullback s r X.structureMap g₁) (_ : IsPullback t r Y.hom g₃)
        {N P : StackInGroupoids.{0}}
        (Φ : N.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
        (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n Q)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n Q ≅
          forgetfulMorphism Y.hom n)
        (hBG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid ((prestableCurveStack n Q).obj ⟨V⟩))
        (hBS : (prestableCurveStack n Q).IsStack (Scheme.fppfTopology.over Q))
        (hCG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over Q).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over Q).IsStack (Scheme.fppfTopology.over Q)),
        let B₃ := (StackOver.ofSlice (prestableCurveStack n Q) hBG hBS).X
        let C₃ := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over Q) hCG hCS).X
        let p₃ : StackInGroupoids.Hom N B₃ := Φ ≫ sliceExtensionMap p₀
        let q₃ : StackInGroupoids.Hom C₃ B₃ :=
          sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver Q)
        ∀ (F₃ : StackInGroupoids.Hom (twoFibreProductStack p₃ q₃) (schemeStack Y.left))
        (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F₃)
        (u : StackInGroupoids.Hom P (schemeStack U))
        (m₁ : StackInGroupoids.Hom P
          (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).X)
        (ρ₁ : Cell(P, schemeStack S₀;
          m₁ ≫ (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).toBase,
          u ≫ schemeStackMap g₁))
        (_ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[u,T]
          fib[(StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).toBase,T]
          fib[schemeStackMap g₁,T] cell[ρ₁,T]).IsEquivalence)
        (m₃ : StackInGroupoids.Hom P N)
        (f₃ : StackInGroupoids.Hom N (schemeStack Q))
        (_ : Nonempty (Cell(N, schemeStack Q; p₃ ≫ sliceToBase (prestableCurveStack n Q), f₃)))
        (ρ₃ : Cell(P, schemeStack Q; m₃ ≫ f₃, u ≫ schemeStackMap g₃))
        (_ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[u,T]
          fib[f₃,T] fib[schemeStackMap g₃,T] cell[ρ₃,T]).IsEquivalence)
        (h₃ : ∀ x, ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙
          sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)).obj x).base.left =
            x.base)
        (h₁ : ∀ x, ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
          (degreeStableMapProperty X n β).fullsubcategory).obj x).base.left = x.base)
        (κ : ∀ x, ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙
            sliceExtensionTotalComparison
              (stableMapSlicePseudofunctor Y.hom n)).obj x).fiber.obj.of.obj.curve.total ≅
          ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
            (degreeStableMapProperty X n β).fullsubcategory).obj x).fiber.obj.of.obj.curve.total)
        (_ : MarkedMapTotalCurveNatural (stableMapObjectProperty Y.hom n)
          (degreeStableMapProperty X n β) _ _ κ)
        (_ : ∀ x, (κ x).hom ≫ ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
            (degreeStableMapProperty X n β).fullsubcategory).obj x).fiber.obj.of.obj.curve.toBase =
          ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙ sliceExtensionTotalComparison
            (stableMapSlicePseudofunctor Y.hom n)).obj x).fiber.obj.of.obj.curve.toBase ≫
              eqToHom ((h₃ x).trans (h₁ x).symm))
        (_ : ∀ x i, ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙ sliceExtensionTotalComparison
            (stableMapSlicePseudofunctor Y.hom n)).obj x).fiber.obj.of.obj.curve.marking i ≫
              (κ x).hom = eqToHom ((h₃ x).trans (h₁ x).symm) ≫
          ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
            (degreeStableMapProperty X n β).fullsubcategory).obj
              x).fiber.obj.of.obj.curve.marking i)
        (_ : ∀ x : P.toSchPseudofunctor.CoGrothendieck,
          ∃ j : ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
              (degreeStableMapProperty X n β).fullsubcategory).obj
                x).fiber.obj.of.obj.curve.total ⟶ W,
            j ≫ r = ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
              (degreeStableMapProperty X n β).fullsubcategory).obj
                x).fiber.obj.of.obj.curve.toBase ≫
                  eqToHom (h₁ x) ≫ (fib[u,⟨op x.base⟩].obj x.fiber).down.as ∧
            j ≫ s = ((Pseudofunctor.CoGrothendieck.map m₁ ⋙ sliceExtensionTotalComparison
              (degreeStableMapProperty X n β).fullsubcategory).obj x).fiber.obj.of.obj.map ≫
                pullback.fst X.structureMap ((Pseudofunctor.CoGrothendieck.map m₁ ⋙
                  sliceExtensionTotalComparison
                    (degreeStableMapProperty X n β).fullsubcategory).obj x).base.hom ∧
            ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙ sliceExtensionTotalComparison
              (stableMapSlicePseudofunctor Y.hom n)).obj x).fiber.obj.of.obj.map ≫
                pullback.fst Y.hom ((Pseudofunctor.CoGrothendieck.map (m₃ ≫ Φ) ⋙
                  sliceExtensionTotalComparison
                    (stableMapSlicePseudofunctor Y.hom n)).obj x).base.hom = (κ x).hom ≫ j ≫ t)
        (hN : IsDeligneMumford N) (hU : IsDeligneMumford (twoFibreProductStack p₃ q₃))
        (hB : IsAlgebraicStack B₃) (hC : IsAlgebraicStack C₃)
        (hρ : IsRepresentableWith (F := (twoFibreProductStack p₃ q₃).toSchPseudofunctor)
      (G := C₃.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C₃; p₃, q₃])
        (h : StackInGroupoids.Hom C₃ (schemeStack Q))
        (_ : Nonempty (Cell(C₃, schemeStack Q;
          sliceToBase ((universalPrestableCurve.{0} n).over Q), h)))
        (eF₃ : Cell(twoFibreProductStack p₃ q₃, schemeStack Q;
          F₃.vcomp (schemeStackMap Y.hom), after₂[C₃; p₃, q₃; h]))
        (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₃ q₃) (S := N) pr₁[N; p₃, q₃]),
        StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) Y.hom p₃ q₃
        pr₁[N; p₃, q₃] pr₂[C₃; p₃, q₃]
          (twoFibreProductComm.{0, 1} p₃ q₃) hN hU hB hC hρ h F₃ eF₃ system hc
          (fun condition => ∀ a a' aS, condition a a' aS) (fun _ _ _ _ => True) →
        StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) Y.hom p₃ q₃
        pr₁[N; p₃, q₃] pr₂[C₃; p₃, q₃]
          (twoFibreProductComm.{0, 1} p₃ q₃) hN hU hB hC hρ h F₃ eF₃ system hc
          (fun condition => ∀ a a' aS, condition a a' aS)
          (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[N]) 0).map φ) ∧
            Epi ((DerivedCategory.homologyFunctor (Mod[N]) (-1)).map φ)) := by
  obtain ⟨B₁, C₁, b₁, s₁, c₁, t₁, q₁, e₁, p₁, τ₁, hM₁, hU₁, hB₁, hC₁, F₁, eF₁, hρ₁, tr, system,
    hc₁, hb₁, hct₁, f₁, ⟨w₁⟩, hq₁, hτ₁, hτb₁, hτm₁, hF₁, htr, H₁⟩ :=
    exists_absoluteSquare_lowDegree X n β hG hS
  refine ⟨tr, system, htr, ?_⟩
  intro Q U W Y _ _ g₃ _ _ g₁ _ r s t hs ht N P Φ p₀ mp hBG hBS hCG hCS B₃ C₃ p₃ q₃ F₃ hF₃ u m₁ ρ₁
    hM₁' m₃ f₃ w₃ ρ₃ hM₃ h₃ h₁ κ hκ hκb hκm hj hN hU hB hC hρ h eh eF₃ hc H₃
  obtain ⟨w₃⟩ := w₃
  obtain ⟨eh⟩ := eh
  obtain rfl := hom_schemeStack_eq_of_iso (X := N) w₃
  obtain rfl := hom_schemeStack_eq_of_iso (X := C₃) eh
  obtain ⟨b₃, c₃, e₃, τ₃, hb₃, hct₃, hτ₃, hτb₃, hτm₃, hv₃⟩ := exists_mixedTarget_values Y n p₀ mp
  obtain ⟨B₂, C₂, b₂, s₂, c₂, t₂, q₂, e₂, hb₂, hct₂, f₂⟩ := exists_curveStack_product n U
  -- The Cartesian square over the structure map of the stack of curves.
  have sq₁ : ∀ f : StackInGroupoids.Hom (StackOver.ofSlice
      (degreeStableMapProperty X n β).fullsubcategory hG hS).X (schemeStack S₀),
      f = (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).toBase →
      ∃ ρ : Cell(P, schemeStack S₀; m₁ ≫ f, u ≫ schemeStackMap g₁),
        ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[u,T] fib[f,T]
          fib[schemeStackMap g₁,T] cell[ρ,T]).IsEquivalence := by
    rintro f rfl
    exact ⟨ρ₁, hM₁'⟩
  obtain ⟨ρ₁', hρ₁'⟩ := sq₁ _ (hom_schemeStack_eq_of_iso (X := (StackOver.ofSlice
    (degreeStableMapProperty X n β).fullsubcategory hG hS).X) w₁)
  obtain ⟨hP, hm₃⟩ := smoothSurjective_of_squareComparison g₃ hN _ u m₃ ρ₃ hM₃
  have hf₃ : Nonempty (Cell(C₃, schemeStack Q; q₃ ≫ sliceToBase (prestableCurveStack n Q),
      sliceToBase ((universalPrestableCurve.{0} n).over Q))) :=
    ⟨eqToIso (sliceExtensionMap_comp_sliceToBase _)⟩
  -- The curves of the two families over `P` are the same.
  obtain ⟨w, hw⟩ := exists_familyCurve_iso (stableMapObjectProperty Y.hom n)
    (degreeStableMapProperty X n β) (sliceExtensionMap p₀ ≫ b₃) _ τ₃ hτ₃ hτb₃ hτm₃ τ₁ hτ₁
    hτb₁ hτm₁ (m₃ ≫ Φ) m₁ h₃ h₁ κ hκ hκb hκm
  obtain ⟨w', hw'⟩ := exists_iso_reassoc (P := P.toSchPseudofunctor) (N := N.toSchPseudofunctor) m₃ Φ
    (sliceExtensionMap p₀) b₃ m₁ p₁ b₁ w
  choose j hjr hjs hjt using fun x => hj x
  exact stableMapObstructionComplexWith_lowDegree_of_two_families (B₃ := B₃) (C₃ := C₃) (M₃ := N)
    (M₁ := (StackOver.ofSlice (degreeStableMapProperty X n β).fullsubcategory hG hS).X)
    X.structureMap Y.hom r s t g₁ g₃ hs ht hM₁ hN hP hB₁ hB hC₁ hC
    b₁ s₁ hb₁ c₁ t₁ hct₁ q₁ e₁ f₁ b₂ s₂ hb₂ c₂ t₂ hct₂ q₂ e₂ f₂ b₃
    (sliceToBase (prestableCurveStack n Q)) hb₃ c₃
    (sliceToBase ((universalPrestableCurve.{0} n).over Q)) hct₃ q₃ e₃ hf₃ u p₁ m₁ ρ₁' hρ₁' F₁
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.curve.total)
    (fun T a => (τ₁ ⟨T, a⟩).hom)
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.map ≫ pullback.fst X.structureMap _) hF₁
    p₃ m₃ ρ₃ hM₃ F₃ (fun T a => (fib[Φ,⟨op T⟩].obj a).1.fiber.obj.of.obj.curve.total)
    (fun T a => (τ₃ ⟨T, fib[Φ,⟨op T⟩].obj a⟩).hom)
    (fun T a => (fib[Φ,⟨op T⟩].obj a).1.fiber.obj.of.obj.map ≫ pullback.fst Y.hom _)
    (hv₃ Φ F₃ hF₃) w' (fun T y => (κ ⟨T, y⟩).hom)
    (fun T y => (congrArg (fun r => (MarkedCurveSections.familyHom (T := T) r).left.hom ≫
      (τ₁ ⟨T, fib[m₁,⟨op T⟩].obj y⟩).hom) (hw' T y)).trans (hw T y))
    (fun T a => (show (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩
      from a).1.fiber.obj.of.obj.curve.toBase ≫ eqToHom (show (sliceExtension
        (degreeStableMapProperty X n β).fullsubcategory).obj ⟨op T⟩ from a).2)
    (fun T a => hτb₁ ⟨T, a⟩) (fun T y => j ⟨T, y⟩)
    (fun T y => (hjr ⟨T, y⟩).trans (Category.assoc _ _ _).symm)
    (fun T y => (hjs ⟨T, y⟩).symm) (fun T y => hjt ⟨T, y⟩) hq₁ hU₁ hU hρ₁ hρ eF₁ eF₃ system hc₁ hc
    hm₃ H₁ H₃

end HodgeAtoms
