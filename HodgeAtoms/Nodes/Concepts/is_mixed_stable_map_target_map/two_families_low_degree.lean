module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.two_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.roof_low_degree

/-! # The low degree conditions for two families with the same curves

Two families of maps from curves have a common base change over which they come from one map. Then
the low degree conditions on the obstruction complex pass from the first family to the second. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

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

set_option cleanup.letToHave false in
/-- For `a = 1, 3` let `B_a` and `C_a` be the stack of curves over `S_a` and its universal curve,
and let `M_a` have a family of curves with a target map `F_a` to a smooth `Y_a ⟶ S_a`. Suppose `M₁`
and `M₃` have a common flat base change `P`, over which the curves are the same and the two maps
come from maps to `W`, the common base change of `Y₁` and `Y₃`. If the obstruction complex of the
first square maps to the cotangent complex by an isomorphism on `H⁰` and an epimorphism on `H⁻¹`,
and `P ⟶ M₃` is smooth and surjective, then so does the obstruction complex of the third square. -/
theorem stableMapObstructionComplexWith_lowDegree_of_two_families {n : ℕ}
    {Y₁ S₁ Y₃ S₃ W S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₃ : Y₃ ⟶ S₃) [Smooth y₁] [Smooth y₃]
    (r : W ⟶ S₂) (s : W ⟶ Y₁) (t : W ⟶ Y₃) (g₁ : S₂ ⟶ S₁) (g₃ : S₂ ⟶ S₃) [Flat g₁] [Flat g₃]
    (hs : IsPullback s r y₁ g₁) (ht : IsPullback t r y₃ g₃)
    {B₁ B₂ B₃ C₁ C₂ C₃ M₁ M₃ P : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₃ : IsDeligneMumford M₃) (hP : IsDeligneMumford P)
    (hAB₁ : IsAlgebraicStack B₁) (hAB₃ : IsAlgebraicStack B₃)
    (hAC₁ : IsAlgebraicStack C₁) (hAC₃ : IsAlgebraicStack C₃)
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₁ : StackInGroupoids.Hom B₁ (schemeStack S₁))
    (hB₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₁ : StackInGroupoids.Hom C₁ (schemeStack S₁))
    (hC₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod' fib[t₁,T]).IsEquivalence)
    (q₁ : StackInGroupoids.Hom C₁ B₁)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₁ : Nonempty (Cell(C₁, schemeStack S₁; q₁ ≫ s₁, t₁)))
    (b₂ : B₂.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₂ : StackInGroupoids.Hom B₂ (schemeStack S₂))
    (hB₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (c₂ : C₂.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₂ : StackInGroupoids.Hom C₂ (schemeStack S₂))
    (hC₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₂,T].prod' fib[t₂,T]).IsEquivalence)
    (q₂ : StackInGroupoids.Hom C₂ B₂)
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₂ : Nonempty (Cell(C₂, schemeStack S₂; q₂ ≫ s₂, t₂)))
    (b₃ : B₃.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₃ : StackInGroupoids.Hom B₃ (schemeStack S₃))
    (hB₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₃,T].prod' fib[s₃,T]).IsEquivalence)
    (c₃ : C₃.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₃ : StackInGroupoids.Hom C₃ (schemeStack S₃))
    (hC₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₃,T].prod' fib[t₃,T]).IsEquivalence)
    (q₃ : StackInGroupoids.Hom C₃ B₃)
    (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₃ : Nonempty (Cell(C₃, schemeStack S₃; q₃ ≫ s₃, t₃)))
    (u : StackInGroupoids.Hom P (schemeStack S₂))
    (p₁ : StackInGroupoids.Hom M₁ B₁) (m₁ : StackInGroupoids.Hom P M₁)
    (ρ₁ : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, u ≫ schemeStackMap g₁))
    (hM₁' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[u,T]
      fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
      fib[schemeStackMap g₁,T] cell[ρ₁,T]).IsEquivalence)
    (F₁ : StackInGroupoids.Hom (twoFibreProductStack p₁ q₁) (schemeStack Y₁))
    (Z₁ : ∀ T : Scheme.{0}, M₁.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z₁ T a))
    (v₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T a ⟶ Y₁)
    (hF₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₁.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₁,⟨op T⟩].obj a ≅ fib[q₁,⟨op T⟩].obj c),
      (fib[F₁,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ₁ T a) ≫ v₁ T a)
    (p₃ : StackInGroupoids.Hom M₃ B₃) (m₃ : StackInGroupoids.Hom P M₃)
    (ρ₃ : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, u ≫ schemeStackMap g₃))
    (hM₃' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[u,T]
      fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
      fib[schemeStackMap g₃,T] cell[ρ₃,T]).IsEquivalence)
    (F₃ : StackInGroupoids.Hom (twoFibreProductStack p₃ q₃) (schemeStack Y₃))
    (Z₃ : ∀ T : Scheme.{0}, M₃.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₃,⟨op T⟩].obj (fib[p₃,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z₃ T a))
    (v₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩), Z₃ T a ⟶ Y₃)
    (hF₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₃.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₃,⟨op T⟩].obj a ≅ fib[q₃,⟨op T⟩].obj c),
      (fib[F₃,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₃,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₃.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₃,⟨op T⟩].map j.inv)).left.hom ≫ τ₃ T a) ≫ v₃ T a)
    (w : (m₃ ≫ p₃ : P.toSchPseudofunctor ⟶ B₃.toSchPseudofunctor) ≫ b₃ ≅
      (m₁ ≫ p₁ : P.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor) ≫ b₁)
    (κ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      Z₃ T (fib[m₃,⟨op T⟩].obj y) ⟶ Z₁ T (fib[m₁,⟨op T⟩].obj y))
    (hκ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyHom (T := T) ((w.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫
        τ₁ T (fib[m₁,⟨op T⟩].obj y) = τ₃ T (fib[m₃,⟨op T⟩].obj y) ≫ yoneda.map (κ T y))
    (π₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T a ⟶ T)
    (hπ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      τ₁ T a ≫ yoneda.map (π₁ T a) = (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.hom.hom)
    (j : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      Z₁ T (fib[m₁,⟨op T⟩].obj y) ⟶ W)
    (hjr : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      j T y ≫ r = π₁ T (fib[m₁,⟨op T⟩].obj y) ≫ (fib[u,⟨op T⟩].obj y).down.as)
    (hjs : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      v₁ T (fib[m₁,⟨op T⟩].obj y) = j T y ≫ s)
    (hjt : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      v₃ T (fib[m₃,⟨op T⟩].obj y) = κ T y ≫ j T y ≫ t)
    (hq₁ : IsRepresentableWith (HoldsViaSome @Flat) q₁)
    (hU₁ : IsDeligneMumford (twoFibreProductStack p₁ q₁))
    (hU₃ : IsDeligneMumford (twoFibreProductStack p₃ q₃))
    (hρ₁ : IsRepresentableWith (F := (twoFibreProductStack p₁ q₁).toSchPseudofunctor)
      (G := C₁.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C₁; p₁, q₁])
    (hρ₃ : IsRepresentableWith (F := (twoFibreProductStack p₃ q₃).toSchPseudofunctor)
      (G := C₃.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C₃; p₃, q₃])
    (eF₁ : Cell(twoFibreProductStack p₁ q₁, schemeStack S₁;
      F₁.vcomp (schemeStackMap y₁), after₂[C₁; p₁, q₁; t₁]))
    (eF₃ : Cell(twoFibreProductStack p₃ q₃, schemeStack S₃;
      F₃.vcomp (schemeStackMap y₃), after₂[C₃; p₃, q₃; t₃]))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₁ q₁) (S := M₁)
      pr₁[M₁; p₁, q₁])
    (hc₃ : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₃ q₃) (S := M₃)
      pr₁[M₃; p₃, q₃])
    (hm₃ : SmoothSurjectiveDMStackHom hP hM₃ m₃)
    (H₁ : StableMapObstructionComplexWith (U := twoFibreProductStack p₁ q₁) y₁ p₁ q₁
        pr₁[M₁; p₁, q₁] pr₂[C₁; p₁, q₁]
      (twoFibreProductComm.{0, 1} p₁ q₁) hM₁ hU₁ hAB₁ hAC₁ hρ₁ t₁ F₁ eF₁ system hc₁
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ)))
    (H₃ : StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) y₃ p₃ q₃
        pr₁[M₃; p₃, q₃] pr₂[C₃; p₃, q₃]
      (twoFibreProductComm.{0, 1} p₃ q₃) hM₃ hU₃ hAB₃ hAC₃ hρ₃ t₃ F₃ eF₃ system hc₃
      (fun condition => ∀ a a' aS, condition a a' aS) (fun _ _ _ _ => True)) :
    StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) y₃ p₃ q₃
        pr₁[M₃; p₃, q₃] pr₂[C₃; p₃, q₃]
      (twoFibreProductComm.{0, 1} p₃ q₃) hM₃ hU₃ hAB₃ hAC₃ hρ₃ t₃ F₃ eF₃ system hc₃
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₃]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₃]) (-1)).map φ)) := by
  obtain ⟨p₂, i₁, k₁, z₁, d₁, i₃, k₃, z₃, d₃, F₂, -, ⟨hi₁, hk₁, ⟨eh₁⟩, hz₁, hd₁, ⟨eT₁⟩⟩,
    ⟨hi₃, hk₃, ⟨eh₃⟩, hz₃, hd₃, ⟨eT₃⟩⟩, ⟨eF₂⟩⟩ :=
    exists_common_targetMap_baseChange g₁ g₃ b₁ s₁ hB₁ c₁ t₁ hC₁ q₁ e₁ f₁ b₂ s₂ hB₂ c₂ t₂ hC₂ q₂ e₂
      f₂ b₃ s₃ hB₃ c₃ t₃ hC₃ q₃ e₃ f₃ u p₁ m₁ ρ₁ hM₁' F₁ Z₁ τ₁ v₁ hF₁ p₃ m₃ ρ₃ hM₃' F₃ Z₃ τ₃ v₃ hF₃ w
      κ hκ π₁ hπ r s t (fun a a' h h' => hs.hom_ext h' h) j hjr hjs hjt
  exact stableMapObstructionComplexWith_lowDegree_of_roof y₁ y₃ r s t g₁ g₃ hs ht hM₁ hM₃ hP hAB₁
    hAB₃ hAC₁ hAC₃ p₁ q₁ p₂ q₂ p₃ q₃ hU₁ hU₃ hρ₁ hρ₃ hq₁ t₁ t₂ t₃ F₁ F₂ F₃ eF₁ eF₂ eF₃ system hc₁ hc₃
    m₁ i₁ k₁ z₁ d₁ hi₁ hk₁ hz₁ hd₁ eh₁ eT₁ m₃ i₃ k₃ z₃ d₃ hi₃ hk₃ hz₃ hd₃ eh₃ eT₃ hm₃ H₁ H₃

end HodgeAtoms.Stack
