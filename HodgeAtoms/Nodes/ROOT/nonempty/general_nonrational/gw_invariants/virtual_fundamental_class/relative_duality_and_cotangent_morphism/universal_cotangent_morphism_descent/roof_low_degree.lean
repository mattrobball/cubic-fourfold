module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.squares_low_degree

/-! # Comparing two squares through a common base change

Two families of curves with target maps become the same family with the same target map after base
change. If the composite cotangent morphism of the first one is invertible on `H⁰` and surjective on
`H⁻¹`, then so is that of the second one, when its base change is smooth and surjective. -/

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
/-- For `a = 1, 3` let a family of curves `C_a ⟶ B_a`, a map `M_a ⟶ B_a` and a target map `F_a` on
the 2-fibre product be given. Let `P`, `B`, `C` and `F` be common flat base changes of these data,
where `P ⟶ M₃` is smooth and surjective. If the obstruction complex of the first square maps to the
cotangent complex by an isomorphism on `H⁰` and an epimorphism on `H⁻¹`, then so does the
obstruction complex of the third square. -/
theorem stableMapObstructionComplexWith_lowDegree_of_roof
    {Y₁ S₁ Y₃ S₃ W S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₃ : Y₃ ⟶ S₃) [Smooth y₁] [Smooth y₃]
    (r : W ⟶ S₂) (s : W ⟶ Y₁) (t : W ⟶ Y₃) (g₁ : S₂ ⟶ S₁) (g₃ : S₂ ⟶ S₃) [Flat g₁] [Flat g₃]
    (hs : IsPullback s r y₁ g₁) (ht : IsPullback t r y₃ g₃)
    {M₁ M₃ P B₁ B₂ B₃ C₁ C₂ C₃ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₃ : IsDeligneMumford M₃) (hP : IsDeligneMumford P)
    (hB₁ : IsAlgebraicStack B₁) (hB₃ : IsAlgebraicStack B₃)
    (hC₁ : IsAlgebraicStack C₁) (hC₃ : IsAlgebraicStack C₃)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom P B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (p₃ : StackInGroupoids.Hom M₃ B₃) (q₃ : StackInGroupoids.Hom C₃ B₃)
    (hU₁ : IsDeligneMumford (twoFibreProductStack p₁ q₁))
    (hU₃ : IsDeligneMumford (twoFibreProductStack p₃ q₃))
    (hρ₁ : IsRepresentableWith (F := (twoFibreProductStack p₁ q₁).toSchPseudofunctor)
      (G := C₁.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C₁; p₁, q₁])
    (hρ₃ : IsRepresentableWith (F := (twoFibreProductStack p₃ q₃).toSchPseudofunctor)
      (G := C₃.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C₃; p₃, q₃])
    (hq₁ : IsRepresentableWith (HoldsViaSome @Flat) q₁)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S₁)) (h₂ : StackInGroupoids.Hom C₂ (schemeStack S₂))
    (h₃ : StackInGroupoids.Hom C₃ (schemeStack S₃))
    (F₁ : StackInGroupoids.Hom (twoFibreProductStack p₁ q₁) (schemeStack Y₁))
    (F₂ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack W))
    (F₃ : StackInGroupoids.Hom (twoFibreProductStack p₃ q₃) (schemeStack Y₃))
    (eF₁ : Cell(twoFibreProductStack p₁ q₁, schemeStack S₁;
      F₁.vcomp (schemeStackMap y₁), after₂[C₁; p₁, q₁; h₁]))
    (eF₂ : Cell(twoFibreProductStack p₂ q₂, schemeStack S₂;
      F₂.vcomp (schemeStackMap r), after₂[C₂; p₂, q₂; h₂]))
    (eF₃ : Cell(twoFibreProductStack p₃ q₃, schemeStack S₃;
      F₃.vcomp (schemeStackMap y₃), after₂[C₃; p₃, q₃; h₃]))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₁ q₁) (S := M₁)
      pr₁[M₁; p₁, q₁])
    (hc₃ : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₃ q₃) (S := M₃)
      pr₁[M₃; p₃, q₃])
    -- The common base change, compared with the first data.
    (m₁ : StackInGroupoids.Hom P M₁) (i₁ : StackInGroupoids.Hom B₂ B₁)
    (k₁ : StackInGroupoids.Hom C₂ C₁)
    (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
    (hi₁ : IsRepresentableWith (HoldsViaSome @Flat) i₁)
    (hk₁ : IsRepresentableWith (HoldsViaSome @Flat) k₁)
    (hz₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[m₁,T] fib[p₂,T] fib[p₁,T] fib[i₁,T] cell[z₁,T]).IsEquivalence)
    (hd₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[k₁,T] fib[q₂,T] fib[q₁,T] fib[i₁,T] cell[d₁,T]).IsEquivalence)
    (eh₁ : Cell(C₂, schemeStack S₁; k₁ ≫ h₁, h₂ ≫ schemeStackMap g₁))
    (eT₁ : Cell(twoFibreProductStack p₂ q₂, schemeStack Y₁;
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ ≫ F₁, F₂ ≫ schemeStackMap s))
    -- The common base change, compared with the third data.
    (m₃ : StackInGroupoids.Hom P M₃) (i₃ : StackInGroupoids.Hom B₂ B₃)
    (k₃ : StackInGroupoids.Hom C₂ C₃)
    (z₃ : Cell(P, B₃; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃; k₃ ≫ q₃, q₂ ≫ i₃))
    (hi₃ : IsRepresentableWith (HoldsViaSome @Flat) i₃)
    (hk₃ : IsRepresentableWith (HoldsViaSome @Flat) k₃)
    (hz₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[m₃,T] fib[p₂,T] fib[p₃,T] fib[i₃,T] cell[z₃,T]).IsEquivalence)
    (hd₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[k₃,T] fib[q₂,T] fib[q₃,T] fib[i₃,T] cell[d₃,T]).IsEquivalence)
    (eh₃ : Cell(C₂, schemeStack S₃; k₃ ≫ h₃, h₂ ≫ schemeStackMap g₃))
    (eT₃ : Cell(twoFibreProductStack p₂ q₂, schemeStack Y₃;
      twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ ≫ F₃, F₂ ≫ schemeStackMap t))
    (hm₃ : SmoothSurjectiveDMStackHom hP hM₃ m₃)
    (H₁ : StableMapObstructionComplexWith (U := twoFibreProductStack p₁ q₁) y₁ p₁ q₁
        pr₁[M₁; p₁, q₁] pr₂[C₁; p₁, q₁]
      (twoFibreProductComm.{0, 1} p₁ q₁) hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁ system hc₁
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ)))
    (H₃ : StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) y₃ p₃ q₃
        pr₁[M₃; p₃, q₃] pr₂[C₃; p₃, q₃]
      (twoFibreProductComm.{0, 1} p₃ q₃) hM₃ hU₃ hB₃ hC₃ hρ₃ h₃ F₃ eF₃ system hc₃
      (fun condition => ∀ a a' aS, condition a a' aS) (fun _ _ _ _ => True)) :
    StableMapObstructionComplexWith (U := twoFibreProductStack p₃ q₃) y₃ p₃ q₃
        pr₁[M₃; p₃, q₃] pr₂[C₃; p₃, q₃]
      (twoFibreProductComm.{0, 1} p₃ q₃) hM₃ hU₃ hB₃ hC₃ hρ₃ h₃ F₃ eF₃ system hc₃
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₃]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₃]) (-1)).map φ)) := by
  obtain ⟨hB₂, hC₂, hU₂, hρ₂, hc₂⟩ := twoFibreProduct_baseChange_geometry hM₁ hP hB₁ hC₁ p₁ q₁
    p₂ q₂ m₁ k₁ i₁ z₁ d₁ hz₁ hd₁ (IsRepresentableWith.representable hi₁)
    (IsRepresentableWith.representable hk₁) hU₁ hρ₁ system hc₁
  have hq₂ : IsRepresentableWith (HoldsViaSome @Flat) q₂ := by
    obtain ⟨sq, -⟩ := exists_squareAt_of_squareComparison q₁ q₂ k₁ i₁ d₁ hd₁
    have hsq : IsTwoCartesian k₁ q₂ q₁ i₁ := ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
    exact isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq) hq₁
  obtain ⟨cq₁, eρ₁, hr₁, hpt₁⟩ := exists_cubeMap_squares p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ hz₁ hd₁
  obtain ⟨cq₃, eρ₃, hr₃, hpt₃⟩ := exists_cubeMap_squares p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ hz₃ hd₃
  exact stableMapObstructionComplexWith_lowDegree_of_squares
    (U₁ := twoFibreProductStack p₁ q₁) (U₂ := twoFibreProductStack p₂ q₂)
    (U₃ := twoFibreProductStack p₃ q₃) y₁ y₃ r s t g₁ g₃ hs ht hM₁ hP hM₃ hU₁ hU₂ hU₃ hB₁ hB₂ hB₃
    hC₁ hC₂ hC₃ p₁ q₁ pr₁[M₁; p₁, q₁] pr₂[C₁; p₁, q₁] (twoFibreProductComm.{0, 1} p₁ q₁) p₂ q₂
    pr₁[P; p₂, q₂] pr₂[C₂; p₂, q₂] (twoFibreProductComm.{0, 1} p₂ q₂) p₃ q₃ pr₁[M₃; p₃, q₃]
    pr₂[C₃; p₃, q₃] (twoFibreProductComm.{0, 1} p₃ q₃) hρ₁ hρ₂ hρ₃ hq₂
    (fun Z => twoFibreProduct_squareComparison_isEquivalence p₂ q₂ Z) h₁ h₂ h₃ F₁ F₂ F₃ eF₁ eF₂ eF₃
    system hc₁ hc₂ hc₃ m₁ (twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁) i₁ k₁ cq₁ z₁ d₁ eρ₁
    hpt₁ hi₁ hk₁ (fun Z => hz₁ ⟨op Z⟩) (fun Z => hr₁ ⟨op Z⟩) eh₁ eT₁ m₃
    (twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃) i₃ k₃ cq₃ z₃ d₃ eρ₃ hpt₃ hi₃ hk₃
    (fun Z => hz₃ ⟨op Z⟩) (fun Z => hr₃ ⟨op Z⟩) eh₃ eT₃ hm₃ H₁ H₃

end HodgeAtoms.Stack
