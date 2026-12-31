module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square_base_change_low_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection

/-! # Comparing two squares through a common base change

Two squares with target maps have a common flat base change. If the composite cotangent morphism of
the first one is invertible on `H⁰` and surjective on `H⁻¹`, then so is that of the second one, when
its base change is smooth and surjective. -/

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

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option cleanup.letToHave false in
/-- Let three squares of stacks with smooth targets be given, where the second one is a flat base
change of the first and of the third, along a smooth surjective map in the third case. If the
obstruction complex of the first square maps to the cotangent complex by an isomorphism on `H⁰` and
an epimorphism on `H⁻¹`, then so does the obstruction complex of the third square. -/
theorem stableMapObstructionComplexWith_lowDegree_of_squares
    {Y₁ S₁ Y₃ S₃ W S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₃ : Y₃ ⟶ S₃) [Smooth y₁] [Smooth y₃]
    (r : W ⟶ S₂) (s : W ⟶ Y₁) (t : W ⟶ Y₃) (g₁ : S₂ ⟶ S₁) (g₃ : S₂ ⟶ S₃) [Flat g₁] [Flat g₃]
    (hs : IsPullback s r y₁ g₁) (ht : IsPullback t r y₃ g₃)
    {M₁ M₃ P B₁ B₂ B₃ C₁ C₂ C₃ U₁ U₂ U₃ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hP : IsDeligneMumford P) (hM₃ : IsDeligneMumford M₃)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂) (hU₃ : IsDeligneMumford U₃)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂) (hB₃ : IsAlgebraicStack B₃)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂) (hC₃ : IsAlgebraicStack C₃)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ M₁) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom P B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ P) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    (p₃ : StackInGroupoids.Hom M₃ B₃) (q₃ : StackInGroupoids.Hom C₃ B₃)
    (π₃ : StackInGroupoids.Hom U₃ M₃) (ρ₃ : StackInGroupoids.Hom U₃ C₃)
    (e₃ : Cell(U₃, B₃; π₃ ≫ p₃, ρ₃ ≫ q₃))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (hρ₃ : IsRepresentableWith (fun _ _ _ => True) ρ₃)
    -- The second square is Cartesian over a flat map.
    (hq₂ : IsRepresentableWith (HoldsViaSome @Flat) q₂)
    (hsq₂ : ∀ Z : Scheme.{0}, (squareComparison fib[π₂,⟨op Z⟩] fib[ρ₂,⟨op Z⟩] fib[p₂,⟨op Z⟩]
      fib[q₂,⟨op Z⟩] cell[e₂,⟨op Z⟩]).IsEquivalence)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S₁)) (h₂ : StackInGroupoids.Hom C₂ (schemeStack S₂))
    (h₃ : StackInGroupoids.Hom C₃ (schemeStack S₃)) (F₁ : StackInGroupoids.Hom U₁ (schemeStack Y₁))
    (F₂ : StackInGroupoids.Hom U₂ (schemeStack W)) (F₃ : StackInGroupoids.Hom U₃ (schemeStack Y₃))
    (eF₁ : Cell(U₁, schemeStack S₁; F₁.vcomp (schemeStackMap y₁), ρ₁.vcomp h₁))
    (eF₂ : Cell(U₂, schemeStack S₂; F₂.vcomp (schemeStackMap r), ρ₂.vcomp h₂))
    (eF₃ : Cell(U₃, schemeStack S₃; F₃.vcomp (schemeStackMap y₃), ρ₃.vcomp h₃))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts π₁) (hc₂ : hasAffineNodalSchemeCharts π₂)
    (hc₃ : hasAffineNodalSchemeCharts π₃)
    -- The second square as a base change of the first one.
    (m₁ : StackInGroupoids.Hom P M₁) (θ₁ : StackInGroupoids.Hom U₂ U₁)
    (i₁ : StackInGroupoids.Hom B₂ B₁) (k₁ : StackInGroupoids.Hom C₂ C₁)
    (sq₁ : TwoCartesianSquareAt (Y := U₂.toSchPseudofunctor) π₁ m₁ θ₁ π₂)
    (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
    (eρ₁ : Cell(U₂, C₁; θ₁ ≫ ρ₁, ρ₂ ≫ k₁))
    (hpt₁ : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq₁).hom.as.app T).toNatTrans.app x) ≫
          (z₁.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i₁.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ₁.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ₁.hom.as.app T).toNatTrans.app x) ≫
          (d₁.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hi₁ : IsRepresentableWith (HoldsViaSome @Flat) i₁)
    (hk₁ : IsRepresentableWith (HoldsViaSome @Flat) k₁)
    (hz₁ : ∀ Z : Scheme.{0}, (squareComparison fib[m₁,⟨op Z⟩] fib[p₂,⟨op Z⟩] fib[p₁,⟨op Z⟩]
      fib[i₁,⟨op Z⟩] cell[z₁,⟨op Z⟩]).IsEquivalence)
    (hr₁ : ∀ Z : Scheme.{0}, (squareComparison fib[θ₁,⟨op Z⟩] fib[ρ₂,⟨op Z⟩] fib[ρ₁,⟨op Z⟩]
      fib[k₁,⟨op Z⟩] cell[eρ₁,⟨op Z⟩]).IsEquivalence)
    (eh₁ : Cell(C₂, schemeStack S₁; k₁ ≫ h₁, h₂ ≫ schemeStackMap g₁))
    (eT₁ : Cell(U₂, schemeStack Y₁; θ₁ ≫ F₁, F₂ ≫ schemeStackMap s))
    -- The second square as a base change of the third one.
    (m₃ : StackInGroupoids.Hom P M₃) (θ₃ : StackInGroupoids.Hom U₂ U₃)
    (i₃ : StackInGroupoids.Hom B₂ B₃) (k₃ : StackInGroupoids.Hom C₂ C₃)
    (sq₃ : TwoCartesianSquareAt (Y := U₂.toSchPseudofunctor) π₃ m₃ θ₃ π₂)
    (z₃ : Cell(P, B₃; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃; k₃ ≫ q₃, q₂ ≫ i₃))
    (eρ₃ : Cell(U₂, C₃; θ₃ ≫ ρ₃, ρ₂ ≫ k₃))
    (hpt₃ : ∀ T x,
      (p₃.app T).toFunctor.map (((cartesianSquareCell sq₃).hom.as.app T).toNatTrans.app x) ≫
          (z₃.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i₃.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₃.hom.as.app T).toNatTrans.app ((θ₃.app T).toFunctor.obj x) ≫
          (q₃.app T).toFunctor.map ((eρ₃.hom.as.app T).toNatTrans.app x) ≫
          (d₃.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hi₃ : IsRepresentableWith (HoldsViaSome @Flat) i₃)
    (hk₃ : IsRepresentableWith (HoldsViaSome @Flat) k₃)
    (hz₃ : ∀ Z : Scheme.{0}, (squareComparison fib[m₃,⟨op Z⟩] fib[p₂,⟨op Z⟩] fib[p₃,⟨op Z⟩]
      fib[i₃,⟨op Z⟩] cell[z₃,⟨op Z⟩]).IsEquivalence)
    (hr₃ : ∀ Z : Scheme.{0}, (squareComparison fib[θ₃,⟨op Z⟩] fib[ρ₂,⟨op Z⟩] fib[ρ₃,⟨op Z⟩]
      fib[k₃,⟨op Z⟩] cell[eρ₃,⟨op Z⟩]).IsEquivalence)
    (eh₃ : Cell(C₂, schemeStack S₃; k₃ ≫ h₃, h₂ ≫ schemeStackMap g₃))
    (eT₃ : Cell(U₂, schemeStack Y₃; θ₃ ≫ F₃, F₂ ≫ schemeStackMap t))
    (hm₃ : SmoothSurjectiveDMStackHom hP hM₃ m₃)
    (H₁ : StableMapObstructionComplexWith y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
      system hc₁ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ)))
    (H₃ : StableMapObstructionComplexWith y₃ p₃ q₃ π₃ ρ₃ e₃ hM₃ hU₃ hB₃ hC₃ hρ₃ h₃ F₃ eF₃
      system hc₃ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ _ => True)) :
    StableMapObstructionComplexWith y₃ p₃ q₃ π₃ ρ₃ e₃ hM₃ hU₃ hB₃ hC₃ hρ₃ h₃ F₃ eF₃
      system hc₃ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₃]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₃]) (-1)).map φ)) := by
  have : Smooth r := MorphismProperty.of_isPullback hs inferInstance
  obtain ⟨a₂⟩ := hB₂.nonempty_smoothAtlas
  obtain ⟨a₂'⟩ := hC₂.nonempty_smoothAtlas
  obtain ⟨aS₂⟩ := (schemeStack_isDeligneMumford S₂).isAlgebraicStack.nonempty_smoothAtlas
  have hbc₂ := cotangentDescent_isIso_of_flatSquare hP hU₂ hB₂ hC₂ p₂ q₂ π₂ ρ₂ e₂ hq₂ hsq₂
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hP hB₂ a₂)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂')
  have := (system.descent π₂ hU₂ hP hc₂).data.invertible
  have hproj₂ := nodalCotangentProjectionIso π₂ hU₂ hP
    (IsRepresentableWith.representable (nodalSchemeCharts_proper_flat_fp π₂ hU₂ hP hc₂).2) hc₂
    (system.descent π₂ hU₂ hP hc₂).data.line hB₂
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hP hB₂ a₂)
  obtain ⟨sqY₁⟩ := nonempty_twoCartesianSquareAt_schemeStackMap hs
  obtain ⟨sqY₃⟩ := nonempty_twoCartesianSquareAt_schemeStackMap ht
  exact stableMapObstructionComplexWith_lowDegree_of_smoothSurjective_pullback y₃ r
    (schemeStackMap t) (schemeStackMap g₃)
    (schemeMap_isRepresentableWith (P := @Flat) g₃ inferInstance) sqY₃ hM₃ hP hU₃ hU₂ hB₃ hB₂ hC₃ hC₂
    p₃ q₃ π₃ ρ₃ e₃ p₂ q₂ π₂ ρ₂ e₂ m₃ θ₃ i₃ k₃ sq₃ z₃ d₃ eρ₃ hpt₃ hρ₃ hρ₂ h₃ F₃ eF₃ h₂ F₂ eF₂ system
    hc₃ hc₂ hi₃ hk₃ hz₃ hr₃ eh₃ eT₃ H₃ hm₃ a₂ a₂' aS₂ hbc₂ hproj₂
    (lowDegree_flatPullback_of_stableMapObstructionComplexWith y₁ r (schemeStackMap s)
      (schemeStackMap g₁) (schemeMap_isRepresentableWith (P := @Flat) g₁ inferInstance) sqY₁ hM₁ hP
      hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ m₁ θ₁ i₁ k₁ sq₁ z₁ d₁ eρ₁ hpt₁ hρ₁ hρ₂
      h₁ F₁ eF₁ h₂ F₂ eF₂ system hc₁ hc₂ hi₁ hk₁ hz₁ hr₁ eh₁ eT₁ H₁ a₂ a₂' aS₂ hbc₂ hproj₂)

end HodgeAtoms.Stack
