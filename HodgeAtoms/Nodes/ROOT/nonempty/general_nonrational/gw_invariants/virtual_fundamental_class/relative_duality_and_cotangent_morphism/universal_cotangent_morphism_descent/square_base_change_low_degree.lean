module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.composite_low_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry

/-! # The low degree conditions under base change of a square

The obstruction complex of a square of stacks with smooth target maps to the cotangent complex. We
show that being invertible on `H⁰` and surjective on `H⁻¹` is preserved by flat base change of the
square, and is reflected when the base change is smooth and surjective. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option cleanup.letToHave false in
/-- Let the second square of stacks with smooth target be a flat base change of the first one. If
the obstruction complex of the first square maps to the cotangent complex by an isomorphism on `H⁰`
and an epimorphism on `H⁻¹`, then so does that of the second square. -/
theorem lowDegree_flatPullback_of_stableMapObstructionComplexWith
    {Y₁ S₁ Y₂ S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₂ : Y₂ ⟶ S₂) [Smooth y₁] [Smooth y₂]
    (g : St (schemeStack Y₂) ⟶ St (schemeStack Y₁)) (g₀ : St (schemeStack S₂) ⟶ St (schemeStack S₁))
    (hg₀ : IsRepresentableWith (HoldsViaSome @Flat) g₀)
    (hsq : TwoCartesianSquareAt (schemeStackMap y₁) g₀ g (schemeStackMap y₂))
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ M₁) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ M₂) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    (τ : StackInGroupoids.Hom M₂ M₁) (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁) (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S₁)) (F₁ : StackInGroupoids.Hom U₁ (schemeStack Y₁))
    (eF₁ : Cell(U₁, schemeStack S₁; F₁.vcomp (schemeStackMap y₁), ρ₁.vcomp h₁))
    (h₂ : StackInGroupoids.Hom C₂ (schemeStack S₂)) (F₂ : StackInGroupoids.Hom U₂ (schemeStack Y₂))
    (eF₂ : Cell(U₂, schemeStack S₂; F₂.vcomp (schemeStackMap y₂), ρ₂.vcomp h₂))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts π₁) (hc₂ : hasAffineNodalSchemeCharts π₂)
    (hi : IsRepresentableWith (HoldsViaSome @Flat) i)
    (hiC : IsRepresentableWith (HoldsViaSome @Flat) iC)
    (hcartM : ∀ Z : Scheme.{0}, (squareComparison fib[τ,⟨op Z⟩] fib[p₂,⟨op Z⟩] fib[p₁,⟨op Z⟩]
      fib[i,⟨op Z⟩] cell[c,⟨op Z⟩]).IsEquivalence)
    (hcartU : ∀ Z : Scheme.{0}, (squareComparison fib[θ,⟨op Z⟩] fib[ρ₂,⟨op Z⟩] fib[ρ₁,⟨op Z⟩]
      fib[iC,⟨op Z⟩] cell[eρ,⟨op Z⟩]).IsEquivalence)
    (eh : Cell(C₂, schemeStack S₁; iC ≫ h₁, h₂ ≫ g₀))
    (eT : Cell(U₂, schemeStack Y₁; θ ≫ F₁, F₂ ≫ g))
    (H₁₀ : StableMapObstructionComplexWith y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
      system hc₁ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ)))
    (a₂ : SmoothAtlas B₂.toSchPseudofunctor) (a₂' : SmoothAtlas C₂.toSchPseudofunctor)
    (aS₂ : SmoothAtlas (schemeStack S₂).toSchPseudofunctor) :
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ a₂
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂'
    let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
    let K₂ := I₂.cotangentObject hM₂ hB₂
    let L₂ := I₂'.cotangentObject hU₂ hC₂
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₂) (schemeStack_isDeligneMumford S₂) (schemeStack_isDeligneMumford Y₂)).structureMap).1
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ (schemeStack_isDeligneMumford Y₂) hU₂)).obj Ω₂)
    let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
      (system.descent π₂ hU₂ hM₂ hc₂).data.line
    let tr₂ := @NodalTraceData.trace U₂ M₂ π₂ hU₂ hM₂ tr (system.descent π₂ hU₂ hM₂ hc₂).data ≫
      (etaleDerivedTensorUnitIso M₂).inv
    let d₂ := (smoothTargetRelativeDifferential y₂ (schemeStack_isDeligneMumford Y₂) (schemeStack_isDeligneMumford S₂) aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂' h₂ F₂ eF₂).val
    ∀ (hbc₂ : IsIso c₂)
      (hproj₂ : IsIso ((canonicalProjectionMorphism (Ring[M₂]) (Ring[U₂])
        (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).1 H₂ K₂)),
      let φ₂ := @universalCotangentMorphismComposite U₂ M₂ π₂ hU₂ hM₂ A₂ H₂ L₂ K₂ d₂ c₂ hbc₂
        tr₂ hproj₂
      IsIso ((DerivedCategory.homologyFunctor (Mod[M₂]) 0).map φ₂) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₂]) (-1)).map φ₂) := by
  intro I₂ I₂' c₂ K₂ L₂ Ω₂ A₂ H₂ tr₂ d₂ hbc₂ hproj₂ φ₂
  have E₁ := (stableMapObstructionComplexWith_iff y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
    system hc₁ _ _).mp H₁₀
  obtain ⟨a₁⟩ := hB₁.nonempty_smoothAtlas
  obtain ⟨a₁'⟩ := hC₁.nonempty_smoothAtlas
  obtain ⟨aS₁⟩ := (schemeStack_isDeligneMumford S₁).isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨hbc₁, hproj₁, low₁⟩ := E₁.2.2.2 a₁ a₁' aS₁
  exact (cotangentComposite_lowDegree_of_flatBaseChange y₁ y₂ g g₀ hg₀ hsq hM₁ hM₂ hU₁ hU₂ hB₁ hB₂
    hC₁ hC₂ p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ τ θ i iC sq c eC eρ hpt (schemeStack_isDeligneMumford Y₁)
    (schemeStack_isDeligneMumford S₁) (schemeStack_isDeligneMumford Y₂)
    (schemeStack_isDeligneMumford S₂) hρ₁ hρ₂ h₁ F₁ eF₁ h₂ F₂ eF₂ system hc₁ hc₂ hi hiC hcartM hcartU
    eh eT E₁.1 a₁ a₁' aS₁ a₂ a₂' aS₂ (perfectAmplitudeComplex_isLE_zero hM₁ _ E₁.2.2.1) hbc₁ hbc₂
    hproj₁ hproj₂).1 low₁

set_option cleanup.letToHave false in
/-- Let the second square of stacks with smooth target be a flat base change of the first one, along
a smooth surjective map `M₂ ⟶ M₁`. If the obstruction complex of the second square maps to the
cotangent complex by an isomorphism on `H⁰` and an epimorphism on `H⁻¹` for some atlases, then so
does that of the first square for all atlases. -/
theorem stableMapObstructionComplexWith_lowDegree_of_smoothSurjective_pullback
    {Y₁ S₁ Y₂ S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₂ : Y₂ ⟶ S₂) [Smooth y₁] [Smooth y₂]
    (g : St (schemeStack Y₂) ⟶ St (schemeStack Y₁)) (g₀ : St (schemeStack S₂) ⟶ St (schemeStack S₁))
    (hg₀ : IsRepresentableWith (HoldsViaSome @Flat) g₀)
    (hsq : TwoCartesianSquareAt (schemeStackMap y₁) g₀ g (schemeStackMap y₂))
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ M₁) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ M₂) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    (τ : StackInGroupoids.Hom M₂ M₁) (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁) (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S₁)) (F₁ : StackInGroupoids.Hom U₁ (schemeStack Y₁))
    (eF₁ : Cell(U₁, schemeStack S₁; F₁.vcomp (schemeStackMap y₁), ρ₁.vcomp h₁))
    (h₂ : StackInGroupoids.Hom C₂ (schemeStack S₂)) (F₂ : StackInGroupoids.Hom U₂ (schemeStack Y₂))
    (eF₂ : Cell(U₂, schemeStack S₂; F₂.vcomp (schemeStackMap y₂), ρ₂.vcomp h₂))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts π₁) (hc₂ : hasAffineNodalSchemeCharts π₂)
    (hi : IsRepresentableWith (HoldsViaSome @Flat) i)
    (hiC : IsRepresentableWith (HoldsViaSome @Flat) iC)
    (hcartM : ∀ Z : Scheme.{0}, (squareComparison fib[τ,⟨op Z⟩] fib[p₂,⟨op Z⟩] fib[p₁,⟨op Z⟩]
      fib[i,⟨op Z⟩] cell[c,⟨op Z⟩]).IsEquivalence)
    (hcartU : ∀ Z : Scheme.{0}, (squareComparison fib[θ,⟨op Z⟩] fib[ρ₂,⟨op Z⟩] fib[ρ₁,⟨op Z⟩]
      fib[iC,⟨op Z⟩] cell[eρ,⟨op Z⟩]).IsEquivalence)
    (eh : Cell(C₂, schemeStack S₁; iC ≫ h₁, h₂ ≫ g₀))
    (eT : Cell(U₂, schemeStack Y₁; θ ≫ F₁, F₂ ≫ g))
    (H₁₀ : StableMapObstructionComplexWith y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
      system hc₁ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ _ => True))
    (hτ : SmoothSurjectiveDMStackHom hM₂ hM₁ τ)
    (a₂ : SmoothAtlas B₂.toSchPseudofunctor) (a₂' : SmoothAtlas C₂.toSchPseudofunctor)
    (aS₂ : SmoothAtlas (schemeStack S₂).toSchPseudofunctor) :
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ a₂
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂'
    let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
    let K₂ := I₂.cotangentObject hM₂ hB₂
    let L₂ := I₂'.cotangentObject hU₂ hC₂
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₂) (schemeStack_isDeligneMumford S₂) (schemeStack_isDeligneMumford Y₂)).structureMap).1
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ (schemeStack_isDeligneMumford Y₂) hU₂)).obj Ω₂)
    let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
      (system.descent π₂ hU₂ hM₂ hc₂).data.line
    let tr₂ := @NodalTraceData.trace U₂ M₂ π₂ hU₂ hM₂ tr (system.descent π₂ hU₂ hM₂ hc₂).data ≫
      (etaleDerivedTensorUnitIso M₂).inv
    let d₂ := (smoothTargetRelativeDifferential y₂ (schemeStack_isDeligneMumford Y₂) (schemeStack_isDeligneMumford S₂) aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂' h₂ F₂ eF₂).val
    ∀ (hbc₂ : IsIso c₂)
      (hproj₂ : IsIso ((canonicalProjectionMorphism (Ring[M₂]) (Ring[U₂])
        (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).1 H₂ K₂)),
      let φ₂ := @universalCotangentMorphismComposite U₂ M₂ π₂ hU₂ hM₂ A₂ H₂ L₂ K₂ d₂ c₂ hbc₂
        tr₂ hproj₂
      IsIso ((DerivedCategory.homologyFunctor (Mod[M₂]) 0).map φ₂) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₂]) (-1)).map φ₂) →
    StableMapObstructionComplexWith y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
      system hc₁ (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ)) := by
  intro I₂ I₂' c₂ K₂ L₂ Ω₂ A₂ H₂ tr₂ d₂ hbc₂ hproj₂ φ₂ low₂
  have E₁ := (stableMapObstructionComplexWith_iff y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
    system hc₁ _ _).mp H₁₀
  refine (stableMapObstructionComplexWith_iff y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁
    system hc₁ _ _).mpr ⟨E₁.1, E₁.2.1, E₁.2.2.1, fun a₁ a₁' aS₁ => ?_⟩
  exact (E₁.2.2.2 a₁ a₁' aS₁).elim fun hbc₁ h => h.elim fun hproj₁ _ => ⟨hbc₁, hproj₁,
    (cotangentComposite_lowDegree_of_flatBaseChange y₁ y₂ g g₀ hg₀ hsq hM₁ hM₂ hU₁ hU₂ hB₁ hB₂
    hC₁ hC₂ p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ τ θ i iC sq c eC eρ hpt (schemeStack_isDeligneMumford Y₁)
    (schemeStack_isDeligneMumford S₁) (schemeStack_isDeligneMumford Y₂)
    (schemeStack_isDeligneMumford S₂) hρ₁ hρ₂ h₁ F₁ eF₁ h₂ F₂ eF₂ system hc₁ hc₂ hi hiC hcartM hcartU
    eh eT E₁.1 a₁ a₁' aS₁ a₂ a₂' aS₂ (perfectAmplitudeComplex_isLE_zero hM₁ _ E₁.2.2.1) hbc₁ hbc₂
    hproj₁ hproj₂).2 hτ low₂⟩

end HodgeAtoms.Stack
