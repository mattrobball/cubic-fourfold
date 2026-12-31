module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.composite_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.comparison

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
/-- In the situation of `cotangentComposite_pullback_iso_of_flatBaseChange`, if the composite
cotangent morphism of the first square is invertible on `H⁰` and surjective on `H⁻¹`, then so is
that of the second square, and the converse holds when `M₂ ⟶ M₁` is smooth and surjective. -/
theorem cotangentComposite_lowDegree_of_flatBaseChange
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
    (hY₁ : IsDeligneMumford (schemeStack Y₁)) (hS₁ : IsDeligneMumford (schemeStack S₁))
    (hY₂ : IsDeligneMumford (schemeStack Y₂)) (hS₂ : IsDeligneMumford (schemeStack S₂))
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
    (hDesc₁ : CotangentMorphismDescentOnSquare y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hY₁ hS₁ hρ₁
      h₁ F₁ eF₁ system hc₁)
    (a₁ : SmoothAtlas B₁.toSchPseudofunctor) (a₁' : SmoothAtlas C₁.toSchPseudofunctor)
    (aS₁ : SmoothAtlas (schemeStack S₁).toSchPseudofunctor)
    (a₂ : SmoothAtlas B₂.toSchPseudofunctor) (a₂' : SmoothAtlas C₂.toSchPseudofunctor)
    (aS₂ : SmoothAtlas (schemeStack S₂).toSchPseudofunctor) :
    let I₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₁) hM₁ hB₁ a₁
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ a₁'
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ a₂
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂'
    let c₁ := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ I₁ I₁').val
    let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
    let K₁ := I₁.cotangentObject hM₁ hB₁
    let K₂ := I₂.cotangentObject hM₂ hB₂
    let L₁ := I₁'.cotangentObject hU₁ hC₁
    let L₂ := I₂'.cotangentObject hU₂ hC₂
    let Ω₁ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₁) hS₁ hY₁).structureMap).1
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₂) hS₂ hY₂).structureMap).1
    let A₁ := (DerivedCategory.singleFunctor (Mod[U₁]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₁ hY₁ hU₁)).obj Ω₁)
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ hY₂ hU₂)).obj Ω₂)
    let H₁ := (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj
      (system.descent π₁ hU₁ hM₁ hc₁).data.line
    let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
      (system.descent π₂ hU₂ hM₂ hc₂).data.line
    let tr₁ := @NodalTraceData.trace U₁ M₁ π₁ hU₁ hM₁ tr (system.descent π₁ hU₁ hM₁ hc₁).data ≫
      (etaleDerivedTensorUnitIso M₁).inv
    let tr₂ := @NodalTraceData.trace U₂ M₂ π₂ hU₂ hM₂ tr (system.descent π₂ hU₂ hM₂ hc₂).data ≫
      (etaleDerivedTensorUnitIso M₂).inv
    let d₁ := (smoothTargetRelativeDifferential y₁ hY₁ hS₁ aS₁ hU₁ hC₁ ρ₁ hρ₁ a₁' h₁ F₁ eF₁).val
    let d₂ := (smoothTargetRelativeDifferential y₂ hY₂ hS₂ aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂' h₂ F₂ eF₂).val
    ∀ (_ : ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).obj
        (A₁ ⊗ H₁)).IsLE 0)
      (hbc₁ : IsIso c₁) (hbc₂ : IsIso c₂)
      (hproj₁ : IsIso ((canonicalProjectionMorphism (Ring[M₁]) (Ring[U₁])
        (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).1 H₁ K₁))
      (hproj₂ : IsIso ((canonicalProjectionMorphism (Ring[M₂]) (Ring[U₂])
        (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).1 H₂ K₂)),
      let φ₁ := @universalCotangentMorphismComposite U₁ M₁ π₁ hU₁ hM₁ A₁ H₁ L₁ K₁ d₁ c₁ hbc₁
        tr₁ hproj₁
      let φ₂ := @universalCotangentMorphismComposite U₂ M₂ π₂ hU₂ hM₂ A₂ H₂ L₂ K₂ d₂ c₂ hbc₂
        tr₂ hproj₂
      (IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ₁) ∧
          Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ₁) →
        IsIso ((DerivedCategory.homologyFunctor (Mod[M₂]) 0).map φ₂) ∧
          Epi ((DerivedCategory.homologyFunctor (Mod[M₂]) (-1)).map φ₂)) ∧
      (SmoothSurjectiveDMStackHom hM₂ hM₁ τ →
        IsIso ((DerivedCategory.homologyFunctor (Mod[M₂]) 0).map φ₂) ∧
          Epi ((DerivedCategory.homologyFunctor (Mod[M₂]) (-1)).map φ₂) →
        IsIso ((DerivedCategory.homologyFunctor (Mod[M₁]) 0).map φ₁) ∧
          Epi ((DerivedCategory.homologyFunctor (Mod[M₁]) (-1)).map φ₁)) := by
  intro I₁ I₁' I₂ I₂' c₁ c₂ K₁ K₂ L₁ L₂ Ω₁ Ω₂ A₁ A₂ H₁ H₂ tr₁ tr₂ d₁ d₂ hE hbc₁ hbc₂ hproj₁
    hproj₂ φ₁ φ₂
  obtain ⟨ε, hε⟩ := cotangentComposite_pullback_iso_of_flatBaseChange y₁ y₂ g g₀ hg₀ hsq hM₁ hM₂
    hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ τ θ i iC sq c eC eρ hpt hY₁ hS₁ hY₂ hS₂
    hρ₁ hρ₂ h₁ F₁ eF₁ h₂ F₂ eF₂ system hc₁ hc₂ hi hiC hcartM hcartU eh eT hDesc₁ a₁ a₁' aS₁ a₂ a₂'
    aS₂ hbc₁ hbc₂ hproj₁ hproj₂
  have hm : IsIso (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c I₁ I₂).val :=
    cotangentDescent_isIso_of_flatSquare hM₁ hM₂ hB₁ hB₂ p₁ i τ p₂ c hi hcartM I₁ I₂
  have hL : K₁.IsLE 0 := relativeDmCotangent_isLE I₁ hM₁ hB₁
  exact ⟨fun h => lowDegree_of_pullback_iso τ hM₁ hM₂ φ₁ hE hL φ₂ ε _ hm hε h.1 h.2,
    fun hτ h => lowDegree_of_smoothSurjective_pullback_iso τ hM₁ hM₂ hτ φ₁ hE hL φ₂ ε _ hm hε
      h.1 h.2⟩

end HodgeAtoms.Stack
