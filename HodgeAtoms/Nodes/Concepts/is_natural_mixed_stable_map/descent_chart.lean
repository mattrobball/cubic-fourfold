module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_rigidity
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_cover
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
open SemiCartesianMonoidalCategory
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)



attribute [local irreducible] Pseudofunctor.CoGrothendieck.map sliceExtensionTotalComparison
  TauCeti.Stack.twoFiberProduct.fst sliceExtension

/-- The comparison is local on a connected scheme cover trivializing the target. -/
theorem mixedPrincipalDescent_of_chart
    (X : Over S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (U : Over S) {B : Scheme.{0}} (Y : Over B)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    [∀ V : Scheme.{0}, IsGroupoid ((sliceExtension Q.fullsubcategory).obj ⟨op V⟩)]
    [(sliceExtension Q.fullsubcategory).IsPrestack Scheme.fppfTopology]
    (cover : (U ⊗ X).left ⟶ Y.left) (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    {M : StackInGroupoids.{0}} (b : StackInGroupoids.Hom M (schemeStack B))
    (Φ Ψ : M.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory) :
    (∀ {x y : (sliceExtension P.fullsubcategory).CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : y ⟶ y, a.base = 𝟙 _ → s ≫ a = s → a = 𝟙 _) →
    let D := TauCeti.Stack.twoFiberProduct.{1,0} b (schemeStackMap π)
    let z := TauCeti.Stack.twoFiberProduct.fst.{1,0} b (schemeStackMap π)
    let g := z ≫ Φ
    ∀ (f : D ⟶ sliceExtension P.fullsubcategory),
      let F := Pseudofunctor.CoGrothendieck.map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let G := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      ∀ (u : ∀ x : D.CoGrothendieck, x.base ⟶ U.left)
        (hx : ∀ x, (F.obj x).base.left = x.base) (hy : ∀ x, (G.obj x).base.left = x.base)
        (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total),
        MarkedMapTotalCurveNatural Q P G F k →
        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover) →
        Nonempty (z ≫ Φ ≅ z ≫ Ψ) → Nonempty (Φ ≅ Ψ) := by
  intro rigid D z g f F G u hx hy k nk chart e
  with_reducible
    exact strongTransIso_of_prestack_scheme_cover (M := M) (K := sliceExtension Q.fullsubcategory)
      b π Φ Ψ (@mixedPrincipalRigidity D X n P _ U B Y Q _ cover π hsq
        rigid f g u hx hy k nk chart) e

end HodgeAtoms
