module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

/-- The pullback-dual comparisons are compatible with a commutative square of schemes. -/
theorem dualized_basechange {P P' T T' : Scheme.{u}} (F : P' ⟶ P) (π : P ⟶ T)
    (π' : P' ⟶ T') (g : T' ⟶ T) (hsq : F ≫ π = π' ≫ g) (E : FiniteLocallyFreeSheaf T)
    (E' : FiniteLocallyFreeSheaf T') (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (c : (FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback π').obj E')
    (hc : c.inv = (FiniteLocallyFreeSheaf.pullback π').map e.inv ≫
      (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E ≫
      (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq)).inv ≫
      (FiniteLocallyFreeSheaf.pullbackComp F π).inv.app E) :
    (FiniteLocallyFreeSheaf.pullback F).map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom ≫
        δ[(FiniteLocallyFreeSheaf.pullback π').obj E',
          (FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)]
          c.inv =
      (FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E.dual ≫
        (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hsq)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            δ[E', (FiniteLocallyFreeSheaf.pullback g).obj E] e.inv) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom := by
  have dcomp : ∀ {Z : Scheme.{u}} {A B C : FiniteLocallyFreeSheaf Z} (f : A ⟶ B) (g : B ⟶ C),
      δ[A, C] (f ≫ g) = δ[B, C] g ≫ δ[A, B] f := by
    intro Z A B C f g
    apply ObjectProperty.hom_ext
    simp
  have did : ∀ {Z : Scheme.{u}} (A : FiniteLocallyFreeSheaf Z), δ[A, A] (𝟙 A) = 𝟙 A.dual := by
    intro Z A
    apply ObjectProperty.hom_ext
    simp
  have dinv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (i : A ≅ B),
      δ[A, B] i.hom ≫ δ[B, A] i.inv = 𝟙 B.dual := by
    intro Z A B i
    rw [← dcomp, Iso.inv_hom_id, did]
  have nat : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      f ≫ (FiniteLocallyFreeSheaf.evalIso B).hom =
        (FiniteLocallyFreeSheaf.evalIso A).hom ≫ δ[B.dual, A.dual] (δ[A, B] f) := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom]
    exact TauCeti.doubleDualMap_naturality f.hom
  have dconv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) f.op =
        δ[A, B] f := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    rfl
  have dnat : ∀ {Z W : Scheme.{u}} (h : Z ⟶ W) {A B : FiniteLocallyFreeSheaf W} (f : A ⟶ B),
      (FiniteLocallyFreeSheaf.pullback h).map (δ[A, B] f) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso h A).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso h B).hom ≫
          δ[(FiniteLocallyFreeSheaf.pullback h).obj A, (FiniteLocallyFreeSheaf.pullback h).obj B]
            ((FiniteLocallyFreeSheaf.pullback h).map f) := by
    intro Z W h A B f
    rw [← dconv, ← dconv]
    exact FiniteLocallyFreeSheaf.pullbackDualIso_naturality h f
  have dpc : ∀ {Z W V : Scheme.{u}} (a : Z ⟶ W) (b : W ⟶ V) (A : FiniteLocallyFreeSheaf V),
      (FiniteLocallyFreeSheaf.pullbackDualIso (a ≫ b) A).hom ≫
          δ[(FiniteLocallyFreeSheaf.pullback a).obj ((FiniteLocallyFreeSheaf.pullback b).obj A),
            (FiniteLocallyFreeSheaf.pullback (a ≫ b)).obj A]
            ((FiniteLocallyFreeSheaf.pullbackComp a b).hom.app A) =
        (FiniteLocallyFreeSheaf.pullbackComp a b).inv.app A.dual ≫
          (FiniteLocallyFreeSheaf.pullback a).map
            (FiniteLocallyFreeSheaf.pullbackDualIso b A).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso a
            ((FiniteLocallyFreeSheaf.pullback b).obj A)).hom := by
    intro Z W V a b A
    rw [← dconv]
    exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp a b A
  have hcongr : ∀ {f f' : P' ⟶ T}
      (h : f = f'),
      (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom ≫
          δ[(FiniteLocallyFreeSheaf.pullback f').obj E, (FiniteLocallyFreeSheaf.pullback f).obj E]
            (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) h)).inv =
        (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) h)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f' E).hom := by
    intro f f' h
    subst h
    simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom]
    rw [did, Category.comp_id, Category.id_comp]
  have k1 : (FiniteLocallyFreeSheaf.pullback F).map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (F ≫ π) E).hom ≫
        δ[(FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E),
          (FiniteLocallyFreeSheaf.pullback (F ≫ π)).obj E]
          ((FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E) := by
    erw [dpc F π E, Iso.hom_inv_id_app_assoc]
  have hcan : δ[(FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E),
          (FiniteLocallyFreeSheaf.pullback (F ≫ π)).obj E]
          ((FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E) ≫
        δ[(FiniteLocallyFreeSheaf.pullback (F ≫ π)).obj E,
          (FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)]
          ((FiniteLocallyFreeSheaf.pullbackComp F π).inv.app E) = 𝟙 _ :=
    dinv ((FiniteLocallyFreeSheaf.pullbackComp F π).app E)
  rw [hc, dcomp, dcomp, dcomp]
  simp only [Category.assoc]
  erw [reassoc_of% k1, reassoc_of% hcan, reassoc_of% (hcongr hsq), reassoc_of% (dpc π' g E),
    ← dnat π' e.inv]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
