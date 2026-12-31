module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι cartesianLift)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The unit line has the usual global-section coordinate on every test.
Projection identifies the morphisms between objects of equal coordinate
with all morphisms between their projections. -/
theorem unitLine_coordinates (X : StackInGroupoids.{u}) :
    let E := stackFiniteLocallyFree_unit X
    let B := cartesianBundleSectionStack X (bundleSectionSheaf X E)
    let V := B.1.toSchPseudofunctor
    let P := fun T : Scheme.{u} => (B.2.1.app ⟨op T⟩).toFunctor
    ∃ c : ∀ T : Scheme.{u}, V.obj ⟨op T⟩ → Γ(T, ⊤),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (y : V.obj ⟨op T⟩),
        c T' ((V.map f.op.toLoc).toFunctor.obj y) = f.appTop.hom (c T y)) ∧
      (∀ T (y z : V.obj ⟨op T⟩), (y ⟶ z) → c T y = c T z) ∧
      (∀ T (y z : V.obj ⟨op T⟩), c T y = c T z →
        Function.Bijective ((P T).map (X := y) (Y := z))) ∧
      (∀ T (x : X.toSchPseudofunctor.obj ⟨op T⟩) (a : Γ(T, ⊤)),
        ∃ y, (P T).obj y = x ∧ c T y = a) ∧
      (∀ T (y : V.obj ⟨op T⟩), c T y = 0 ↔
        ∃ x, Nonempty ((B.2.2.app ⟨op T⟩).toFunctor.obj x ≅ y)) := by
  intro E B V P
  let M := bundleSectionSheaf X E
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)
  obtain ⟨e⟩ := stackFiniteLocallyFree_unit_carrierIso X
  let J : M.obj ≅ (_root_.SheafOfModules.unit R).val.presheaf :=
    eqToIso (bundleSectionSheaf_obj X E) ≪≫
      (_root_.PresheafOfModules.toPresheaf R.obj).mapIso
        ((_root_.SheafOfModules.forget R).mapIso e)
  let c : ∀ T : Scheme.{u}, V.obj ⟨op T⟩ → Γ(T, ⊤) :=
    fun T y => (J.hom.app (op ⟨T, y.base⟩)).hom y.fiber.down.as
  have nat {x y : X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
      (s : M.obj.obj (op y)) :
      (J.hom.app (op x)).hom ((M.obj.map f.op).hom s) =
        f.base.appTop.hom ((J.hom.app (op y)).hom s) :=
    ConcreteCategory.congr_hom (J.hom.naturality f.op) s
  have same (T : Scheme.{u}) (y z : V.obj ⟨op T⟩) (f : (P T).obj y ⟶ (P T).obj z) :
      (J.hom.app (op ⟨T, y.base⟩)).hom
        ((M.obj.map ((ι X.toSchPseudofunctor T).map f).op).hom z.fiber.down.as) = c T z := by
    refine (nat ((ι X.toSchPseudofunctor T).map f) z.fiber.down.as).trans ?_
    change (𝟙 T : T ⟶ T).appTop.hom (c T z) = c T z
    rw [Scheme.Hom.id_appTop]
    rfl
  have hom (T : Scheme.{u}) (y z : V.obj ⟨op T⟩) (f : y ⟶ z) : c T y = c T z := by
    refine Eq.trans ?_ (same T y z f.base)
    exact congrArg (J.hom.app (op ⟨T, y.base⟩)).hom (Discrete.eq_of_hom f.fiber)
  refine ⟨c, fun {T T'} f y => nat (cartesianLift y.base f) y.fiber.down.as, hom, ?_, ?_, ?_⟩
  · intro T y z h
    refine ⟨fun f g he => Pseudofunctor.CoGrothendieck.Hom.ext _ _ he Discrete.hom_eq, ?_⟩
    intro f
    have eq : y.fiber.down.as =
        (M.obj.map ((ι X.toSchPseudofunctor T).map f).op).hom z.fiber.down.as := by
      apply (ConcreteCategory.bijective_of_isIso (J.hom.app (op ⟨T, y.base⟩))).1
      exact h.trans (same T y z f).symm
    exact ⟨⟨f, Discrete.eqToHom eq⟩, rfl⟩
  · intro T x a
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (J.hom.app (op ⟨T, x⟩))).2 a
    exact ⟨⟨x, ⟨⟨s⟩⟩⟩, rfl, hs⟩
  · intro T y
    constructor
    · intro h
      have eq : y.fiber.down.as = (0 : M.obj.obj (op ⟨T, y.base⟩)) := by
        apply (ConcreteCategory.bijective_of_isIso (J.hom.app (op ⟨T, y.base⟩))).1
        exact h.trans (map_zero (J.hom.app (op ⟨T, y.base⟩)).hom).symm
      refine ⟨y.base, ⟨eqToIso ?_⟩⟩
      rcases y with ⟨x, ⟨⟨s⟩⟩⟩
      change s = (0 : M.obj.obj (op ⟨T, x⟩)) at eq
      subst s
      rfl
    · rintro ⟨x, ⟨i⟩⟩
      exact (hom T y _ i.inv).trans (map_zero (J.hom.app (op ⟨T, x⟩)).hom)

end HodgeAtoms.Stack
