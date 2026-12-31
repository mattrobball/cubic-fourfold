module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_descend
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_cancel
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_family_descent
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Descent for a local comparison on a scheme-cover pullback: a natural
isomorphism over the cover whose matching holds along every lift descends
to an isomorphism of the two families. -/
theorem strongTransIso_of_local_iso {K : SchPseudofunctor.{0}}
    [hK : ∀ V : Scheme.{0}, IsGroupoid (K.obj ⟨op V⟩)] [K.IsPrestack Scheme.fppfTopology]
    {M : StackInGroupoids.{0}} {U B : Scheme.{0}}
    (b : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (F G : M.toSchPseudofunctor ⟶ K) :
    let P := TauCeti.Stack.twoFiberProduct.{1,0} b (schemeStackMap π)
    let z := TauCeti.Stack.twoFiberProduct.fst.{1,0} b (schemeStackMap π)
    let L := Pseudofunctor.CoGrothendieck.map z
    ∀ (t : L ⋙ Pseudofunctor.CoGrothendieck.map F ≅ L ⋙ Pseudofunctor.CoGrothendieck.map G),
    (∀ x, (Pseudofunctor.CoGrothendieck.forget K).map (t.hom.app x) = 𝟙 x.base) →
    (∀ (w : P.CoGrothendieck) {x : M.toSchPseudofunctor.CoGrothendieck} (p : L.obj w ⟶ x),
      Flat p.base → LocallyOfFinitePresentation p.base → Surjective p.base →
      ∀ {z' : K.CoGrothendieck} (i j : z' ⟶ (Pseudofunctor.CoGrothendieck.map F).obj (L.obj w)),
      i ≫ (Pseudofunctor.CoGrothendieck.map F).map p =
        j ≫ (Pseudofunctor.CoGrothendieck.map F).map p →
      i ≫ (t.hom.app w ≫ (Pseudofunctor.CoGrothendieck.map G).map p) =
        j ≫ (t.hom.app w ≫ (Pseudofunctor.CoGrothendieck.map G).map p)) →
    Nonempty (F ≅ G) := by
  intro P z L t ht hmatch
  obtain ⟨D, p, hp, lift⟩ := scheme_cover_total_lifts b π
  have cov (x : M.toSchPseudofunctor.CoGrothendieck) : GeometricallyConnected (p x).base ∧
      Flat (p x).base ∧ LocallyOfFinitePresentation (p x).base ∧ Surjective (p x).base := by
    obtain ⟨v, ⟨i⟩⟩ := hp x
    exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@Flat) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@Surjective) i).mpr inferInstance⟩
  have hl {x y : M.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
      ∃ m : L.obj (D x) ⟶ L.obj (D y), m ≫ p y = p x ≫ f ∧
        (Pseudofunctor.CoGrothendieck.map F).map m ≫ t.hom.app (D y) =
          t.hom.app (D x) ≫ (Pseudofunctor.CoGrothendieck.map G).map m := by
    obtain ⟨m, h⟩ := lift f
    exact ⟨L.map m, h, t.hom.naturality m⟩
  have ex (x : M.toSchPseudofunctor.CoGrothendieck) :
      ∃ k : (Pseudofunctor.CoGrothendieck.map F).obj x ⟶ (Pseudofunctor.CoGrothendieck.map G).obj x,
        k.base = 𝟙 x.base ∧
        (Pseudofunctor.CoGrothendieck.map F).map (p x) ≫ k =
          t.hom.app (D x) ≫ (Pseudofunctor.CoGrothendieck.map G).map (p x) := by
    obtain ⟨hc, hf, hl', hs⟩ := cov x
    have : Flat ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base := hf
    have : LocallyOfFinitePresentation ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base := hl'
    have : Surjective ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base := hs
    have ht' : (t.hom.app (D x)).base = 𝟙 (D x).base := ht _
    have hb : (t.hom.app (D x) ≫ (Pseudofunctor.CoGrothendieck.map G).map (p x)).base =
        (p x).base ≫ 𝟙 x.base := by
      change (t.hom.app (D x)).base ≫ (p x).base = _
      rw [ht']
      exact (Category.id_comp (p x).base).trans (Category.comp_id _).symm
    exact total_arrow_descend_prestack K hK (y := (Pseudofunctor.CoGrothendieck.map G).obj x)
      ((Pseudofunctor.CoGrothendieck.map F).map (p x))
      (𝟙 x.base) (t.hom.app (D x) ≫ (Pseudofunctor.CoGrothendieck.map G).map (p x)) hb
      (fun z' i j hij => hmatch (D x) (p x) hf hl' hs i j hij)
  have cancel (x y : M.toSchPseudofunctor.CoGrothendieck)
      (f g : (Pseudofunctor.CoGrothendieck.map F).obj x ⟶
        (Pseudofunctor.CoGrothendieck.map G).obj y) (hb : f.base = g.base)
      (he : (Pseudofunctor.CoGrothendieck.map F).map (p x) ≫ f =
        (Pseudofunctor.CoGrothendieck.map F).map (p x) ≫ g) : f = g := by
    have : Flat ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base := (cov x).2.1
    have : LocallyOfFinitePresentation ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base :=
      (cov x).2.2.1
    have : Surjective ((Pseudofunctor.CoGrothendieck.map F).map (p x)).base := (cov x).2.2.2
    exact total_arrow_cancel_prestack K hK
      ((Pseudofunctor.CoGrothendieck.map F).map (p x)) hb he
  obtain ⟨tau, htau⟩ := mixedStableFamilyIsoDescent K
    (Pseudofunctor.CoGrothendieck.map F) (Pseudofunctor.CoGrothendieck.map G)
    (Iso.refl (Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor))
    (fun x => L.obj (D x)) p (fun x => t.hom.app (D x)) (fun x => ht (D x)) hl ex cancel
  exact strongTransIso_of_mapIso F G tau htau

end HodgeAtoms
