module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_overlap
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_matching
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
public import Mathlib.AlgebraicGeometry.Pullbacks

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {M : StackInGroupoids.{0}} {U B : Scheme.{0}}
    (b : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B)

private theorem mixedPrincipalLiftSection :
    let P := TauCeti.Stack.twoFiberProduct.{1,0} b (schemeStackMap π)
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} b (schemeStackMap π))
    ∀ (w : P.CoGrothendieck) {V : Scheme.{0}} (f : V ⟶ w.base),
      let v : P.CoGrothendieck := ⟨V, (P.map f.op.toLoc).toFunctor.obj w.fiber⟩
      let i : L.obj v ⟶ L.obj w := ⟨f, 𝟙 _⟩
      let r : v ⟶ w := ⟨f, 𝟙 _⟩
      ∀ s : L.obj w ⟶ L.obj v, s ≫ i = 𝟙 _ →
        ∃ d : w ⟶ v, d ≫ r = 𝟙 _ ∧ L.map d = s := by
  intro P L w V f v i r s hs
  have hi : L.map r = i := by
    change (⟨f, 𝟙 _ ≫ 𝟙 _⟩ : L.obj v ⟶ L.obj w) = _
    rw [Category.comp_id]
  let T := Pseudofunctor.CoGrothendieck.forget P
  have : IsIso r.fiber := IsIso.id _
  have : T.IsStronglyCartesian r.base r := isStronglyCartesian_of_isIso_fiber r
  have : T.IsHomLift (T.map (𝟙 w)) (𝟙 w) := IsHomLift.map T _
  have hb : T.map (𝟙 w) = s.base ≫ r.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base hs.symm
  obtain ⟨d, hd, he⟩ := (Functor.IsStronglyCartesian.universal_property T r.base r
    s.base (T.map (𝟙 w)) hb (𝟙 w)).exists
  refine ⟨d, he, ?_⟩
  apply (total_arrow_factor_right (M := M) i s.base (𝟙 _) hb).unique
  · exact ⟨(IsHomLift.eq_of_isHomLift T s.base d).symm, by
      rw [← hi, ← L.map_comp, he, L.map_id]⟩
  · exact ⟨rfl, hs⟩

/-- Diagonal rigidity on principal tests supplies matching for descent. -/
theorem mixedPrincipalCoverMatching {K : SchPseudofunctor.{0}}
    (hK : ∀ V : Scheme.{0}, IsGroupoid (K.obj ⟨op V⟩)) (F : M.toSchPseudofunctor ⟶ K) :
    let P := TauCeti.Stack.twoFiberProduct.{1,0} b (schemeStackMap π)
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} b (schemeStackMap π))
    let A := L ⋙ map F
    (∀ {x y : P.CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : A.obj y ≅ A.obj y, a.hom.base = 𝟙 _ →
        A.map s ≫ a.hom = A.map s → a.hom = 𝟙 _) →
    ∀ (w : P.CoGrothendieck) {x : M.toSchPseudofunctor.CoGrothendieck} (p : L.obj w ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ {y : K.CoGrothendieck} (t : A.obj w ⟶ y) (c : x.base ⟶ y.base),
      t.base = p.base ≫ c →
      ∀ (z : K.CoGrothendieck) (a b : z ⟶ A.obj w),
        a ≫ (map F).map p = b ≫ (map F).map p → a ≫ t = b ≫ t := by
  intro P L A rigid w x p hc hf hl y t c ht
  let f := pullback.fst p.base p.base
  let v : P.CoGrothendieck := ⟨_, (P.map f.op.toLoc).toFunctor.obj w.fiber⟩
  let i : L.obj v ⟶ L.obj w := ⟨f, 𝟙 _⟩
  let r : v ⟶ w := ⟨f, 𝟙 _⟩
  obtain ⟨j, s, hj, hij, hs, hs', _⟩ := mixedPrincipalOverlap (M := M) (map F) p t
  obtain ⟨d, hd, he⟩ := mixedPrincipalLiftSection b π w f s hs
  refine mixedPrincipalMatching hK ((map F).map p) t c ht ((map F).map i)
    ((map F).map j) ((map F).map s) ?_ ?_ ?_ ?_ ?_
  · change IsPullback f j.base p.base p.base
    rw [hj]
    exact IsPullback.of_hasPullback _ _
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (map F).map hij
  · rw [← Functor.map_comp]
    exact (congrArg (map F).map hs).trans ((map F).map_id _)
  · rw [← Functor.map_comp]
    exact (congrArg (map F).map hs').trans ((map F).map_id _)
  intro a ha h
  have := hK (A.obj v).base
  have : IsIso a := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [ha]
      infer_instance
    · exact IsGroupoid.all_isIso _
  refine rigid r (inferInstanceAs (GeometricallyConnected (pullback.fst p.base p.base)))
    (inferInstanceAs (Flat (pullback.fst p.base p.base)))
    (inferInstanceAs (LocallyOfFinitePresentation (pullback.fst p.base p.base)))
    d hd (asIso a) ha ?_
  change (map F).map (L.map d) ≫ a = (map F).map (L.map d)
  rw [he]
  exact h

end HodgeAtoms.Stack
