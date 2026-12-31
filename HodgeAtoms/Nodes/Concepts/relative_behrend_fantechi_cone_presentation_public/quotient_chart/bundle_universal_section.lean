module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! # The universal section of a bundle over a point of the stack -/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `E` be a finite locally free module of rank `r` on a stack and `x` a point over a scheme
`U`. The total space of `E` at `x` is smooth of relative dimension `r` over `U`, and it carries the
universal pair of a map to `x` and a section of `E`. -/
theorem exists_universal_bundle_section {X : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule X) {r : ℕ}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (hr : ∀ t : x.base, (E.pullback x).rank t = r) :
    ∃ (x' : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (g' : x' ⟶ x)
      (a' : E.carrier.val.presheaf.obj (op x')),
      SmoothOfRelativeDimension r g'.base ∧
      ∀ (z : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (g : z ⟶ x)
        (a : E.carrier.val.presheaf.obj (op z)),
        ∃! n : z ⟶ x', n ≫ g' = g ∧ E.carrier.val.presheaf.map n.op a' = a := by
  let Y := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let g' : (⟨Y.left, (X.toSchPseudofunctor.map Y.hom.op.toLoc).toFunctor.obj x.fiber⟩ :
      Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) ⟶ x :=
    Pseudofunctor.CoGrothendieck.cartesianLift x.fiber Y.hom
  have hcart := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift x.fiber Y.hom
  let u : Over.mk g'.base ⟶ Y := Over.homMk (𝟙 _) (Category.id_comp _)
  let a' := bundleChartSection E g' u
  refine ⟨_, g', a', totalSpaceScheme_smoothOfRelativeDimension (E.pullback x) hr, fun z g a => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Over.mk g.base ⟶ Y, bundleChartSection E g φ = a :=
    ⟨_, (bundleChartSection_eq_iff E g _ a).2 rfl⟩
  let φl : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj z ⟶ Y.left := φ.left
  have hw : φl ≫ Y.hom = g.base := Over.w φ
  have hlift : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift
      (φl ≫ Y.hom) g := by
    rw [hw]
    exact Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) g
  -- the section of `E` pulled back along `m` is the section of the map `m.base`
  have hsec : ∀ (m : z ⟶ _) (g₂ : z ⟶ x) (hm : m ≫ g' = g₂) (φ₂ : Over.mk g₂.base ⟶ Y),
      φ₂.left = m.base ↔
        bundleChartSection E g₂ φ₂ = E.carrier.val.presheaf.map m.op a' := by
    rintro m _ rfl φ₂
    have h1 := map_bundleChartSection E m g' u
    have h2 : (Over.homMk m.base rfl : Over.mk (m ≫ g').base ⟶ Over.mk g'.base) ≫ u = φ₂ ↔
        φ₂.left = m.base := by
      constructor
      · rintro rfl
        exact Category.comp_id _
      · intro h
        exact Over.OverMorphism.ext ((Category.comp_id _).trans h.symm)
    rw [← h2]
    constructor
    · rintro rfl
      exact h1.symm
    · intro h
      have h3 := h1.symm.trans h.symm
      exact ((bundleChartSection_eq_iff E (m ≫ g') _ _).1 h3).symm.trans
        ((bundleChartSection_eq_iff E (m ≫ g') φ₂ _).1 rfl)
  obtain ⟨n, ⟨hn, hng⟩, hu⟩ := hcart.universal_property' φl g
  have hnb : ∀ m : z ⟶ (⟨Y.left, (X.toSchPseudofunctor.map Y.hom.op.toLoc).toFunctor.obj x.fiber⟩ :
      Pseudofunctor.CoGrothendieck X.toSchPseudofunctor), (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift
      φl m → φl = m.base := fun m hm => by
    have h := CategoryTheory.IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget _) φl m
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h.symm
  refine ⟨n, ⟨hng, ?_⟩, fun m hm => hu m ⟨?_, hm.1⟩⟩
  · exact ((hsec n g hng φ).1 (hnb n hn)).symm.trans hφ
  · have h := (hsec m g hm.1 φ).2 (hφ.trans hm.2.symm)
    have h' : φl = m.base := h
    rw [h']
    exact Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) m

end HodgeAtoms.Stack
