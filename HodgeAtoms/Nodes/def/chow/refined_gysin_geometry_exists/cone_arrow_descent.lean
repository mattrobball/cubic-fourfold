module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.normal_cone_clopen

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- Equality of arrows with a fixed underlying map to a separated DM stack
can be tested after restriction along a map meeting every nonempty clopen. -/
theorem coGrothendieck_eq_of_clopen_test {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {x y w : Q.X.toSchPseudofunctor.CoGrothendieck} (r : w ⟶ x)
    (hr : ∀ O : x.base.Opens, IsClosed (O : Set x.base) → Set.range r.base ⊆ O → O = ⊤)
    (a b : x ⟶ y) (hab : a.base = b.base) (he : r ≫ a = r ≫ b) : a = b := by
  obtain ⟨f, α⟩ := a
  obtain ⟨g, β⟩ := b
  change f = g at hab
  subst g
  have := Q.X.isGroupoid x.base
  have := Q.X.isGroupoid w.base
  let F := Q.X.toSchPseudofunctor
  let R := (F.map r.base.op.toLoc).toFunctor
  let k := (F.mapComp f.op.toLoc r.base.op.toLoc).inv.toNatTrans.app y.fiber
  have h : r.fiber ≫ R.map α ≫ k = r.fiber ≫ R.map β ≫ k := by
    have h' := Pseudofunctor.CoGrothendieck.Hom.congr he
    exact h'.trans (Category.comp_id _)
  have hmap : R.map α = R.map β := (cancel_mono k).mp ((cancel_epi r.fiber).mp h)
  obtain ⟨O, hO, hiff⟩ := dmStackAut_trivialLocus_isClosed Q hQ hsep (α ≫ inv β)
  have ht : O = ⊤ := hr O hO ((hiff _ r.base).mp (by
    rw [Functor.map_comp, Functor.map_inv, comp_inv_eq_id]
    exact hmap))
  have hid := (hiff _ (𝟙 x.base)).mpr (by rw [ht]; exact Set.subset_univ _)
  rw [Functor.map_comp, Functor.map_inv, comp_inv_eq_id] at hid
  let e := (F.mapId ⟨op x.base⟩).hom.toNatTrans
  have hα : (F.map (𝟙 x.base).op.toLoc).toFunctor.map α ≫ e.app _ = e.app _ ≫ α :=
    e.naturality α
  have hβ : (F.map (𝟙 x.base).op.toLoc).toFunctor.map β ≫ e.app _ = e.app _ ≫ β :=
    e.naturality β
  have hh : α = β := (cancel_epi (e.app x.fiber)).mp
    (hα.symm.trans ((congrArg (· ≫ e.app _) hid).trans hβ))
  subst β
  rfl

/-- An arrow over the projection of a normal cone followed by h factors
through any given arrow over the projection, with the second arrow over h. -/
theorem exists_arrow_over_normalCone_base {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {U T : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (X : Q.X.toSchPseudofunctor.obj ⟨op i.normalCone⟩)
    (W : Q.X.toSchPseudofunctor.obj ⟨op U⟩)
    {y : Q.X.toSchPseudofunctor.CoGrothendieck}
    (m : (⟨i.normalCone, X⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨U, W⟩)
    (hm : m.base = i.normalConeToBase) (h : U ⟶ y.base)
    (a : (⟨i.normalCone, X⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y)
    (ha : a.base = i.normalConeToBase ≫ h) :
    ∃ g : (⟨U, W⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y, g.base = h ∧ a = m ≫ g := by
  let z : Over.mk (𝟙 U) ⟶ Over.mk i.normalConeToBase :=
    CartesianMonoidalCategory.toUnit _ ≫ gradedRelativeSpecVertex i.normalConeAlgebra
  have hz : z.left ≫ i.normalConeToBase = 𝟙 U := Over.w z
  let P := Pseudofunctor.CoGrothendieck.forget Q.X.toSchPseudofunctor
  let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨U, W⟩
  have := Q.X.isGroupoid i.normalCone
  have hc : P.IsStronglyCartesian m.base m := isStronglyCartesian_of_isIso_fiber m
  have hi : P.IsHomLift (𝟙 U) (𝟙 w) := IsHomLift.map P (𝟙 w)
  obtain ⟨r, ⟨hr, hrm⟩, -⟩ := Functor.IsStronglyCartesian.universal_property P m.base m
    z.left (𝟙 U) (by rw [hm, hz]) (𝟙 w)
  have hr' : r.base = z.left := (@IsHomLift.eq_of_isHomLift _ _ _ _ P w ⟨i.normalCone, X⟩ z.left r hr).symm
  refine ⟨r ≫ a, ?_, ?_⟩
  · change r.base ≫ a.base = h
    rw [hr', ha, ← Category.assoc, hz, Category.id_comp]
  · apply coGrothendieck_eq_of_clopen_test Q hQ hsep r
    · intro O hO hsub
      rw [hr'] at hsub
      exact eq_top_of_isClosed_of_range_subset i z.left hz O hO hsub
    · change a.base = m.base ≫ r.base ≫ a.base
      rw [hm, hr', ha, ← Category.assoc z.left, hz]
      exact congrArg (i.normalConeToBase ≫ ·) (Category.id_comp h).symm
    · rw [← Category.assoc r m, hrm, Category.id_comp]

end HodgeAtoms.Stack
