module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)

/-- Isomorphic flat maps of stacks have the same pullback on rational Chow groups. -/
theorem rationalChowFlatPullback_eq_of_cell {X Z : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hZ : IsSeparatedDMFiniteType Z) (f g : StackOver.Hom X Z) (h : Cell(X.X,Z.X;f.left,g.left))
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left) (r : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left r) (dg : IsPureRelativeDimensionDMStacks g.left r) (k : ℤ)
    (x : rationalChowGroup Z.X k) :
    rationalChowFlatPullback hX hZ f hf r df k x = rationalChowFlatPullback hX hZ g hg r dg k x := by
  obtain ⟨h⟩ := h
  have he : (𝟙 X.toOver : StackOver.Hom X X).left.IsFiberwiseEquiv := StackInGroupoids.Hom.isFiberwiseEquiv_id X.X
  have hp := (equiv_isProper_flat_pureDimensionZero hX hX (𝟙 X.toOver) he).1
  exact (rationalChowFlatPullback_eq_pushforward_of_equiv hX hX hZ (𝟙 X.toOver) he hp f g
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f.left ≪≫ h⟩ hf hg r df dg k x).trans
    (rationalChowFlatPullback_eq_pushforward_of_equiv hX hX hZ (𝟙 X.toOver) he hp g g
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g.left⟩ hg hg r dg dg k x).symm

/-- Flat pullback along a map isomorphic to a composite. -/
theorem flatPullback_comp_of_cell {X Y Z : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z) (p : StackOver.Hom X Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (hp : IsFlatMorphismDMStacks p.left) (r s t : ℕ) (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left s) (dp : IsPureRelativeDimensionDMStacks p.left t)
    (h : Cell(X.X,Z.X;f.left.vcomp g.left,p.left)) (hd : s + r = t)
    (i j : ℤ) (hj : i + (s : ℤ) = j) (x : rationalChowGroup Z.X i)
    (y : rationalChowGroup Y.X j) (hy : HEq (rationalChowFlatPullback hY hZ g hg s dg i x) y) :
    HEq (rationalChowFlatPullback hX hY f hf r df j y) (rationalChowFlatPullback hX hZ p hp t dp i x) := by
  subst j t
  obtain ⟨h₁, h₂, H⟩ := rationalChowFlatPullback_comp hX hY hZ f g hf hg r s df dg i
  rw [← eq_of_heq hy, ← H x, ← rationalChowFlatPullback_eq_of_cell hX hZ _ p h h₁ hp (s + r) h₂ dp i x]
  exact rationalChowReindex_heq _ _

/-- A flat map to a stack lifts to any equivalent stack, with the same pulled back classes. -/
theorem exists_flat_lift_of_equiv {Q Z Z' : StackOver S₀} (hQ : IsSeparatedDMFiniteType Q)
    (hZ : IsSeparatedDMFiniteType Z) (hZ' : IsSeparatedDMFiniteType Z') (E : StackOver.Hom Z Z')
    (hE : E.left.IsFiberwiseEquiv) (hEf : IsFlatMorphismDMStacks E.left)
    (hE₀ : IsPureRelativeDimensionDMStacks E.left 0) (u' : StackOver.Hom Q Z')
    (hf : IsFlatMorphismDMStacks u'.left) (h₀ : IsPureRelativeDimensionDMStacks u'.left 0) :
    ∃ u : StackOver.Hom Q Z, Cell(Q.X,Z'.X;u.left.vcomp E.left,u'.left) ∧
      ∃ (f : IsFlatMorphismDMStacks u.left) (z : IsPureRelativeDimensionDMStacks u.left 0),
        ∀ (i : ℤ) (w' : rationalChowGroup Z'.X i) (w : rationalChowGroup Z.X i),
          HEq (rationalChowFlatPullback hZ hZ' E hEf 0 hE₀ i w') w →
          HEq (rationalChowFlatPullback hQ hZ u f 0 z i w) (rationalChowFlatPullback hQ hZ' u' hf 0 h₀ i w') := by
  obtain ⟨e', he', ⟨c⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv E hE
  let u : StackOver.Hom Q Z := (show Q.toOver ⟶ Z.toOver from u' ≫ e')
  let i := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u.left
  obtain ⟨f, z⟩ := (flat_pure_of_equiv u u' (Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Q.X) e' he' i.hom.as (fun U => by
      simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
        (Pseudofunctor.StrongTrans.isoApp i U).isIso_hom) hQ hZ').2.2 0 hf h₀
  have cell : Cell(Q.X,Z'.X;u.left.vcomp E.left,u'.left) :=
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) u'.left e'.left E.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u'.left c ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) u'.left⟩
  exact ⟨u, cell, f, z, fun i w' w h => flatPullback_comp_of_cell hQ hZ hZ' u E u' f hEf hf 0 0 0 z hE₀ h₀
    cell rfl i i (add_zero _) w' w h⟩

/-- Refined Gysin of equal classes in equal degrees. -/
theorem refinedGysin_heq {N Y X : StackOver S₀} (hN : IsSeparatedDMFiniteType N) (hY : IsSeparatedDMFiniteType Y)
    (hX : IsSeparatedDMFiniteType X) (i : StackOver.Hom N Y) (g : StackOver.Hom X Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a)
    (y : rationalChowGroup X.X b) (hxy : HEq x y) :
    HEq (refinedGysin hN hY hX i g d hi a x) (refinedGysin hN hY hX i g d hi b y) := by
  subst h
  rw [eq_of_heq hxy]

end HodgeAtoms.Stack
