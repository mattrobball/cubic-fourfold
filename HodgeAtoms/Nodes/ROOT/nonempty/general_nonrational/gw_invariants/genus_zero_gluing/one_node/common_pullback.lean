module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
local notation "Der(" X ")" => DerivedCategory.{1} (DifferentialStackModules X)

/-- Complexes pulled back along the two ways `P ⟶ Q ⟶ X` and `P ⟶ Z ⟶ W ⟶ X` around a diagram of stacks. -/
theorem nonempty_pulled_complex {P Q X W Z : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (hQ : IsDeligneMumford Q) (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom P Q) (g : StackInGroupoids.Hom Q X) (a : StackInGroupoids.Hom W X)
    (z : StackInGroupoids.Hom Z W) (v : StackInGroupoids.Hom P Z)
    (e : Cell(P, X; f.vcomp g, (v.vcomp z).vcomp a)) {K : Der(X)} {KQ : Der(Q)} {KW : Der(W)} {KZ : Der(Z)}
    {KP : Der(P)} (θQ : Nonempty (KQ ≅ (dmStackDerivedPullback g hX hQ).obj K))
    (θW : (dmStackDerivedPullback a hX hW).obj K ≅ KW) (θZ : (dmStackDerivedPullback z hW hZ).obj KW ≅ KZ)
    (θP : (dmStackDerivedPullback f hQ hP).obj KQ ≅ KP) :
    Nonempty (KP ≅ (dmStackDerivedPullback v hZ hP).obj KZ) := by
  obtain ⟨e⟩ := e
  obtain ⟨θQ⟩ := θQ
  obtain ⟨c₁⟩ := nonempty_dmStackDerivedPullback_comp_iso g f (f.vcomp g) rfl hX hQ hP
  obtain ⟨c₂⟩ := nonempty_dmStackDerivedPullback_comp_iso a (v.vcomp z) ((v.vcomp z).vcomp a) rfl hX hW hP
  obtain ⟨c₃⟩ := nonempty_dmStackDerivedPullback_comp_iso z v (v.vcomp z) rfl hW hZ hP
  exact ⟨θP.symm ≪≫ (dmStackDerivedPullback f hQ hP).mapIso θQ ≪≫ c₁.app K ≪≫
    (dmEtaleDerivedTwoMorphism hX hP e).app K ≪≫ (c₂.app K).symm ≪≫
    (c₃.app ((dmStackDerivedPullback a hX hW).obj K)).symm ≪≫
    (dmStackDerivedPullback v hZ hP).mapIso ((dmStackDerivedPullback z hW hZ).mapIso θW ≪≫ θZ)⟩

/-- **Comparison of classes on a common cover.** Let `P` map to `Q` and to `D`, and let `D` map to `Z` and to
`Z₂`, such that `P ⟶ D ⟶ Z` factors through `Q`. If classes of `Z` and `Z₂` have the same pullback to `D`, and
classes of `Z₂` and `Q` the same pullback to `P`, and pullback from `Q` to `P` is injective, then the class of
`Z` pulls back to the class of `Q`. -/
theorem flatPullback_heq_of_common {P Q D Z Z₂ : StackOver S₀} (hP : IsSeparatedDMFiniteType P)
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsSeparatedDMFiniteType D) (hZ : IsSeparatedDMFiniteType Z)
    (hZ₂ : IsSeparatedDMFiniteType Z₂) {l : ℕ}
    (f : StackOver.Hom P Q) (hf : IsFlatMorphismDMStacks f.left) (df : IsPureRelativeDimensionDMStacks f.left l)
    (inj : ∀ k, Function.Injective (rationalChowFlatPullback hP hQ f hf l df k))
    (u : StackOver.Hom Q Z) (hu : IsFlatMorphismDMStacks u.left) (du : IsPureRelativeDimensionDMStacks u.left 0)
    (L : StackOver.Hom P D) (hL : IsFlatMorphismDMStacks L.left) (dL : IsPureRelativeDimensionDMStacks L.left 0)
    (w : StackOver.Hom D Z) (hw : IsFlatMorphismDMStacks w.left) (dw : IsPureRelativeDimensionDMStacks w.left l)
    (w₂ : StackOver.Hom D Z₂) (hw₂ : IsFlatMorphismDMStacks w₂.left)
    (dw₂ : IsPureRelativeDimensionDMStacks w₂.left 0)
    (v : StackOver.Hom P Z₂) (hv : IsFlatMorphismDMStacks v.left) (dv : IsPureRelativeDimensionDMStacks v.left 0)
    (e₁ : Cell(P.X, Z.X; L.left.vcomp w.left, f.left.vcomp u.left))
    (e₂ : Cell(P.X, Z₂.X; L.left.vcomp w₂.left, v.left))
    {k k₂ kQ : ℤ} (hk : k + ((0 : ℕ) : ℤ) = kQ) (hk₂ : k + (l : ℤ) = k₂)
    (x : rationalChowGroup Z.X k) (x₂ : rationalChowGroup Z₂.X k₂) (y : rationalChowGroup Q.X kQ)
    (h₁ : HEq (rationalChowFlatPullback hD hZ w hw l dw k x) (rationalChowFlatPullback hD hZ₂ w₂ hw₂ 0 dw₂ k₂ x₂))
    (h₂ : HEq (rationalChowFlatPullback hP hZ₂ v hv 0 dv k₂ x₂) (rationalChowFlatPullback hP hQ f hf l df kQ y)) :
    HEq (rationalChowFlatPullback hQ hZ u hu 0 du k x) y := by
  let t : StackOver.Hom P Z := (show P.toOver ⟶ Z.toOver from f ≫ u)
  obtain ⟨ht, dt, -⟩ := rationalChowFlatPullback_comp hP hQ hZ f u hf hu l 0 df du k
  have dt' : IsPureRelativeDimensionDMStacks t.left l := by
    have h := dt
    rwa [Nat.zero_add] at h
  subst kQ k₂
  refine heq_of_eq (inj _ (eq_of_heq ?_))
  have a₁ := flatPullback_comp_of_cell hP hQ hZ f u t hf hu ht l 0 l df du dt' ⟨Iso.refl _⟩ (Nat.zero_add l) k _
    rfl x _ HEq.rfl
  have a₂ := flatPullback_comp_of_cell hP hD hZ L w t hL hw ht 0 l l dL dw dt' e₁ (Nat.add_zero l) k _
    rfl x _ HEq.rfl
  have a₃ := flatPullback_comp_of_cell hP hD hZ₂ L w₂ v hL hw₂ hv 0 0 0 dL dw₂ dv e₂ rfl (k + (l : ℤ))
    (k + (l : ℤ)) (add_zero _) x₂ (rationalChowFlatPullback hD hZ w hw l dw k x) h₁.symm
  exact a₁.trans (a₂.symm.trans (a₃.trans h₂))

end HodgeAtoms.Stack
