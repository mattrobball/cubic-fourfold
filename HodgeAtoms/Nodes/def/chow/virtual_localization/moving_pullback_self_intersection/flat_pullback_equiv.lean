module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

/-!
# Flat pullback and proper pushforward along an equivalence

Pushforward along a composite, and the flat pullback along a map which becomes a given map after
an equivalence of the source.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
  (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)
  (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
  (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Z)

/-- Proper pushforward commutes with transport along an equality of degrees. -/
theorem chowProperPushforward_reindex (p : StackOver.Hom X Y)
    (hp : IsProperMorphismDMStacks hX hY p) {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a) :
    chowProperPushforward K b hX hY p hp (rationalChowReindex h x) =
      rationalChowReindex h (chowProperPushforward K a hX hY p hp x) := by
  subst h
  exact (congrArg (fun y => chowProperPushforward K a hX hY p hp y)
    (rationalChowReindex_rfl x)).trans (rationalChowReindex_rfl _).symm

/-- Pushforward along `r = p ≫ q` is pushforward along `p` followed by pushforward along `q`. -/
theorem chowProperPushforward_of_comp_eq (k : ℤ) (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (r : StackOver.Hom X Z)
    (e : CategoryStruct.comp (X := StackOver.toOver X) (Y := StackOver.toOver Y)
      (Z := StackOver.toOver Z) p q = r)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (hr : IsProperMorphismDMStacks hX hZ r) (x : rationalChowGroup X.X k) :
    chowProperPushforward K k hX hZ r hr x =
      chowProperPushforward K k hY hZ q hq (chowProperPushforward K k hX hY p hp x) := by
  subst e
  exact LinearMap.congr_fun (chowProperPushforward_comp K k hX hY hZ p q hp hq).2 x

/-- Along an equivalence, pushforward after flat pullback is the identity. -/
theorem chowProperPushforward_flatPullback_of_equiv (e : StackOver.Hom X Y)
    (he : e.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hX hY e)
    (hf : IsFlatMorphismDMStacks e.left) (hd : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ) (γ : rationalChowGroup Y.X k) :
    chowProperPushforward K k hX hY e hp
      (rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hX hY e hf 0 hd k γ)) = γ :=
  (chowProperPushforward_reindex hX hY e hp (Int.add_zero k) _).trans
    ((rationalChowReindex_apply _ _).trans (chowIso_push_pull hX hY e hf hd hp he k γ))

/-- Let `e : X ⟶ Y` be an equivalence and `f : Y ⟶ Z` a flat morphism such that `e ≫ f` is
isomorphic to `g`. Then flat pullback along `f` is flat pullback along `g` followed by pushforward
along `e`. -/
theorem rationalChowFlatPullback_eq_pushforward_of_equiv (e : StackOver.Hom X Y)
    (he : e.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hX hY e)
    (f : StackOver.Hom Y Z) (g : StackOver.Hom X Z)
    (cell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor)) (e.left.vcomp f.left) g.left))
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left) (r : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left r) (k : ℤ) (x : rationalChowGroup Z.X k) :
    rationalChowFlatPullback hY hZ f hf r df k x =
      chowProperPushforward K (k + (r : ℤ)) hX hY e hp
        (rationalChowFlatPullback hX hZ g hg r dg k x) := by
  obtain ⟨-, heF, heD⟩ := equiv_isProper_flat_pureDimensionZero hX hY e he
  obtain ⟨hc, dc, hEq⟩ := rationalChowFlatPullback_comp hX hY hZ e f heF hf 0 r heD df k
  obtain ⟨c⟩ := cell
  have h1 := LinearMap.congr_fun (dmFlatPullbackIsoInvariance hX hZ _ g c hc hg r dc dg k) x
  refine (chowProperPushforward_flatPullback_of_equiv hX hY e he hp heF heD (k + (r : ℤ))
    (rationalChowFlatPullback hY hZ f hf r df k x)).symm.trans
      (congrArg (fun y => chowProperPushforward K (k + (r : ℤ)) hX hY e hp y) ?_)
  refine (congrArg (fun y => rationalChowReindex (Int.add_zero (k + (r : ℤ))) y)
    (hEq x).symm).trans ?_
  exact (rationalChowReindex_trans _ _ _).trans ((rationalChowReindex_rfl _).trans h1)

/-- Flat pullback along the identity, as a transport of degrees. -/
theorem rationalChowFlatPullback_id_eq_reindex
    (hf : IsFlatMorphismDMStacks (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left)
    (hd : IsPureRelativeDimensionDMStacks (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left 0)
    (k : ℤ) (x : rationalChowGroup X.X k) :
    rationalChowFlatPullback hX hX (𝟙 (StackOver.toOver X)) hf 0 hd k x =
      rationalChowReindex (Int.add_zero k).symm x := by
  obtain ⟨_, _, h⟩ := rationalChowFlatPullback_id X hX
  refine Eq.trans ?_ (congrArg (fun y => rationalChowReindex (Int.add_zero k).symm y) (h k x))
  exact ((rationalChowReindex_trans _ _ _).trans (rationalChowReindex_rfl _)).symm

end HodgeAtoms.Stack
