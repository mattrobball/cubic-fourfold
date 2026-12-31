module

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smoothing_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

variable {K : Type} [Field K] {A X Y Q M B : StackOver (Spec (CommRingCat.of K))}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of K)))) inferInstance _ _ _
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
/-- Isomorphic maps of stacks, after forgetting the base. -/
local notation "Two(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X A) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X B))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- An equivalence of stacks is a representable open immersion. -/
theorem bigJFixed_equiv_open (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) :
    Open(X,Y; e.left) := by
  have h := representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right _
    (representableOpenImmersion_id X.X) e.left he
  have : (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor).vcomp e.left = e.left :=
    Category.id_comp (obj := StackInGroupoids) e.left
  rwa [this] at h

/-- Isomorphic open immersions restrict Chow classes in the same way. -/
theorem bigJFixed_open_iso (hA : IsSeparatedDMFiniteType A) (hX : IsSeparatedDMFiniteType X)
    (f g : StackOver.Hom A X) (σ : Two(A,X; f.left, g.left))
    (hf : Open(A,X; f.left)) (hg : Open(A,X; g.left)) (k : ℤ) (z : rationalChowGroup X.X k) :
    openChowRestriction hA hX f hf k z = openChowRestriction hA hX g hg k z := by
  obtain ⟨σ⟩ := σ
  rw [openChowRestriction_apply, openChowRestriction_apply]
  exact congrArg _ (LinearMap.congr_fun (dmFlatPullbackIsoInvariance hA hX f g σ _ _ 0 _ _ k) z)

/-- Restricting along an equivalence undoes the pushforward along it. -/
theorem bigJFixed_restrict_push (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hX hY e)
    (ho : Open(X,Y; e.left)) (k : ℤ) (a : rationalChowGroup X.X k) :
    openChowRestriction hX hY e ho k (chowProperPushforward K k hX hY e hp a) = a := by
  apply (chowProperPushforward_bijective_of_fiberwiseEquiv hX hY e he k).1
  rw [openChowRestriction_apply]
  exact chowProperPushforward_flatPullback_of_equiv hX hY e he hp _ _ k _

/-- Two stacks equivalent to `M` with classes having the same image on `M`:
an open part of the first is an open part of the second, compatibly with the
maps to `M`, and the two classes restrict to the same class on it. -/
theorem bigJFixed_open_model (hX : IsSeparatedDMFiniteType X) (hM : IsSeparatedDMFiniteType M)
    (hQ : IsSeparatedDMFiniteType Q) (hB : IsSeparatedDMFiniteType B)
    (e : StackOver.Hom X M) (f : StackOver.Hom Q M)
    (ee : e.left.IsFiberwiseEquiv) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hM e) (hf : IsProperMorphismDMStacks hQ hM f)
    (j : StackOver.Hom B X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor B.X.toSchPseudofunctor j.left) :
    ∃ w : StackOver.Hom B Q,
      Nonempty ((w.left ≫ f.left : B.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
        j.left ≫ e.left) ∧
      ∃ hw : representableOpenImmersion Q.X.toSchPseudofunctor B.X.toSchPseudofunctor w.left,
        ∀ (k : ℤ) (a : rationalChowGroup X.X k) (b : rationalChowGroup Q.X k),
          chowProperPushforward K k hX hM e hp a = chowProperPushforward K k hQ hM f hf b →
          openChowRestriction hB hX j hj k a = openChowRestriction hB hQ w hw k b := by
  obtain ⟨f', ef', ⟨c⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv f ef
  let t : StackOver.Hom B M := cmp j e
  let w : StackOver.Hom B Q := cmp t f'
  have ht : Open(B,M; t.left) := representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right j.left hj e.left ee
  have hw : Open(B,Q; w.left) := representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right t.left ht f'.left ef'
  have key {a b d : SchPseudofunctor} (t : a ⟶ b) (g : b ⟶ d) (f : d ⟶ b) (c : g ≫ f ≅ 𝟙 b) :
      Nonempty ((t ≫ g) ≫ f ≅ t) :=
    ⟨Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ c ≪≫ Bicategory.rightUnitor _⟩
  have cell : Two(B,M; w.left.vcomp f.left, t.left) := key t.left f'.left f.left c
  refine ⟨w, cell, hw, fun k a b h => ?_⟩
  have oe := bigJFixed_equiv_open e ee
  have of := bigJFixed_equiv_open f ef
  let s : StackOver.Hom B M := cmp w f
  have hs : Open(B,M; s.left) := representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right w.left hw f.left ef
  rw [← bigJFixed_restrict_push hX hM e ee hp oe k a, ← bigJFixed_restrict_push hQ hM f ef hf of k b, h,
    openChowRestriction_comp hB hX hM j e t rfl hj oe ht,
    openChowRestriction_comp hB hQ hM w f s rfl hw of hs]
  exact bigJFixed_open_iso hB hM t s ⟨cell.some.symm⟩ ht hs k _

end HodgeAtoms
