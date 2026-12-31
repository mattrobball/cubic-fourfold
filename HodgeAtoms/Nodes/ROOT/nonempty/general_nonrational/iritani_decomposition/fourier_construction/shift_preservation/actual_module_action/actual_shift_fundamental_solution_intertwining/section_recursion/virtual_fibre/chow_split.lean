module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A Chow class on a stack which is a finite disjoint union of open and closed substacks is the sum of the
pushforwards of its restrictions to them. -/
@[blueprint "HodgeAtoms.Stack.sum_pushforward_openChowRestriction"]
theorem sum_pushforward_openChowRestriction {k : Type u} [Field k] {J : Type} [Fintype J]
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsSeparatedDMFiniteType X)
    (part : ConePresentationPartition X J) (Z : J → StackOver (Spec (CommRingCat.of k)))
    (hZ : ∀ i, IsSeparatedDMFiniteType (Z i)) (f : ∀ i, StackOver.Hom (Z i) X)
    (hff : ∀ i b, ((f i).left.app b).toFunctor.Full ∧ ((f i).left.app b).toFunctor.Faithful)
    (hi : ∀ i, representableOpenImmersion X.X.toSchPseudofunctor (Z i).X.toSchPseudofunctor
      (f i).left)
    (hp : ∀ i, IsProperMorphismDMStacks (hZ i) hX (f i))
    (hmem : ∀ (i : J) (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ w, Nonempty (((f i).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
        (part.piece i).objects.prop ⟨op T⟩ x) (d : ℤ) (x : rationalChowGroup X.X d) :
    ∑ i, chowProperPushforward k d (hZ i) hX (f i) (hp i)
      (openChowRestriction (hZ i) hX (f i) (hi i) d x) = x := by
  have hD : ∀ i, IsSeparatedDMFiniteType ((part.piece i).toStackOver X) :=
    fun i => isSeparatedDMFiniteType_closedSubstack X hX (part.piece i)
  have hPr : ∀ i, IsProperMorphismDMStacks (hD i) hX ((part.piece i).inclusionOver X) :=
    fun i => closedSubstack_inclusionOver_isProper hX (part.piece i) (hD i)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (rationalChow_eq_sum_partition hX part hD hPr d x).symm
  have hobj : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (Z i).X.toSchPseudofunctor.obj T),
      (part.piece i).objects.prop T (((f i).left.app T).toFunctor.obj w) :=
    fun T w => (hmem i T.as.unop _).mp ⟨w, ⟨Iso.refl _⟩⟩
  obtain ⟨e, he, hec⟩ : ∃ e : StackOver.Hom (Z i) ((part.piece i).toStackOver X),
      e.left.IsFiberwiseEquiv ∧ CategoryStruct.comp (obj := StackInGroupoids.{u}) e.left
        ((part.piece i).inclusionOver X).left = (f i).left :=
    ⟨(part.piece i).liftOverStack (f i) hobj,
      ClosedSubstack.liftOverStack_isFiberwiseEquiv (part.piece i) (f i) hobj
        (fun T => (hff i T).1) (fun T => (hff i T).2)
        (fun T y hy => (hmem i T.as.unop y).mpr hy),
      ClosedSubstack.liftOverStack_comp (part.piece i) (f i) hobj⟩
  have hef : ∀ b, (e.left.app b).toFunctor.Full ∧ (e.left.app b).toFunctor.Faithful := fun b => by
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he b.as.unop
    exact ⟨this.full, this.faithful⟩
  have hid : representableOpenImmersion (Z i).X.toSchPseudofunctor (Z i).X.toSchPseudofunctor
      (𝟙 (Z i).X.toSchPseudofunctor) := by
    have h0 : IsTwoCartesian (A := (Z i).X) (B := (Z i).X) (C := (Z i).X) (D := (Z i).X)
        (𝟙 (Z i).X.toSchPseudofunctor) (𝟙 (Z i).X.toSchPseudofunctor)
        (𝟙 (Z i).X.toSchPseudofunctor) (𝟙 (Z i).X.toSchPseudofunctor) := by
      obtain ⟨sq, h1, h2, h3, -⟩ := (HodgeAtoms.isTwoCartesianWithCell_identity
        (𝟙 (Z i).X.toSchPseudofunctor : StackInGroupoids.Hom (Z i).X (Z i).X)).exists_square
      exact ⟨sq, h1, h2, h3⟩
    have h1 := isTwoCartesian_comp_full (v := (f i).left) (hff i) h0
    have a := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (f i).left
    exact representableOpenImmersion_of_twoCartesian (X := (Z i).X) (X' := (Z i).X) (Y := X.X)
      (Y' := (Z i).X) (isTwoCartesian_of_iso_bottom a (isTwoCartesian_swap
        (isTwoCartesian_of_iso_bottom a h1))) (hi i)
  have heo : representableOpenImmersion ((part.piece i).toStackOver X).X.toSchPseudofunctor
      (Z i).X.toSchPseudofunctor e.left := by
    have h := representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right
      (A := (Z i).X) (V := (Z i).X) (𝟙 (Z i).X.toSchPseudofunctor) hid e.left he
    have h' : Pseudofunctor.StrongTrans.vcomp (𝟙 (Z i).X.toSchPseudofunctor) e.left = e.left :=
      Category.id_comp (obj := StackInGroupoids.{u}) e.left
    rwa [h'] at h
  have hep := (equiv_isProper_flat_pureDimensionZero (hZ i) (hD i) e he).1
  obtain ⟨v, hv⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv (hZ i) (hD i) e he d).2
    (openChowRestriction (hD i) hX ((part.piece i).inclusionOver X) (part.isOpen i) d x)
  have h1 : openChowRestriction (hZ i) hX (f i) (hi i) d x = v := by
    rw [← openChowRestriction_comp (hZ i) (hD i) hX e ((part.piece i).inclusionOver X) (f i) hec heo
      (part.isOpen i) (hi i), ← hv]
    exact openChowRestriction_push_self_of_fullyFaithful (hZ i) (hD i) e hef heo hep d v
  rw [h1, ← hv]
  have gen : ∀ (g : StackOver.Hom (Z i) X) (hg : IsProperMorphismDMStacks (hZ i) hX g), g = f i →
      chowProperPushforward k d (hZ i) hX g hg v =
        chowProperPushforward k d (hZ i) hX (f i) (hp i) v := by
    rintro _ _ rfl
    rfl
  exact (gen _ (dmStackProperComposition (hZ i) (hD i) hX e _ hep (hPr i))
    (CategoryTheory.Over.OverMorphism.ext hec)).symm.trans (LinearMap.congr_fun
      (chowProperPushforward_comp k d (hZ i) (hD i) hX e _ hep (hPr i)).2 v)

end HodgeAtoms.Stack
