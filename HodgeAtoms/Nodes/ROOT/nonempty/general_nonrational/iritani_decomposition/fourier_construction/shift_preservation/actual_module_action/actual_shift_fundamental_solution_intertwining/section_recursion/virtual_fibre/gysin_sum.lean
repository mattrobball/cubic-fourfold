module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.point_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.open_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.chow_split
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Let `E` be an obstruction theory of `X ⟶ B` and let `i : T' ⟶ T` be a regular closed immersion of
codimension one, `B` lying over `T`. Suppose the fibre product of `X` with `T'` is a finite disjoint union of
open and closed substacks on each of which `E` pulls back to a given obstruction theory. Then the intersection
of the virtual class of `E` with `T'` is the sum of the virtual classes of these theories. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_virtualClass_eq_sum"]
theorem refinedGysin_virtualClass_eq_sum {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} (hbb : b - ((1 : ℕ) : ℤ) = b') {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension 1 i.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀) (J : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let W := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom W X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    ∀ (hW : IsSeparatedDMFiniteType W)
      (hB' : SmoothAlgebraicStackOfDimension B' b')
      (_ : ∀ V, (j.left.app V).toFunctor.Full ∧ (j.left.app V).toFunctor.Faithful)
      {ι : Type} [Fintype ι] (part : ConePresentationPartition W ι)
      (Z : ι → StackOver (Spec (CommRingCat.of K))) (hZ : ∀ x, IsSeparatedDMFiniteType (Z x))
      (h : ∀ x, StackOver.Hom (Z x) W)
      (_ : ∀ x V, ((h x).left.app V).toFunctor.Full ∧ ((h x).left.app V).toFunctor.Faithful)
      (_ : ∀ x, representableOpenImmersion W.X.toSchPseudofunctor (Z x).X.toSchPseudofunctor (h x).left)
      (hp : ∀ x, IsProperMorphismDMStacks (hZ x) hW (h x))
      (_ : ∀ x (S : Scheme.{0}) (w : W.X.toSchPseudofunctor.obj ⟨op S⟩),
        (∃ y, Nonempty (((h x).left.app ⟨op S⟩).toFunctor.obj y ≅ w)) ↔
          (part.piece x).objects.prop ⟨op S⟩ w)
      (C : ι → StackOver (Spec (CommRingCat.of K)))
      (hC : ∀ x, SmoothAlgebraicStackOfDimension (C x) b')
      (ℓ : ∀ x, StackOver.Hom (C x) B') (_ : ∀ x, (ℓ x).left.IsFiberwiseEquiv)
      (k : ∀ x, StackInGroupoids.Hom (C x).X B.X)
      (_ : ∀ x, Nonempty (((ℓ x).left ≫ j.left :
        (C x).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k x))
      (q : ∀ x, StackOver.Hom (Z x) (C x))
      (F : ∀ x, RelativePerfectObstructionTheory (X := (Z x).X) (Y := (C x).X) (q x).left (hZ x).1 (hC x).1)
      (s₁ s₀ : ι → ℕ) (I : ∀ x, BehrendFantechiConeWitness (E := F x) (hZ x) (hC x) (q x) (s₁ x) (s₀ x))
      (_ : ∀ x, ∃ e : (((h x).left ≫ g.left) ≫ p.left :
          (Z x).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ (q x).left ≫ k x,
        E.IsBaseChangeCompatible (X := X.X) (B := B.X) (X' := (Z x).X) (B' := (C x).X) (F x)
          ((h x).left ≫ g.left) (k x) e)
      (d : ℤ) (hd : b + (r₀ : ℤ) - r₁ - ((1 : ℕ) : ℤ) = d)
      (hdx : ∀ x, b' + (s₀ x : ℤ) - s₁ x = d),
      rationalChowReindex (X := W.X) hd
          (refinedGysin hT' hT hX i test 1 hi _ (behrendFantechiVirtualClass hX hB p E J)) =
        ∑ x, chowProperPushforward K d (hZ x) hW (h x) (hp x)
          (rationalChowReindex (X := (Z x).X) (hdx x)
            (behrendFantechiVirtualClass (hZ x) (hC x) (q x) (F x) (I x))) := by
  subst hbb
  intro test W B' g j hW hB' hj ι _ part Z hZ h hff ho hp hm C hC ℓ hℓ k hk q F s₁ s₀ I hc d hd hdx
  obtain ⟨p', e, sq⟩ := exists_fibreSquare p t i
  obtain ⟨sq0, apex, first, second, comm⟩ := id sq
  obtain ⟨E', -, compat, hr'⟩ := E.exists_compatibleBaseChange (hX' := hW.1) (hB' := hB'.1)
    g.left j.left e sq0 apex first second comm
    (RelativeDmCotangentPresentation.ofSmoothAtlas hW.1 hB'.1 hB'.1.nonempty_smoothAtlas.some)
  obtain ⟨J'⟩ := relativeBehrendFantechiConePresentation hW hB' p' E'
    (E'.coneHypotheses_of_hasRanks hW hB' p' (hr' _ _ hr))
  have spec := behrendFantechiVirtualClass_regularSpecialization hX hT' hT hB p t i hi E J
    hB' p' e sq E' compat J'
  have hd' : b - ((1 : ℕ) : ℤ) + (r₀ : ℤ) - r₁ = d := by omega
  have hs : rationalChowReindex (X := W.X) hd
      (refinedGysin hT' hT hX i test 1 hi _ (behrendFantechiVirtualClass hX hB p E J)) =
      rationalChowReindex (X := W.X) hd' (behrendFantechiVirtualClass hW hB' p' E' J') :=
    (rationalChowReindex_trans _ _ _).symm.trans (congrArg (rationalChowReindex (X := W.X) hd') spec)
  rw [hs]
  refine (sum_pushforward_openChowRestriction hW part Z hZ h hff ho hp hm d _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  have hdd : b - ((1 : ℕ) : ℤ) + (r₀ : ℤ) - r₁ = b - ((1 : ℕ) : ℤ) + (s₀ x : ℤ) - s₁ x := by
    rw [hd', hdx x]
  have ho' := openChowRestriction_virtualClass_of_common_pullback hX hW (hZ x) hB hB' (hC x) p p' (q x)
    g j (h x) (ℓ x) (hℓ x) (k x) (hk x) hj (ho x) e sq E E' (F x) compat (hc x) J' (I x) hdd
  rw [← ho']
  exact (openChowRestriction_reindex (hZ x) hW (h x) (ho x) hd' _).trans
    (rationalChowReindex_trans _ _ _).symm

end HodgeAtoms.Stack
