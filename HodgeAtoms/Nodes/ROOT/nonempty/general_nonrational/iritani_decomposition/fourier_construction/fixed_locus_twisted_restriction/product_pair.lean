module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- On pairs of proper images of fundamental classes the two definitions of
exterior product agree. Both use the class of the same double pullback. -/
theorem bigJFixed_product_pair {K : Type} [Field K]
    {X Y P I J R S : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hI : IsSeparatedDMFiniteType I) (hJ : IsSeparatedDMFiniteType J)
    (i : StackOver.Hom I X) (hi : IsProperMorphismDMStacks hI hX i)
    (j : StackOver.Hom J Y) (hj : IsProperMorphismDMStacks hJ hY j)
    (hR : IsSeparatedDMFiniteType R) (hS : IsSeparatedDMFiniteType S)
    (r : StackOver.Hom R P) (hr : IsProperMorphismDMStacks hR hP r)
    (s : StackOver.Hom S P) (hs : IsProperMorphismDMStacks hS hP s)
    (m : StackOver.Hom R I) (n : StackOver.Hom S J)
    (sqI : IsTwoCartesian m.left r.left i.left x.left)
    (sqJ : IsTwoCartesian n.left s.left j.left y.left)
    {a b : ℤ} {d e : ℕ} (ha : b + d = a + b) (hb : a + e = a + b) :
    let f : StackOver.Hom R Y := show R.toOver ⟶ Y.toOver from r ≫ y
    let g : StackOver.Hom S X := show S.toOver ⟶ X.toOver from s ≫ x
    ∀ (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left d)
      (hg : IsFlatMorphismDMStacks g.left) (he : IsPureRelativeDimensionDMStacks g.left e),
      chowProperPushforward K (a+b) hR hP r hr
        (rationalChowReindex ha (rationalChowFlatPullback hR hY f hf d hd b
          (chowProperPushforward K b hJ hY j hj
            (closedSubstackFundamentalChowClass J hJ (ClosedSubstack.top _) b)))) =
      chowProperPushforward K (a+b) hS hP s hs
        (rationalChowReindex hb (rationalChowFlatPullback hS hX g hg e he a
          (chowProperPushforward K a hI hX i hi
            (closedSubstackFundamentalChowClass I hI (ClosedSubstack.top _) a)))) := by
  intro f g hf hd hg he
  let W := StackOver.twoFibreProduct r s
  let u := StackOver.twoFibreProductFst r s
  let v := StackOver.twoFibreProductSnd r s
  have hW := twoFibreProduct_dmFiniteType hS hP hR s r
  have sq : IsTwoCartesian v.left u.left s.left r.left := isTwoCartesian_snd_fst r.left s.left
  have hu := isProperMorphismDMStacks_of_isTwoCartesian hS hP hW hR hs sq
  have hv := isProperMorphismDMStacks_of_isTwoCartesian hR hP hW hS hr (isTwoCartesian_swap sq)
  let w : StackOver.Hom W P := show W.toOver ⟶ P.toOver from u ≫ r
  have hw := dmStackProperComposition hW hR hP u r hu hr
  let vn : StackOver.Hom W J := show W.toOver ⟶ J.toOver from v ≫ n
  let um : StackOver.Hom W I := show W.toOver ⟶ I.toOver from u ≫ m
  have h₁ : IsTwoCartesian vn.left u.left j.left f.left :=
    isTwoCartesian_paste_left sqJ sq rfl rfl
  have h₂ : IsTwoCartesian um.left v.left i.left g.left :=
    isTwoCartesian_paste_left sqI (isTwoCartesian_swap sq) rfl rfl
  exact (bigJFixed_product_push hY hJ hR hW hP j hj f hf d hd vn u hu h₁ r hr
    w hw ⟨Iso.refl _⟩ b _ ha).trans
      (bigJFixed_product_push hX hI hS hW hP i hi g hg e he um v hv h₂ s hs
        w hw sq.twoCell a _ hb).symm

end HodgeAtoms
