module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_swap
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- Pull back both factors through a product tower. The total projection may
be specified separately up to a 2-isomorphism. -/
theorem bigJFixed_product_flat_both {K : Type} [Field K]
    {X Y V W P Q U : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P) (hQ : IsSeparatedDMFiniteType Q)
    (hU : IsSeparatedDMFiniteType U)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (v : StackOver.Hom Q V) (z : StackOver.Hom Q Y)
    (v' : StackOver.Hom U V) (w : StackOver.Hom U W)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (vz : IsTwoCartesian v.left z.left V.toBase Y.toBase)
    (vw : IsTwoCartesian v'.left w.left V.toBase W.toBase)
    (f : StackOver.Hom V X) (g : StackOver.Hom W Y)
    (p : StackOver.Hom Q P) (q : StackOver.Hom U Q) (m : StackOver.Hom U P)
    (cp : IsTwoCartesian v.left p.left f.left x.left)
    (cq : IsTwoCartesian w.left q.left g.left z.left)
    (ez : (p.left ≫ y.left : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ z.left)
    (ev : (q.left ≫ v.left : U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) ≅ v'.left)
    (em : (q.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left)
    (r s : ℕ) (hf : IsFlatMorphismDMStacks f.left) (df : IsPureRelativeDimensionDMStacks f.left r)
    (hg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left s)
    (hm : IsFlatMorphismDMStacks m.left) (dm : IsPureRelativeDimensionDMStacks m.left (r+s))
    (a b : ℤ) (α : rationalChowGroup X.X a) (β : rationalChowGroup Y.X b) :
    rationalChowReindex (show a+b+((r+s : ℕ) : ℤ) = (a+r)+(b+s) by omega)
      (rationalChowFlatPullback hU hP m hm (r+s) dm _
        ((bigJFixed_chow_product hX hY hP x y xy a b).exists.choose α β)) =
    (bigJFixed_chow_product hV hW hU v' w vw (a+r) (b+s)).exists.choose
      (rationalChowFlatPullback hV hX f hf r df a α)
      (rationalChowFlatPullback hW hY g hg s dg b β) := by
  obtain ⟨hp, dp⟩ := isFlat_and_pure_of_isTwoCartesian_left cp hf df
  obtain ⟨hq, dq⟩ := isFlat_and_pure_of_isTwoCartesian_left cq hg dg
  obtain ⟨ep⟩ := (isTwoCartesian_swap cp).twoCell
  obtain ⟨eq⟩ := (isTwoCartesian_swap cq).twoCell
  let α' := rationalChowFlatPullback hV hX f hf r df a α
  let β' := rationalChowFlatPullback hW hY g hg s dg b β
  have h₁ := bigJFixed_product_flat hX hV hY hP hQ x y v z xy vz p f ep ez r hp dp hf df a b α β
  have h₂ := bigJFixed_product_flat hY hW hV hQ hU z v w v' (isTwoCartesian_swap vz)
    (isTwoCartesian_swap vw) q g eq ev s hq dq hg dg b (a+r) β α'
  let qp : StackOver.Hom U P := show U.toOver ⟶ P.toOver from q ≫ p
  obtain ⟨hqp, dqp, comp⟩ := rationalChowFlatPullback_comp hU hQ hP q p hq hp s r dq dp (a+b)
  have iso := dmFlatPullbackIsoInvariance hU hP qp m em hqp hm (r+s) dqp dm (a+b)
  have h₃ := bigJFixed_product_swap hW hV hU w v' (isTwoCartesian_swap vw) (b+s) (a+r) β' α'
  rw [← h₃, ← h₂, ← bigJFixed_product_swap hV hY hQ v z vz (a+r) b, ← h₁]
  rw [rationalChowFlatPullback_reindex, rationalChowFlatPullback_reindex,
    ← comp, ← iso]
  simp only [rationalChowReindex_trans_apply] <;> rfl

end HodgeAtoms
