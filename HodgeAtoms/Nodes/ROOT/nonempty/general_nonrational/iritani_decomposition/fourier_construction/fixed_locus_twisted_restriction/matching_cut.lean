module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_product_transport

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

section
variable {X A P W T M : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hW : IsSeparatedDMFiniteType W)
    (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P A)
    (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (i : StackOver.Hom W T) (t : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct t i) M)
    (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hM e)
    (k l : ℤ) (u : rationalChowGroup X.X k) (v : rationalChowGroup A.X l)

/-- Attach the head arm to the ordered suffix by the regular matching
condition, retaining the resulting cycle on the prescribed model. -/
def bigJFixed_matchingCut : rationalChowGroup M.X (k + l - d) :=
  chowProperPushforward ℂ (k + l - d) (twoFibreProduct_dmFiniteType hW hT hP i t) hM e he
    (refinedGysin hW hT hP i t d hi (k+l)
      ((bigJFixed_chow_product hX hA hP x y xy k l).exists.choose u v))

/-- Compute an ordered matching step on a given pair of ordinary cycles. -/
theorem bigJFixed_matchingCut_eq_iff (z : rationalChowGroup M.X (k + l - d)) :
    bigJFixed_matchingCut hX hA hP hW hT hM x y xy i t d hi e he k l u v = z ↔
    chowProperPushforward ℂ (k + l - d) (twoFibreProduct_dmFiniteType hW hT hP i t) hM e he
      (refinedGysin hW hT hP i t d hi (k+l)
        ((bigJFixed_chow_product hX hA hP x y xy k l).exists.choose u v)) = z := Iff.rfl

end
end HodgeAtoms
