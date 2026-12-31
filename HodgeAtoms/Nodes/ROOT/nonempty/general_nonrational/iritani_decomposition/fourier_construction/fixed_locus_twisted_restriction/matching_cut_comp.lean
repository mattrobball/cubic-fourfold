module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A comparison transporting the refined Gysin class also transports the matching
cut after any proper map out of the second presentation. -/
theorem bigJFixed_matchingCut_comp
    {X A P W T Y B M : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hW : IsSeparatedDMFiniteType W)
    (hT : IsSeparatedDMFiniteType T) (hY : IsSeparatedDMFiniteType Y)
    (hB : IsSeparatedDMFiniteType B) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P A)
    (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (i : StackOver.Hom W T) (t : StackOver.Hom P T)
    (j : StackOver.Hom Y B) (g : StackOver.Hom P B)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct t i) (StackOver.twoFibreProduct g j))
    (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t)
      (twoFibreProduct_dmFiniteType hY hB hP j g) e)
    (hg : ∀ (k : ℤ) (ξ : rationalChowGroup P.X k),
      chowProperPushforward ℂ (k - d) (twoFibreProduct_dmFiniteType hW hT hP i t)
        (twoFibreProduct_dmFiniteType hY hB hP j g) e he (refinedGysin hW hT hP i t d hi k ξ) =
        refinedGysin hY hB hP j g d hj k ξ)
    (f : StackOver.Hom (StackOver.twoFibreProduct g j) M)
    (hf : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY hB hP j g) hM f)
    (k l : ℤ) (u : rationalChowGroup X.X k) (v : rationalChowGroup A.X l) :
    bigJFixed_matchingCut hX hA hP hW hT hM x y xy i t d hi
      (show (StackOver.twoFibreProduct t i).toOver ⟶ M.toOver from e ≫ f)
      (dmStackProperComposition _ _ _ e f he hf) k l u v =
    bigJFixed_matchingCut hX hA hP hY hB hM x y xy j g d hj f hf k l u v := by
  rw [bigJFixed_matchingCut_eq_iff, eq_comm, bigJFixed_matchingCut_eq_iff, eq_comm,
    (chowProperPushforward_comp ℂ (k + l - d) _ _ _ e f he hf).2, LinearMap.comp_apply, hg]

end HodgeAtoms
