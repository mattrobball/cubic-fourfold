module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- A different lift of the group point inducing the same two
comparisons yields the same loop on the marked domain. -/
theorem bigJFixed_domain_adjust {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q)
    (h : bigJFixed_domain_loop p pr act u j τ ep ea q γ c η)
    {j' : Q ⟶ Z} (e : j' ≅ j) (ep' : j' ≫ pr ≅ τ) (ea' : j' ≫ act ≅ τ)
    (hp : whiskerRightIso e pr ≪≫ ep = ep') (ha : whiskerRightIso e act ≪≫ ea = ea') :
    bigJFixed_domain_loop p pr act u j' τ ep' ea' q γ c η := by
  subst ep'
  subst ea'
  apply (bigJFixed_domain_loop_iff ..).mpr
  intro V x
  have he := (bigJFixed_domain_loop_iff ..).mp h V x
  have hn : F(p,V).map (F(pr,V).map (cellAt e.hom V x)) ≫ cellAt u.hom V (F(j,V).obj x) =
      cellAt u.hom V (F(j',V).obj x) ≫ F(p,V).map (F(act,V).map (cellAt e.hom V x)) :=
    (u.hom.as.app V).toNatTrans.naturality (cellAt e.hom V x)
  change F(p,V).map (F(pr,V).map (cellAt e.hom V x) ≫ cellAt ep.hom V x) ≫
      cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
    cellAt u.hom V (F(j',V).obj x) ≫
      F(p,V).map (F(act,V).map (cellAt e.hom V x) ≫ cellAt ea.hom V x) ≫ cellAt c.hom V x
  erw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    Category.assoc,he,← Category.assoc,hn,Category.assoc,Category.assoc]
  rfl

end HodgeAtoms.Stack
