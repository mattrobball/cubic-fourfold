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

/-- Restrict to a family, with the given comparisons on the stable map
and the domain parameter. In particular the family may be a torus point. -/
theorem bigJFixed_domain_restrict {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q)
    (h : bigJFixed_domain_loop p pr act u j τ ep ea q γ c η)
    {W : SchPseudofunctor.{0}} (w : W ⟶ Q) {τ' : W ⟶ M} {q' : W ⟶ D}
    (b : w ≫ τ ≅ τ') (d : w ≫ q ≅ q') (c' : τ' ≫ p ≅ q' ≫ γ)
    (hc : ∀ V x, F(p,V).map (cellAt b.hom V x) ≫ cellAt c'.hom V x =
      cellAt c.hom V (F(w,V).obj x) ≫ F(γ,V).map (cellAt d.hom V x)) :
    let ep' := (α_ w j pr) ≪≫ whiskerLeftIso w ep ≪≫ b
    let ea' := (α_ w j act) ≪≫ whiskerLeftIso w ea ≪≫ b
    bigJFixed_domain_loop p pr act u (w ≫ j) τ' ep' ea' q' γ c'
      (d.symm ≪≫ whiskerLeftIso w η ≪≫ d) := by
  intro ep' ea'
  apply (bigJFixed_domain_loop_iff ..).mpr
  intro V x
  let y := F(w,V).obj x
  have he := (bigJFixed_domain_loop_iff ..).mp h V y
  have hd : cellAt d.hom V x ≫ cellAt d.inv V x = 𝟙 _ :=
    congrArg (fun k => cellAt k V x) d.hom_inv_id
  have hb := hc V x
  change F(p,V).map (𝟙 _ ≫ cellAt ep.hom V y ≫ cellAt b.hom V x) ≫ cellAt c'.hom V x ≫
    F(γ,V).map (cellAt d.inv V x ≫ cellAt η.hom V y ≫ cellAt d.hom V x) =
      cellAt u.hom V (F(j,V).obj y) ≫
      F(p,V).map (𝟙 _ ≫ cellAt ea.hom V y ≫ cellAt b.hom V x) ≫ cellAt c'.hom V x
  erw [Category.id_comp,Category.id_comp,CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp F(p,V),Category.assoc,Category.assoc,hb,
    ← Category.assoc (F(p,V).map (cellAt b.hom V x)),hb]
  erw [Category.assoc,← CategoryTheory.Functor.map_comp,← Category.assoc (cellAt d.hom V x),hd,Category.id_comp,
    CategoryTheory.Functor.map_comp,← Category.assoc _ (F(γ,V).map (cellAt η.hom V y)),
    ← Category.assoc, he]
  erw [Category.assoc,Category.assoc]
  rfl

end HodgeAtoms.Stack
