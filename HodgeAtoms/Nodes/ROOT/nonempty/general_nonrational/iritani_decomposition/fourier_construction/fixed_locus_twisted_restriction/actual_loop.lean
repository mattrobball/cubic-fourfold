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

/-- Transport the domain loop to any presentation of the marked curve. -/
theorem bigJFixed_actual_loop {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (v : τ ≫ p ≅ τ ≫ p)
    (h : bigJFixed_domain_loop p pr act u j τ ep ea (τ ≫ p) (𝟙 B) (ρ_ _).symm v)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q)
    (hc : c ≪≫ whiskerRightIso η γ = v ≪≫ c) :
    ∀ V x, F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫
      F(γ,V).map (cellAt η.hom V x) = cellAt u.hom V (F(j,V).obj x) ≫
      F(p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x := by
  intro V x
  have hx := (bigJFixed_domain_loop_iff ..).mp h V x
  change F(p,V).map (cellAt ep.hom V x) ≫ 𝟙 _ ≫ cellAt v.hom V x =
    cellAt u.hom V (F(j,V).obj x) ≫ F(p,V).map (cellAt ea.hom V x) ≫ 𝟙 _ at hx
  erw [Category.id_comp,Category.comp_id] at hx
  have hy : cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
      cellAt v.hom V x ≫ cellAt c.hom V x := congrArg (fun k => cellAt k.hom V x) hc
  erw [hy, ← Category.assoc, hx, Category.assoc]
  rfl

end HodgeAtoms.Stack
