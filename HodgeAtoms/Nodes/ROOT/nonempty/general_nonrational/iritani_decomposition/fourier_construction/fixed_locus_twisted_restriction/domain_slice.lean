module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_restrict

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Restrict the universal loop along a section of the torus family,
recovering the original gluing identification on the base. -/
theorem bigJFixed_domain_slice {M B Z Q D W : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (s : Q ⟶ W) (us : s ≫ π ≅ 𝟙 Q)
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : W ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ π ≫ τ) (ea : j ≫ act ≅ π ≫ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : π ≫ q ≅ π ≫ q) :
    let cw := (α_ π τ p) ≪≫ whiskerLeftIso π c ≪≫ (α_ π q γ).symm
    bigJFixed_domain_loop p pr act u j (π ≫ τ) ep ea (π ≫ q) γ cw η →
    let b := (α_ s π τ).symm ≪≫ whiskerRightIso us τ ≪≫ (λ_ τ)
    let d := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
    let ep' := (α_ s j pr) ≪≫ whiskerLeftIso s ep ≪≫ b
    let ea' := (α_ s j act) ≪≫ whiskerLeftIso s ea ≪≫ b
    bigJFixed_domain_loop p pr act u (s ≫ j) τ ep' ea' q γ c
      (d.symm ≪≫ whiskerLeftIso s η ≪≫ d) := by
  intro cw h b d ep' ea'
  refine bigJFixed_domain_restrict p pr act u j (π ≫ τ) ep ea (π ≫ q) γ cw η h s b d c ?_
  intro V x
  have hn : F(p,V).map (F(τ,V).map (cellAt us.hom V x)) ≫ cellAt c.hom V x =
      cellAt c.hom V (F(π,V).obj (F(s,V).obj x)) ≫ F(γ,V).map (F(q,V).map (cellAt us.hom V x)) :=
    (c.hom.as.app V).toNatTrans.naturality (cellAt us.hom V x)
  change F(p,V).map (𝟙 _ ≫ F(τ,V).map (cellAt us.hom V x) ≫ 𝟙 _) ≫ cellAt c.hom V x =
    (𝟙 _ ≫ cellAt c.hom V (F(π,V).obj (F(s,V).obj x)) ≫ 𝟙 _) ≫
      F(γ,V).map (𝟙 _ ≫ F(q,V).map (cellAt us.hom V x) ≫ 𝟙 _)
  erw [Category.id_comp,Category.comp_id,Category.id_comp,Category.comp_id,
    Category.id_comp,Category.comp_id]
  exact hn

end HodgeAtoms.Stack
