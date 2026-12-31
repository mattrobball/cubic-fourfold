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

/-- The actual domain loop and the criterion for any presentation of it,
including the gluing model and the models for its components. -/
theorem bigJFixed_domain_direct {M B Z Q : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ) :
    ∃ l : τ ≫ p ≅ τ ≫ p,
      ∀ {D : SchPseudofunctor.{0}} (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q),
      bigJFixed_domain_loop p pr act u j τ ep ea q γ c η ↔
        c ≪≫ whiskerRightIso η γ = l ≪≫ c := by
  let a := whiskerRightIso ep p
  let b := (α_ j pr p) ≪≫ whiskerLeftIso j u ≪≫
    (α_ j act p).symm ≪≫ whiskerRightIso ea p
  refine ⟨a.symm ≪≫ b,?_⟩
  intro D q γ c η
  have hb (V x) : cellAt b.hom V x =
      cellAt u.hom V (F(j,V).obj x) ≫ F(p,V).map (cellAt ea.hom V x) := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
    erw [Category.id_comp,Category.id_comp]
    rfl
  have h : bigJFixed_domain_loop p pr act u j τ ep ea q γ c η ↔
      a ≪≫ c ≪≫ whiskerRightIso η γ = b ≪≫ c := by
    rw [bigJFixed_domain_loop_iff]
    constructor
    · intro he
      apply Iso.ext
      ext V x
      change F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
        cellAt b.hom V x ≫ cellAt c.hom V x
      erw [hb,Category.assoc]
      exact he V x
    · intro he V x
      have hh := congrArg (fun k => cellAt k.hom V x) he
      change F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
        cellAt b.hom V x ≫ cellAt c.hom V x at hh
      erw [hb,Category.assoc] at hh
      exact hh
  rw [h]
  constructor
  · intro he
    rw [Iso.trans_assoc,← he,Iso.symm_self_id_assoc]
  · intro he
    rw [he,Iso.trans_assoc a.symm,Iso.self_symm_id_assoc]

end HodgeAtoms.Stack
