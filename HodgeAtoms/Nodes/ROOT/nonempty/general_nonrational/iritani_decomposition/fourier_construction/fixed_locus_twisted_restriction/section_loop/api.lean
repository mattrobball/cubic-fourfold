module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Conjugation formula for the loop along the section. -/
theorem bigJFixed_section_loop_eq {Q W D : SchPseudofunctor.{0}}
    {π : W ⟶ Q} {s : Q ⟶ W} (us : s ≫ π ≅ 𝟙 Q)
    (q : Q ⟶ D) (η : π ≫ q ≅ π ≫ q) :
    bigJFixed_section_loop us q η =
    let d := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
    d.symm ≪≫ whiskerLeftIso s η ≪≫ d := by
  simp only [bigJFixed_section_loop]

/-- The pointwise comparison with the loop on the total space. -/
theorem bigJFixed_section_loop_cell {Q W D : SchPseudofunctor.{0}}
    {π : W ⟶ Q} {s : Q ⟶ W} (us : s ≫ π ≅ 𝟙 Q)
    (q : Q ⟶ D) (η : π ≫ q ≅ π ≫ q) (V x) :
    F(q,V).map (cellAt us.hom V x) ≫ cellAt (bigJFixed_section_loop us q η).hom V x =
      cellAt η.hom V (F(s,V).obj x) ≫ F(q,V).map (cellAt us.hom V x) := by
  let d := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
  have h : d ≪≫ bigJFixed_section_loop us q η = whiskerLeftIso s η ≪≫ d := by
    rw [bigJFixed_section_loop_eq]
    exact Iso.self_symm_id_assoc d _
  have h' := congrArg (fun k => cellAt k.hom V x) h
  have hd : cellAt d.hom V x = F(q,V).map (cellAt us.hom V x) := by
    change 𝟙 _ ≫ F(q,V).map (cellAt us.hom V x) ≫ 𝟙 _ = _
    erw [Category.id_comp,Category.comp_id]
  change cellAt d.hom V x ≫ _ = _ ≫ cellAt d.hom V x at h'
  erw [hd] at h'
  exact h'

end HodgeAtoms.Stack
