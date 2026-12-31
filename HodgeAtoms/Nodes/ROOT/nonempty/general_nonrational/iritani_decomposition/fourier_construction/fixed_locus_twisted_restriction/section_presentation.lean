module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Evaluation at a section commutes with passing from the gluing family to each of its three marked domains. -/
theorem bigJFixed_section_presentation {Q W D M B : SchPseudofunctor.{0}}
    {π : W ⟶ Q} {s : Q ⟶ W} (us : s ≫ π ≅ 𝟙 Q)
    {τ : Q ⟶ M} {p : M ⟶ B} {q : Q ⟶ D} {γ : D ⟶ B}
    (c : τ ≫ p ≅ q ≫ γ) (v : (π ≫ τ) ≫ p ≅ (π ≫ τ) ≫ p)
    (η : π ≫ q ≅ π ≫ q) :
    let ec := (α_ π τ p) ≪≫ whiskerLeftIso π c ≪≫ (α_ π q γ).symm
    ec ≪≫ whiskerRightIso η γ = v ≪≫ ec →
    c ≪≫ whiskerRightIso (bigJFixed_section_loop us q η) γ =
      bigJFixed_section_loop us (τ ≫ p) ((α_ π τ p).symm ≪≫ v ≪≫ (α_ π τ p)) ≪≫ c := by
  intro ec he
  let r := (α_ π τ p).symm ≪≫ v ≪≫ (α_ π τ p)
  apply Iso.ext
  ext V x
  let y := F(s,V).obj x
  let z := F(π,V).obj y
  let u := cellAt us.hom V x
  have iu : IsIso u :=
    ⟨cellAt us.inv V x,congrArg (fun k => cellAt k V x) us.hom_inv_id,
      congrArg (fun k => cellAt k V x) us.inv_hom_id⟩
  have hn : F(τ ≫ p,V).map u ≫ cellAt c.hom V x =
      cellAt c.hom V z ≫ F(γ,V).map (F(q,V).map u) :=
    (c.hom.as.app V).toNatTrans.naturality u
  have hh := congrArg (fun k => cellAt k.hom V y) he
  change (𝟙 _ ≫ cellAt c.hom V z ≫ 𝟙 _) ≫ F(γ,V).map (cellAt η.hom V y) =
    cellAt v.hom V y ≫ 𝟙 _ ≫ cellAt c.hom V z ≫ 𝟙 _ at hh
  have hv : cellAt r.hom V y = cellAt v.hom V y := by
    change 𝟙 _ ≫ cellAt v.hom V y ≫ 𝟙 _ = _
    erw [Category.id_comp,Category.comp_id]
  erw [Category.id_comp,Category.comp_id,← hv] at hh
  change cellAt c.hom V x ≫ F(γ,V).map (cellAt (bigJFixed_section_loop us q η).hom V x) =
    cellAt (bigJFixed_section_loop us (τ ≫ p) r).hom V x ≫ cellAt c.hom V x
  have hl := bigJFixed_section_loop_cell us q η V x
  have hr := bigJFixed_section_loop_cell us (τ ≫ p) r V x
  apply (cancel_epi (F(τ ≫ p,V).map u)).mp
  erw [← Category.assoc,hn,Category.assoc,← CategoryTheory.Functor.map_comp,hl,
    CategoryTheory.Functor.map_comp,← Category.assoc,hh,Category.assoc,← hn,
    ← Category.assoc,← hr,Category.assoc]
  rfl

end HodgeAtoms.Stack
