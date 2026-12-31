module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Pasting through either intermediate stack gives the same cotangent map
after transport by the specified pullback square. -/
theorem relativeDmCotangentDescent_square_two_ways
    {F X TF TX B TB TB' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTF : IsDeligneMumford TF) (hTX : IsDeligneMumford TX)
    (hB : IsAlgebraicStack B) (hTB : IsAlgebraicStack TB) (hTB' : IsAlgebraicStack TB')
    {i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : TF.toSchPseudofunctor ⟶ TX.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {pF : F.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {pTX : TX.toSchPseudofunctor ⟶ TB.toSchPseudofunctor} {pTF : TF.toSchPseudofunctor ⟶ TB'.toSchPseudofunctor}
    {q : TX.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {q' : TF.toSchPseudofunctor ⟶ F.toSchPseudofunctor}
    {b : TB.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {b' : TB'.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {cB : TB'.toSchPseudofunctor ⟶ TB.toSchPseudofunctor}
    (cell_i : i ≫ pX ≅ pF ≫ 𝟙 B.toSchPseudofunctor)
    (cell_q : q ≫ pX ≅ pTX ≫ b)
    (cell_q' : q' ≫ pF ≅ pTF ≫ b')
    (cell_h : h ≫ pTX ≅ pTF ≫ cB)
    (sq : q' ≫ i ≅ h ≫ q)
    (β : b' ≫ 𝟙 B.toSchPseudofunctor ≅ cB ≫ b)
    (h2cell : Bicategory.whiskerRightIso sq pX ≪≫
        (Bicategory.associator h q pX ≪≫ Bicategory.whiskerLeftIso h cell_q ≪≫
          (Bicategory.associator h pTX b).symm ≪≫ Bicategory.whiskerRightIso cell_h b ≪≫
          Bicategory.associator pTF cB b) =
      (Bicategory.associator q' i pX ≪≫ Bicategory.whiskerLeftIso q' cell_i ≪≫
          (Bicategory.associator q' pF (𝟙 B.toSchPseudofunctor)).symm ≪≫ Bicategory.whiskerRightIso cell_q' (𝟙 B.toSchPseudofunctor) ≪≫
          Bicategory.associator pTF b' (𝟙 B.toSchPseudofunctor)) ≪≫ Bicategory.whiskerLeftIso pTF β)
    (AX : RelativeDmCotangentPresentation pX) (AF : RelativeDmCotangentPresentation pF)
    (ATX : RelativeDmCotangentPresentation pTX) (ATF : RelativeDmCotangentPresentation pTF) :
    (dmStackDerivedPullback q' hF hTF).map
        (RelativeDmCotangentDescent hX hF hB hB pX pF i _ cell_i AX AF).val ≫
      (RelativeDmCotangentDescent hF hTF hB hTB' pF pTF q' b' cell_q' AF ATF).val =
    (dmDerivedPullbackSquareOfTwoCell i q' q h sq hX hF hTX hTF).hom.app
        (AX.cotangentObject hX hB) ≫
      (dmStackDerivedPullback h hTX hTF).map
        (RelativeDmCotangentDescent hX hTX hB hTB pX pTX q b cell_q AX ATX).val ≫
      (RelativeDmCotangentDescent hTX hTF hTB hTB' pTX pTF h cB cell_h ATX ATF).val := by
  have paste := relativeDmCotangentDescent_comp_eq_comp hX hF hTX hTF hB hB hTB hTB'
    (e₁ := cell_i) (e₁' := cell_q') (e₂ := cell_q) (e₂' := cell_h)
    sq β h2cell AX AF ATX ATF
  simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc]
  rw [← paste, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
