module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pastedSquare.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
/-- Two pastings of the same ringed chart cell give equivalent base change
maps for the cotangent complex, compared by the derived source square. -/
theorem ringedToposCotangentBaseChange_cube
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    {Cn En : Type w} [SmallCategory Cn] [SmallCategory En]
    {Jn : GrothendieckTopology Cn} {Mn : GrothendieckTopology En}
    {Bn : Sheaf Jn CommRingCat.{w}} {Tn : Sheaf Mn CommRingCat.{w}}
    {Fn : RingedToposMorphism Tn Bn}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    {q₃ : RingedToposMorphism TA Tn} {q₄ : RingedToposMorphism Tn TB}
    {d₃ : RingedToposMorphism.Iso (F.comp p₃) (q₃.comp Fn)}
    {d₄ : RingedToposMorphism.Iso (Fn.comp p₄) (q₄.comp F')}
    {σR : RingedToposMorphism.Iso q (q₃.comp q₄)}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    (h : RingedToposChartCellPastes δ d₁ d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ d₄ (σP.trans sq) σR) :

    (ringedToposTotalLeftPullback Bm RB p₂).map
        (ringedToposCotangentBaseChange.{w} F Fm q₁ p₁ d₁) ≫
      ringedToposCotangentBaseChange.{w} Fm F' q₂ p₂ d₂ =
    (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app (ringedToposCotangentComplex.{w} F) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map
        (ringedToposCotangentBaseChange.{w} F Fn q₃ p₃ d₃) ≫
      ringedToposCotangentBaseChange.{w} Fn F' q₄ p₄ d₄ := by
  have e₁ := ringedToposCotangentBaseChange_of_ring_paste
    (σP := σP) (ringedToposChartCellPastes_baseRingMap h)
  have e₂ := ringedToposCotangentBaseChange_of_ring_paste
    (σP := σP.trans sq) (ringedToposChartCellPastes_baseRingMap h')
  have e := e₁.symm.trans e₂
  rw [← pastedPullbackSquare σP sq, NatTrans.comp_app, Category.assoc] at e
  exact (cancel_epi _).mp e
end HodgeAtoms.Stack.CotangentLocal
