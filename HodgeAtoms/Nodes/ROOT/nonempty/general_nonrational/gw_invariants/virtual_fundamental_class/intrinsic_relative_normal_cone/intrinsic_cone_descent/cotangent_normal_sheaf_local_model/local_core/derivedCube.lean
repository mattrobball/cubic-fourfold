module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pastedSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_square_paste
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a pasted derived square on an object and cancel the final comparison. -/
theorem derivedPullbackSquarePaste_app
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
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Tm))]
    (h : RingedToposChartCellPastes δ d₁ d₂ σP σQ)
    (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf TA))) :
    (ringedToposDerivedPullbackSquareIso F F' q p δ).hom.app X ≫
        (ringedToposPastedPullbackComp p₁ p₂ p σP).inv.app
          ((ringedToposTotalLeftPullback TA RA F).obj X) =
      (ringedToposTotalLeftPullback TB RB F').map
        ((ringedToposPastedPullbackComp q₁ q₂ q σQ).inv.app X) ≫
      (ringedToposDerivedPullbackSquareIso Fm F' q₂ p₂ d₂).hom.app
        ((ringedToposTotalLeftPullback TA Tm q₁).obj X) ≫
      (ringedToposTotalLeftPullback Bm RB p₂).map
        ((ringedToposDerivedPullbackSquareIso F Fm q₁ p₁ d₁).hom.app X) := by
  have h0 := ringedToposTotalLeftPullback_coherence.2.1 q
  let := h0.choose
  let := h0.choose_spec
  have h1 := ringedToposTotalLeftPullback_coherence.2.1 q₁
  let := h1.choose
  let := h1.choose_spec
  have h2 := ringedToposTotalLeftPullback_coherence.2.1 q₂
  let := h2.choose
  let := h2.choose_spec
  have h3 := ringedToposTotalLeftPullback_coherence.2.1 (q₁.comp q₂)
  let := h3.choose
  let := h3.choose_spec
  have he := derivedPullbackSquarePaste F q₁ Fm p₁ p₂ p F' q₂ q d₁ d₂ σP σQ δ
    ((ringedToposChartCellPastes_iff _ _ _ _ _).mp h)
  rw [he, ringedToposPastedPullbackComp_inv q₁ q₂ q σQ]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Iso.symm_hom, Functor.associator_inv_app, Functor.comp_obj,
    Category.assoc, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The two composites of derived square comparisons agree around a commutative cube. -/
theorem ringedToposDerivedPullbackSquare_cube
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
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Tm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Tn))]
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    (st : RingedToposMorphism.Iso (q₁.comp q₂) (q₃.comp q₄))
    (h : RingedToposChartCellPastes δ d₁ d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ d₄ (σP.trans sq) (σQ.trans st))
    (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf TA))) :
    (ringedToposTotalLeftPullback TB RB F').map
        ((ringedToposDerivedPullbackSquareIso q₁ q₄ q₃ q₂ st).inv.app X) ≫
      (ringedToposDerivedPullbackSquareIso Fn F' q₄ p₄ d₄).hom.app
        ((ringedToposTotalLeftPullback TA Tn q₃).obj X) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map
        ((ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).hom.app X) =
    (ringedToposDerivedPullbackSquareIso Fm F' q₂ p₂ d₂).hom.app
        ((ringedToposTotalLeftPullback TA Tm q₁).obj X) ≫
      (ringedToposTotalLeftPullback Bm RB p₂).map
        ((ringedToposDerivedPullbackSquareIso F Fm q₁ p₁ d₁).hom.app X) ≫
      (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app
          ((ringedToposTotalLeftPullback TA RA F).obj X) := by
  have H := derivedPullbackSquarePaste_app h' X
  rw [← pastedPullbackSquare σP sq, ← pastedPullbackSquare σQ st, NatTrans.comp_app,
    NatTrans.comp_app, Functor.map_comp, Category.assoc, ← Category.assoc,
    derivedPullbackSquarePaste_app h X] at H
  simp only [Category.assoc] at H
  exact (cancel_epi _).mp H.symm

end HodgeAtoms.Stack.CotangentLocal
