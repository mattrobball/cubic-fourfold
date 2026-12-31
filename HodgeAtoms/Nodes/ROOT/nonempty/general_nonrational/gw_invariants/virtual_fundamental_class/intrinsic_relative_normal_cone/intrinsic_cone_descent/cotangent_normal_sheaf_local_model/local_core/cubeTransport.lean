module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import Mathlib.CategoryTheory.Adjunction.Mates

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedCube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section Swap
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

set_option backward.isDefEq.respectTransparency false in
/-- Inverting the ringed cell and interchanging the axes inverts the derived comparison. -/
theorem ringedToposDerivedPullbackSquareIso_swap :
    (ringedToposDerivedPullbackSquareIso h g f f' (ringedToposIsoSymm e)).inv =
      (ringedToposDerivedPullbackSquareIso f f' h g e).hom := by
  have h0 := ringedToposTotalLeftPullback_coherence.2.1 f
  let := h0.choose
  let := h0.choose_spec
  have h1 := ringedToposTotalLeftPullback_coherence.2.1 f'
  let := h1.choose
  let := h1.choose_spec
  have h2 := ringedToposTotalLeftPullback_coherence.2.1 h
  let := h2.choose
  let := h2.choose_spec
  have h3 := ringedToposTotalLeftPullback_coherence.2.1 g
  let := h3.choose
  let := h3.choose_spec
  have h4 := ringedToposTotalLeftPullback_coherence.2.1 (f.comp g)
  let := h4.choose
  let := h4.choose_spec
  have h5 := ringedToposTotalLeftPullback_coherence.2.1 (h.comp f')
  let := h5.choose
  let := h5.choose_spec
  have hs := congrArg (fun z => z.inv)
    (ringedToposDerivedPullbackSquareIso_eq_factorization h g f f' (ringedToposIsoSymm e))
  have ht := congrArg (fun z => z.hom)
    (ringedToposDerivedPullbackSquareIso_eq_factorization f f' h g e)
  rw [hs, ht]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    totalPullbackTwoMorphismComparison_symm, Category.assoc]

end Swap

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the first augmentation comparison and changing charts agrees
with changing charts and then pulling back the second augmentation comparison. -/
theorem ringedToposDerivedPullbackSquare_transport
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
    {d₁ : RingedToposMorphism.Iso (q₁.comp Fm) (F.comp p₁)}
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
    {d₄ : RingedToposMorphism.Iso (q₄.comp F') (Fn.comp p₄)}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Jm AddCommGrpCat.{w}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Jn.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Jn AddCommGrpCat.{w}] [Jn.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [M.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify M AddCommGrpCat.{w}] [M.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [M'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify M' AddCommGrpCat.{w}] [M'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Mm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Mm AddCommGrpCat.{w}] [Mm.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Mn.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Mn AddCommGrpCat.{w}] [Mn.WEqualsLocallyBijective AddCommGrpCat.{w}]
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
    (h : RingedToposChartCellPastes δ (ringedToposIsoSymm d₁) d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ (ringedToposIsoSymm d₄) (σP.trans sq) (σQ.trans st))
    (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf TA))) :
    (ringedToposTotalLeftPullback Bm RB p₂).map
        ((ringedToposDerivedPullbackSquareIso q₁ p₁ F Fm d₁).hom.app X) ≫
      (ringedToposDerivedPullbackSquareIso Fm F' q₂ p₂ d₂).inv.app
        ((ringedToposTotalLeftPullback TA Tm q₁).obj X) =
    (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app
          ((ringedToposTotalLeftPullback TA RA F).obj X) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map
        ((ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).inv.app X) ≫
      (ringedToposDerivedPullbackSquareIso q₄ p₄ Fn F' d₄).hom.app
        ((ringedToposTotalLeftPullback TA Tn q₃).obj X) ≫
      (ringedToposTotalLeftPullback TB RB F').map
        ((ringedToposDerivedPullbackSquareIso q₁ q₄ q₃ q₂ st).hom.app X) := by
  have H := ringedToposDerivedPullbackSquare_cube sq st h h' X
  rw [← ringedToposDerivedPullbackSquareIso_swap q₁ p₁ F Fm d₁, ← ringedToposDerivedPullbackSquareIso_swap q₄ p₄ Fn F' d₄]
  let A := ringedToposDerivedPullbackSquareIso Fn F' q₄ p₄ (ringedToposIsoSymm d₄)
  let B := ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃
  let L := ringedToposTotalLeftPullback Bn RB p₄
  apply (cancel_mono ((ringedToposTotalLeftPullback TB RB F').map
      ((ringedToposDerivedPullbackSquareIso q₁ q₄ q₃ q₂ st).inv.app X) ≫ A.hom.app ((ringedToposTotalLeftPullback TA Tn q₃).obj X) ≫
      L.map (B.hom.app X))).mp
  simp only [A, B, L, Category.assoc]
  conv_lhs => rw [H]
  simp only [Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
