module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
set_option backward.isDefEq.respectTransparency false
section
universe w
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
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

/-- Pasting a comparison with the same source cell on both sides leaves the module square commutative. -/
theorem smoothRinged_pullbackCell_square
    {A B C₀ : RingedToposMorphism R S'}
    (α : RingedToposMorphism.Iso B (f.comp g))
    (β : RingedToposMorphism.Iso C₀ (h.comp f'))
    (ε : RingedToposMorphism.Iso B C₀)
    (α₀ : RingedToposMorphism.Iso A B)
    (ν : RingedToposMorphism.Iso A C₀) (hν : ν = α₀.trans ε)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S'))
    (v : (modulePullback _ _ g).obj ((modulePullback _ _ f).obj M) ⟶ N)
    (w₀ : (modulePullback _ _ f').obj ((modulePullback _ _ h).obj M) ⟶ N)
    (hw :
      let δ := (ringedToposIsoSymm α).trans (ε.trans β)
      (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso δ).inv.app M ≫
        (modulePullbackCompIso f g).hom.app M ≫ v = w₀) :
    ((modulePullbackTwoIso (α₀.trans α)).hom.app M ≫ (modulePullbackCompIso f g).hom.app M) ≫ v =
    ((modulePullbackTwoIso (ν.trans β)).hom.app M ≫ (modulePullbackCompIso h f').hom.app M) ≫ w₀ := by
  dsimp only at hw
  rw [hν, ← hw]
  simp only [modulePullbackTwoIso_trans, modulePullbackTwoIso_ringedToposIsoSymm,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
end

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism
set_option quotPrecheck false
local notation "η[" i "," X "," Y "]" => inducedEtaleRingedToposMorphism i X Y
local notation "pb[" i "," X "," Y "]" => Sheaf.modulePullback _ _ η[i,X,Y]

/-- Pasting a common étale pullback cell respects the two maps out of the iterated pullbacks. -/
theorem smoothStack_pullbackCell_square {X Y Y' Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hY' : IsDeligneMumford Y') (hZ : IsDeligneMumford Z)
    (i : StackInGroupoids.Hom Y X) (i' : StackInGroupoids.Hom Z Y')
    (r : StackInGroupoids.Hom Z Y) (q : StackInGroupoids.Hom Y' X)
    (e : (r ≫ i : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (M : DifferentialStackModules X) (N : DifferentialStackModules Z)
    (v : (pb[r,hY,hZ]).obj ((pb[i,hX,hY]).obj M) ⟶ N)
    (w : (pb[i',hY',hZ]).obj ((pb[q,hX,hY']).obj M) ⟶ N)
    (hw :
      let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso i r hX hY hZ)).trans
        ((etaleRingedToposTwoCellIso hX hZ e).trans (etaleRingedToposCompositionIso q i' hX hY' hZ))
      (modulePullbackCompIso η[q,hX,hY'] η[i',hY',hZ]).inv.app M ≫
        (modulePullbackTwoIso δ).inv.app M ≫
        (modulePullbackCompIso η[i,hX,hY] η[r,hY,hZ]).hom.app M ≫ v = w)
    (g : StackInGroupoids.Hom Z X)
    (l : @Iso (Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ g (r ≫ i)) :
    (etalePullbackCell hX hY hZ i r l).hom.app M ≫ v =
    (etalePullbackCell hX hY' hZ q i' (l ≪≫ e)).hom.app M ≫ w := by
  have hl := etalePullbackCell_modulePullback hX hY hZ i r l M
  have hr := etalePullbackCell_modulePullback hX hY' hZ q i' (l ≪≫ e) M
  refine (congrArg (fun a => a ≫ v) hl).trans ?_
  refine Eq.trans ?_ (congrArg (fun a => a ≫ w) hr.symm)
  exact smoothRinged_pullbackCell_square η[i,hX,hY] η[i',hY',hZ] η[q,hX,hY'] η[r,hY,hZ]
    (etaleRingedToposCompositionIso i r hX hY hZ) (etaleRingedToposCompositionIso q i' hX hY' hZ)
    (etaleRingedToposTwoCellIso hX hZ e) (etaleRingedToposTwoCellIso hX hZ l)
    (etaleRingedToposTwoCellIso hX hZ (l ≪≫ e)) (etaleRingedToposTwoCellIso_trans hX hZ l e)
    M N v w hw

end HodgeAtoms.Stack.CotangentLocal
