module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "P[" f "," h "," k "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h k)
local notation "K[" b "," a "," d "," c "," α ";" X "," Y "," Z "," W "]" =>
  (etaleModuleCompIso b a X Y W).symm ≪≫ etaleModuleTwoIso α X W ≪≫ etaleModuleCompIso d c X Z W
local notation "Path[" n "," θ "," v ";" X "," Y "," Z "," W ";" M "]" =>
  (etaleModuleCompIso (Pseudofunctor.StrongTrans.vcomp θ n) v X Z W).hom.app M ≫
    P[v,Z,W].map ((etaleModuleCompIso n θ X Y Z).hom.app M)

set_option backward.isDefEq.respectTransparency false in
unseal dmModulePullback in
seal modulePullback inducedEtaleRingedToposMorphism in
/-- A comparison between the outer arrows of a triple acts by the
right whiskering of the cell, with the two associators inserted. -/
theorem bigJFixed_frame_outer {N Z W R T : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hR : IsDeligneMumford R) (hT : IsDeligneMumford T)
    (n : St Z ⟶ St N) (θ : St W ⟶ St Z) (v : St T ⟶ St W)
    (a : St R ⟶ St Z) (g : St T ⟶ St R) (ρ : v ≫ θ ≅ g ≫ a)
    (M : DifferentialStackModules N) :
    (Path[n,θ,v;hN,hZ,hW,hT;M]) ≫
      (K[θ,v,a,g,ρ;hZ,hW,hR,hT]).hom.app (P[n,hN,hZ].obj M) =
    (etalePullbackTwoIso hN hT ((Pseudofunctor.StrongTrans.associator v θ n).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor) ρ n ≪≫
        Pseudofunctor.StrongTrans.associator g a n)).hom.app M ≫
      Path[n,a,g;hN,hZ,hR,hT;M] := by
  have h := congrArg (fun i => i.hom.app M) (etalePullbackCompIso_whiskerRight hN hZ hT n ρ)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] at h
  rw [etalePullbackTwoIso_eq hZ hT ρ, ← etaleModuleTwoIso_eq] at h
  have h₁ := etalePullbackCompIso_assoc hN hZ hW hT n θ v M
  have h₂ := etalePullbackCompIso_assoc hN hZ hR hT n a g M
  dsimp only [etalePullback, dmModulePullback] at h h₁ h₂
  rw [etalePullbackTwoIso_trans, etalePullbackTwoIso_trans]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc]
  rw [etalePullbackTwoIso_symm_hom_app]
  apply (cancel_epi ((etalePullbackTwoIso hN hT (Pseudofunctor.StrongTrans.associator v θ n)).hom.app M)).mp
  rw [Iso.hom_inv_id_app_assoc, ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc, ← h₂]
  rw [← Category.assoc, ← Category.assoc ((etalePullbackTwoIso hN hT
    (Bicategory.whiskerRightIso (B := SchPseudofunctor) ρ n)).hom.app M)]
  apply congrArg (fun x => x ≫ _)
  exact h.symm

end HodgeAtoms
