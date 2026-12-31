module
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
  (etaleModuleCompIso (θ ≫ n) v X Z W).hom.app M ≫
    P[v,Z,W].map ((etaleModuleCompIso n θ X Y Z).hom.app M)

set_option backward.isDefEq.respectTransparency false in
unseal dmModulePullback in
/-- A comparison between the inner two arrows of a triple pulls back
to the comparison for the left whiskering of its cell. -/
theorem bigJFixed_frame_inner {N Z₁ Z₂ W T : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (hW : IsDeligneMumford W) (hT : IsDeligneMumford T)
    (n₁ : St Z₁ ⟶ St N) (n₂ : St Z₂ ⟶ St N) (θ₁ : St W ⟶ St Z₁) (θ₂ : St W ⟶ St Z₂)
    (v : St T ⟶ St W) (α : θ₁ ≫ n₁ ≅ θ₂ ≫ n₂) (M : DifferentialStackModules N) :
    (Path[n₁,θ₁,v;hN,hZ₁,hW,hT;M]) ≫
      P[v,hW,hT].map ((K[n₁,θ₁,n₂,θ₂,α;hN,hZ₁,hZ₂,hW]).hom.app M) =
    (etalePullbackTwoIso hN hT (Bicategory.whiskerLeftIso (B := SchPseudofunctor) v α)).hom.app M ≫
      Path[n₂,θ₂,v;hN,hZ₂,hW,hT;M] := by
  have h := congrArg (fun i => i.hom.app M) (etalePullbackCompIso_whiskerLeft hN hW hT α v)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app] at h
  rw [etalePullbackTwoIso_eq hN hW α, ← etaleModuleTwoIso_eq] at h
  dsimp only [etalePullback] at h
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, h, Category.assoc, Functor.map_comp]
  rfl

end HodgeAtoms
