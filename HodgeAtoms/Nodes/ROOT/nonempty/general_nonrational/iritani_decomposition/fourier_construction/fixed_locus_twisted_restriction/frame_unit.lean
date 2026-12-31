module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.etale_bidual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.modulePullbackEtaCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)
set_option hygiene false in
set_option quotPrecheck false in
/-- The pullback of module sheaves along the morphism of stacks `f : W' ⟶ W`. -/
local notation "Mod[" W "," W' ";" f "," h₁ "," h₂ "]" =>
  modulePullback.{u + 1} (DmRing W) (DmRing W') (inducedEtaleRingedToposMorphism (X := W) (X' := W') f h₁ h₂)
open MonoidalCategory Functor.Monoidal
/-- The canonical étale comparison of the two pullbacks preserves the unit frame. -/
theorem bigJFixed_frame_unit {X Y Z V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (a : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (s : V.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (θ : s ≫ m ≅ a ≫ t) :
    let κ := (etaleModuleCompIso t a hX hY hV).symm ≪≫
      (etaleModuleTwoIso θ hX hV).symm ≪≫ etaleModuleCompIso m s hX hZ hV
    letI := modulePullbackMonoidal (DmRing X) (DmRing Y) (inducedEtaleRingedToposMorphism t hX hY)
    letI := modulePullbackMonoidal (DmRing Y) (DmRing V) (inducedEtaleRingedToposMorphism a hY hV)
    letI := modulePullbackMonoidal (DmRing X) (DmRing Z) (inducedEtaleRingedToposMorphism m hX hZ)
    letI := modulePullbackMonoidal (DmRing Z) (DmRing V) (inducedEtaleRingedToposMorphism s hZ hV)
    (εIso Mod[Y,V;a,hY,hV]).hom ≫ Mod[Y,V;a,hY,hV].map (εIso Mod[X,Y;t,hX,hY]).hom ≫
      κ.hom.app (𝟙_ _) =
    (εIso Mod[Z,V;s,hZ,hV]).hom ≫ Mod[Z,V;s,hZ,hV].map (εIso Mod[X,Z;m,hX,hZ]).hom := by
  intro κ
  let := modulePullbackMonoidal (DmRing X) (DmRing Y) (inducedEtaleRingedToposMorphism t hX hY)
  let := modulePullbackMonoidal (DmRing Y) (DmRing V) (inducedEtaleRingedToposMorphism a hY hV)
  let := modulePullbackMonoidal (DmRing X) (DmRing Z) (inducedEtaleRingedToposMorphism m hX hZ)
  let := modulePullbackMonoidal (DmRing Z) (DmRing V) (inducedEtaleRingedToposMorphism s hZ hV)
  let := modulePullbackMonoidal (DmRing X) (DmRing V) (inducedEtaleRingedToposMorphism (a ≫ t) hX hV)
  let := modulePullbackMonoidal (DmRing X) (DmRing V) (inducedEtaleRingedToposMorphism (s ≫ m) hX hV)
  have hta := etaleModuleCompIso_inv_isMonoidal t a hX hY hV
  have hms := etaleModuleCompIso_inv_isMonoidal m s hX hZ hV
  have ht := NatTrans.IsMonoidal.unit (self := hta) (τ := (etaleModuleCompIso t a hX hY hV).inv)
  have hm := NatTrans.IsMonoidal.unit (self := hms) (τ := (etaleModuleCompIso m s hX hZ hV).inv)
  have he : (etaleModuleTwoIso θ hX hV).hom.app (𝟙_ _) ≫
      (εIso Mod[X,V;a ≫ t,hX,hV]).inv = (εIso Mod[X,V;s ≫ m,hX,hV]).inv := by
    rw [etaleModuleTwoIso_eq]
    exact modulePullbackTwoIso_eta (etaleRingedToposTwoCellIso hX hV θ)
  have hu : (εIso Mod[X,V;a ≫ t,hX,hV]).hom ≫ (etaleModuleTwoIso θ hX hV).inv.app (𝟙_ _) =
      (εIso Mod[X,V;s ≫ m,hX,hV]).hom := by
    apply (cancel_mono ((etaleModuleTwoIso θ hX hV).hom.app (𝟙_ _))).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    apply (cancel_mono (εIso Mod[X,V;a ≫ t,hX,hV]).inv).mp
    rw [Iso.hom_inv_id, Category.assoc, he, Iso.hom_inv_id]
  rw [← Category.assoc]
  change Functor.LaxMonoidal.ε (Mod[X,Y;t,hX,hY] ⋙ Mod[Y,V;a,hY,hV]) ≫ _ =
    Functor.LaxMonoidal.ε (Mod[X,Z;m,hX,hZ] ⋙ Mod[Z,V;s,hZ,hV])
  simp only [κ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  erw [← Category.assoc, ht, ← Category.assoc, hu]
  apply (cancel_mono ((etaleModuleCompIso m s hX hZ hV).inv.app (𝟙_ _))).mp
  rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [εIso_hom, hm]
  with_reducible_and_instances rfl
end HodgeAtoms.Stack
