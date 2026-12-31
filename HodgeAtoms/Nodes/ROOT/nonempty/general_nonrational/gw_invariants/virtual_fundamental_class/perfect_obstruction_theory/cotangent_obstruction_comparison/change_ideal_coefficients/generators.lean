module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap


public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.model

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

universe u

set_option quotPrecheck false

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)



/-- A map between two chart models on an affine scheme can be tested on the
global sections supplied by a tilde presentation of the source. -/
theorem chartModuleModel_map_of_generators {R : CommRingCat.{u}} {L : ModuleCat.{u} R}
    {M N : (Spec R).Modules} (e : M ≅ tilde L) (v : M ⟶ N)
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (Spec R)))}
    (b : B ⟶ B')
    (s : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj M.val ≅
      schemeEtaleZariskiModulePresheaf (Spec R) B)
    (s' : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf (Spec R) B')
    (h : ∀ y : L, let x := e.inv.app ⊤ (tilde.toOpen L ⊤ y)
      ((Zar (Spec R)).map b).val.app (small (⊤ : (Spec R).Opens)) (s.hom.app (op ⊤) (ULift.up x)) =
        s'.hom.app (op ⊤) (ULift.up (v.app ⊤ x))) :
    ∀ (V : (Spec R).Opens) (x : Γ(M, V)),
      ((Zar (Spec R)).map b).val.app (small V) (s.hom.app (op V) (ULift.up x)) =
        s'.hom.app (op V) (ULift.up (v.app V x)) := by
  obtain ⟨t, ht⟩ := chartModuleModel_descend (M := M) (N := N) b s s'
  suffices t = v by rw [← this]; exact ht
  apply (cancel_epi e.inv).mp
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext (M := L)
  intro y
  let x := e.inv.app ⊤ (tilde.toOpen L ⊤ y)
  have heq := (ht ⊤ x).symm.trans (h y)
  have inv (z : Γ(N, ⊤)) :
      s'.inv.app (op ⊤) (s'.hom.app (op ⊤) (ULift.up z)) = ULift.up z :=
    congrArg (fun k => k.app (op ⊤) (ULift.up z)) s'.hom_inv_id
  exact congrArg ULift.down (((inv (t.app ⊤ x)).symm.trans
    (congrArg (s'.inv.app (op ⊤)) heq)).trans (inv (v.app ⊤ x)))

end HodgeAtoms.Stack
