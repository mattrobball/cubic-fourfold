module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_comparison_cube
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.derived_change_of_topology_reduction

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "E[" f "]" => inducedEtaleRingedToposMorphism (schemeStackMap f) DM[_] DM[_]
local notation "L[" m "]" => ringedToposTotalLeftPullback _ _ m
local notation "c[" f "]" => schemeEtaleZariskiDerivedPullbackComparison f

/-- Transfer base change for arbitrary unbounded complexes with quasi-coherent
cohomology from the lifted Zariski site to the small étale site. -/
theorem etaleMate_isIso_of_zariski
    {X S Y T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact q] [QuasiSeparated q]
    (α : L[(zariskiLiftedRingedToposMorphism.{u, u + 1} g)] ⋙
        L[(zariskiLiftedRingedToposMorphism.{u, u + 1} q)] ⟶
      L[(zariskiLiftedRingedToposMorphism.{u, u + 1} f)] ⋙
        L[(zariskiLiftedRingedToposMorphism.{u, u + 1} p)])
    (β : L[E[g]] ⋙
        L[E[q]] ⟶
      L[E[f]] ⋙
        L[E[p]])
    (cube : ∀ x, L[E[q]].map (c[g].inv.app x) ≫ c[q].inv.app (L[(zariskiLiftedRingedToposMorphism.{u, u + 1} g)].obj x) ≫
        L[etaleZariskiRingedToposMorphism Y].map (α.app x) =
      β.app (L[etaleZariskiRingedToposMorphism S].obj x) ≫
        L[E[p]].map (c[f].inv.app x) ≫ c[p].inv.app (L[(zariskiLiftedRingedToposMorphism.{u, u + 1} f)].obj x))
    (h : ∀ K, (∀ i : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((DerivedCategory.homologyFunctor _ i).obj K)) →
      IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} q)).derivedAdj α).app K))
    (M : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))))
    (hM : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj M).IsQuasicoherent) :
    IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction _ _ E[f]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q]).derivedAdj β).app M) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_qcZariskiLift X M ((DerivedCategory.homologyIn_iff M).mpr hM)
  have hK' := (DerivedCategory.homologyIn_iff K).mp hK
  have h₁ := isIso_derivedDirectImageComparison_app_of_isQuasicoherent f K hK'
  have h₂ := isIso_derivedDirectImageComparison_app_of_isQuasicoherent q _
    ((schemeEtaleZariskiQcPullbacks p).1 K hK')
  have := h K hK'
  apply (NatTrans.isIso_app_iff_of_iso _ e).mp
  exact (mateEquiv_app_isIso_iff_of_comparison_cube (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} q)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[f]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q]).derivedAdj
    c[g] c[p] c[f].inv c[q].inv α β cube K h₁ h₂).mp
      (Functor.map_isIso _ _)

end HodgeAtoms.SchemeEtaleZariski
