module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.common_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.common_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Pulling a module map back along the scheme identity and applying both
canonical comparisons recovers the original map. -/
theorem nodalRefinementUnit {C T : Scheme.{u}} (k : T ⟶ C)
    (L : Mod[schemeStack C]) (M : Mod[schemeStack T])
    (t : (etalePullback DM[C] DM[T] (schemeStackMap k)).obj L ⟶ M)
    (d : IsDeligneMumford (schemeStack T)) :
    let c : Cell(schemeStack T, schemeStack C;
        schemeStackMap k, (schemeStackMap (𝟙 T)).vcomp (schemeStackMap k)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := (schemeStack C).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq (𝟙 T) k).symm.trans
          (congrArg schemeStackMap (Category.id_comp k))).symm
    ((etalePullbackCell DM[C] DM[T] DM[T] (schemeStackMap k)
        (schemeStackMap (𝟙 T)) c).hom.app L ≫
        (etalePullback DM[T] DM[T] (schemeStackMap (𝟙 T))).map t) ≫
      (etaleModuleTwoIso
          (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack T).toSchPseudofunctor)
            (G := (schemeStack T).toSchPseudofunctor))
            _ _ (schemeStackMap_id_eq T)) d d).hom.app M ≫
        (etaleModuleIdIso (schemeStack T) d).hom.app M = t := by
  have hd : DM[T] = d := Subsingleton.elim _ _
  cases hd
  intro c
  let I := etalePullbackTwoIso DM[T] DM[T] (cellOfEq (schemeStackMap_id_eq T)) ≪≫
    etaleModuleIdIso (schemeStack T) DM[T]
  have hi : (etalePullbackCell DM[C] DM[T] DM[T] (schemeStackMap k)
      (schemeStackMap (𝟙 T)) c).hom.app L ≫ I.hom.app _ = 𝟙 _ :=
    etalePullbackCell_schemeId_cancel k L
  have hnat := I.hom.naturality t
  dsimp only [Functor.id_map] at hnat
  have he : etaleModuleTwoIso (cellOfEq (schemeStackMap_id_eq T)) DM[T] DM[T] =
      etalePullbackTwoIso DM[T] DM[T] (cellOfEq (schemeStackMap_id_eq T)) := by
    rw [etaleModuleTwoIso_eq, etalePullbackTwoIso_eq]
  erw [he, Category.assoc, hnat, ← Category.assoc, hi, Category.id_comp]
end HodgeAtoms
