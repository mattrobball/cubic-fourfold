module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of an étale realization agree if their values on the Zariski
sections in a chosen model agree. The target can be any étale module. -/
theorem chartZariski_sections_ext (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let O := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    let I := (normalChartEtaleModule P).obj N
    ∀ (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
          schemeEtaleZariskiModulePresheaf P I) (a b : I ⟶ E),
      (∀ (V : P.Opens) (x : N.val.obj (op V)),
        let z := cast (etaleZariskiDirectImage_obj_eq_top P I V) (r.hom.app (op V) (ULift.up x))
        (a.val.app (op (O.obj V))).hom z = (b.val.app (op (O.obj V))).hom z) →
      a = b := by
  intro chart O I r a b h
  let g := etaleZariskiRingedToposMorphism P
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ g
  apply (adj.homEquiv ((nativeZariskiModuleLift P).obj N) E).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply congrArg (adj.unit.app _ ≫ ·)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let V := AsSmall.equiv.inverse.obj U.unop
  let x := r.inv.app (op V) y
  have hx : r.hom.app (op V) (ULift.up x.down) = y :=
    congrArg (fun f => (f.app (op V)).hom y) r.inv_hom_id
  have ht := h V x.down
  try dsimp only at ht
  rw [hx] at ht
  let z := cast (etaleZariskiDirectImage_obj_eq_gen P I U) y
  have h₁ := etaleZariskiDirectImage_map_app_cast P a U z
  have h₂ := etaleZariskiDirectImage_map_app_cast P b U z
  have hz : cast (etaleZariskiDirectImage_obj_eq_gen P I U).symm z = y := by simp [z]
  rw [hz] at h₁ h₂
  exact h₁.trans ((congrArg (cast (etaleZariskiDirectImage_obj_eq_gen P E U).symm) ht).trans h₂.symm)

end HodgeAtoms.Stack
