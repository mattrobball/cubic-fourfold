module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

unseal dmModulePullback in
/-- The degree-zero comparison commutes with composition of stack pullbacks. -/
theorem dmDegreeZeroPullback_comp {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : DifferentialStackModules X) {N : DifferentialStackModules Z}
    (ψ : (dmModulePullback g hY hZ).obj ((dmModulePullback f hX hY).obj M) ⟶ N) :
    (dmDerivedPullbackCompIso f g hX hY hZ).hom.app (dmDegreeZero M) ≫
        (dmStackDerivedPullback g hY hZ).map (dmDegreeZeroPullback f hX hY M) ≫
        dmDegreeZeroPullback g hY hZ ((dmModulePullback f hX hY).obj M) ≫
        (DerivedCategory.singleFunctor _ 0).map ψ =
      dmDegreeZeroPullback (g.vcomp f) hX hZ M ≫
        (DerivedCategory.singleFunctor _ 0).map ((dmModulePullbackComp g f hZ hY hX).inv.app M ≫ ψ) := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G := inducedEtaleRingedToposMorphism g hY hZ
  let GF := inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Y) F
  have hG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing Y) (S := EtaleRing Z) G
  have hFG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Z) FG
  have hGF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Z) GF
  letI := hF.choose
  letI := hG.choose
  letI := hFG.choose
  letI := hGF.choose
  letI := hF.choose_spec
  letI := hG.choose_spec
  letI := hFG.choose_spec
  letI := hGF.choose_spec
  let e := etaleRingedToposCompositionIso f g hX hY hZ
  have h₁ := ringedToposSinglePullbackComparison_comp F G 0 M ψ
  have h₂ := ringedToposSinglePullbackComparison_two e 0 M
    ((Sheaf.modulePullbackCompIso F G).hom.app M ≫ ψ)
  rw [dmModulePullbackComp_eq_etaleModuleCompIso, etaleModuleCompIso_eq]
  simp only [Iso.symm_inv, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  exact (Category.assoc ((Sheaf.totalPullbackTwoMorphismComparison e).hom.app (dmDegreeZero M))
    ((Sheaf.totalPullbackCompositionComparison F G).hom.app (dmDegreeZero M)) _).trans ((congrArg (fun z =>
      (Sheaf.totalPullbackTwoMorphismComparison e).hom.app (dmDegreeZero M) ≫ z) h₁.symm).trans h₂)

end HodgeAtoms
