module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.test_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_cell.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

theorem seidelDegreeZeroComp {X Y Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (j : StackInGroupoids.Hom Z X) (e : j = g.vcomp f)
    (M : DifferentialStackModules X) {N : DifferentialStackModules Z}
    (ψ : (dmModulePullback g hY hZ).obj ((dmModulePullback f hX hY).obj M) ⟶ N) :
    (dmEtaleDerivedTwoMorphism hX hZ (eqToIso e)).hom.app (dmDegreeZero M) ≫
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app (dmDegreeZero M) ≫
      (dmStackDerivedPullback g hY hZ).map (dmDegreeZeroPullback f hX hY M) ≫
      dmDegreeZeroPullback g hY hZ ((dmModulePullback f hX hY).obj M) ≫
      (DerivedCategory.singleFunctor _ 0).map ψ =
    dmDegreeZeroPullback j hX hZ M ≫
      (DerivedCategory.singleFunctor _ 0).map ((dmModulePullbackCongr hX hZ e).hom.app M ≫
        (dmModulePullbackComp g f hZ hY hX).inv.app M ≫ ψ) := by
  have hc : etalePullbackTwoIso hX hZ (eqToIso e) = dmModulePullbackCongr hX hZ e := by
    subst j
    have h : etalePullbackTwoIso hX hZ
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f)) = Iso.refl _ := by
      have h2 := etalePullbackTwoIso_trans hX hZ
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f))
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f))
      rw [Iso.refl_trans] at h2
      have h3 := congrArg (fun z => z ≪≫ (etalePullbackTwoIso hX hZ
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f))).symm) h2
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
    rw [dmModulePullbackCongr_def]
    exact h
  rw [dmDegreeZeroPullback_comp, dmDegreeZeroPullback_two, hc]
end HodgeAtoms
