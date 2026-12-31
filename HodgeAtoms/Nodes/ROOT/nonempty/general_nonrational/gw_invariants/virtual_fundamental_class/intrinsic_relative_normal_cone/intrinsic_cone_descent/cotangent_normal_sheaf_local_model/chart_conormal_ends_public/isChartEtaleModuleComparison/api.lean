module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


end

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- The étale comparison map determines its Zariski model uniquely. -/
theorem isChartEtaleModuleComparison.unique (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (model model' : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P E)
    (comparison : (normalChartEtaleModule P).obj N ⟶ E)
    (h : isChartEtaleModuleComparison P N E model comparison)
    (h' : isChartEtaleModuleComparison P N E model' comparison) : model = model' := by
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨W⟩
  ext x
  exact (h W x.down).symm.trans (h' W x.down)

set_option backward.isDefEq.respectTransparency true in
/-- The lifted presheaf map obtained from an étale realization map by both adjunctions. -/
theorem chartEtaleAdjointMap_def (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (comparison : (normalChartEtaleModule P).obj N ⟶ E) :
    chartEtaleAdjointMap P N E comparison =
  ((PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
      ((nativeZariskiPresheafLift P).obj N)
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E))
    (((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).homEquiv ((nativeZariskiModuleLift P).obj N) E)
      comparison) := by
  with_reducible_and_instances exact chartEtaleAdjointMap.eq_def P N E comparison

end HodgeAtoms.Stack
