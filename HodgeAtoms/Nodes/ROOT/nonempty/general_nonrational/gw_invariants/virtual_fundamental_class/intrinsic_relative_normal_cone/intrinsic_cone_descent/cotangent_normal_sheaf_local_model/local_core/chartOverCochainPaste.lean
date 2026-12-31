module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangle

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack.CotangentLocal

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))]
/-- The derived and ordinary module comparisons of a stack triangle
correspond under the cochain comparison. -/
theorem chartOver_cochain_paste
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {j : StackInGroupoids.Hom Z X}
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) j (g.vcomp f))
    (K : CochainComplex (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X))) ℤ) :
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let J := inducedEtaleRingedToposMorphism j hX hZ
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose_spec.2
    let m := etaleModuleTwoIso a hX hZ ≪≫ etaleModuleCompIso f g hX hY hZ
    let γ := dmEtaleDerivedTwoMorphism hX hZ a ≪≫ dmDerivedPullbackCompIso f g hX hY hZ
    γ.hom.app (DerivedCategory.Q.obj K) ≫
      (dmStackDerivedPullback g hY hZ).map ((ringedToposPullbackCochainComparison _ _ F).app K) ≫
      (ringedToposPullbackCochainComparison _ _ G).app
        (((modulePullback _ _ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (ringedToposPullbackCochainComparison _ _ J).app K ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K) := by
  intro F G J m γ
  simp only [γ, Iso.trans_hom, NatTrans.comp_app, Category.assoc, m,
    etaleModuleTwoIso_eq, etaleModuleCompIso_eq]
  exact dmPullbackCochain_paste f g hX hY hZ a K

end HodgeAtoms.Stack.CotangentLocal
