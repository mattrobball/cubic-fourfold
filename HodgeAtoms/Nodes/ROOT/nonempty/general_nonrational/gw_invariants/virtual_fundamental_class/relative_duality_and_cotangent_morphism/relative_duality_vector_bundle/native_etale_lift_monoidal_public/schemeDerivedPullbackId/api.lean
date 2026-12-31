module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- On the localization image of a cochain complex `K`, the identity-pullback comparison
`schemeDerivedPullbackId T` is the left-derived counit of `𝟙 T` followed by the localized
`pullbackId T` identification on complexes. -/
theorem schemeDerivedPullbackId_hom_app_Q (T : Scheme.{u}) (K : CochainComplex T.Modules ℤ) :
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback (𝟙 T)).choose
    (schemeDerivedPullbackId T).hom.app (DerivedCategory.Q.obj K) =
      (Functor.totalLeftDerivedCounit
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app K ≫
        DerivedCategory.Q.map
          (((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackId T)
            (ComplexShape.up ℤ)) ≪≫
            Functor.mapHomologicalComplexIdIso T.Modules (ComplexShape.up ℤ)).hom.app K) := by
  letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback (𝟙 T)).choose
  let F := Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q
  let hIso : 𝟭 (CochainComplex T.Modules ℤ) ≅
      Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) :=
    NatIso.ofComponents
      (fun M => HomologicalComplex.Hom.isoOfComponents
        (fun i => (Scheme.Modules.pullbackId T).symm.app (M.X i))
        (fun i j _ => ((Scheme.Modules.pullbackId T).symm.hom.naturality (M.d i j)).symm))
      (fun {M N} φ => HomologicalComplex.hom_ext _ _ fun i =>
        (Scheme.Modules.pullbackId T).symm.hom.naturality (φ.f i))
  let e : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory T.Modules) ≅ F :=
    Functor.rightUnitor DerivedCategory.Q ≪≫
      (Functor.leftUnitor DerivedCategory.Q).symm ≪≫
      Functor.isoWhiskerRight hIso DerivedCategory.Q
  haveI : (𝟭 (DerivedCategory T.Modules)).IsLeftDerivedFunctor e.hom
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (𝟭 (DerivedCategory T.Modules)) e
  have hfac := Functor.leftDerivedNatTrans_app
    (Functor.totalLeftDerived F DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    (𝟭 (DerivedCategory T.Modules))
    (Functor.totalLeftDerivedCounit F DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    e.hom (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (𝟙 F) K
  have hfac' : (schemeDerivedPullbackId T).hom.app (DerivedCategory.Q.obj K) ≫
      DerivedCategory.Q.map (hIso.hom.app K) =
      (Functor.totalLeftDerivedCounit F DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app K := by
    simpa [schemeDerivedPullbackId, e, hIso, F, Category.assoc] using hfac
  have hinv : hIso.inv.app K =
      ((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackId T)
        (ComplexShape.up ℤ)) ≪≫
        Functor.mapHomologicalComplexIdIso T.Modules (ComplexShape.up ℤ)).hom.app K := by
    ext n
    simp [hIso]
  rw [← hinv, ← hfac', Category.assoc, ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
  simp

end HodgeAtoms
