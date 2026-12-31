module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.counit_natural

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Naturality of the cochain pullback comparison in a morphism of cochain complexes. -/
theorem ringedToposPullbackCochainComparison_natural
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (g : X ⟶ Y) :
    letI : (Sheaf.modulePullback R S φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    (Sheaf.ringedToposTotalLeftPullback R S φ).map
        ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).map g) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app Y =
    (Sheaf.ringedToposPullbackCochainComparison R S φ).app X ≫
      (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))).map
        (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  letI : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  exact (Sheaf.ringedToposPullbackCochainComparison R S φ).naturality g

/-- Naturality of the inverse of the degreewise functor comparison on two-term complexes. -/
theorem cochainDoubleFunctorMapComplexIso_inv_natural
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ)
    {a a' : Arrow C} (s : a ⟶ a') :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctor C n).map s) ≫
      (cochainDoubleFunctorMapComplexIso F n).inv.app a' =
    (cochainDoubleFunctorMapComplexIso F n).inv.app a ≫
      (cochainDoubleFunctor D n).map (F.mapArrow.map s) := by
  exact (cochainDoubleFunctorMapComplexIso F n).inv.naturality s

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}

/-- Naturality of the derived pullback computation `thetaGammaLv` in the presentation arrow. -/
theorem thetaGammaLv_natural
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    {P P' : Arrow (FiniteLocallyFreeSheaf (thetaV Z))} (f : P ⟶ P') :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    (Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).map
        ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).map
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).map f)) ≫
      (thetaGammaLv (site := site) hStk hX Z P').hom =
    (thetaGammaLv (site := site) hStk hX Z P).hom ≫
      (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
        (((thetaPFl (site := site) Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map f) := by
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  letI : (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).choose
  haveI htermP : IsIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).app
      (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBEt Z) (-1)).obj P)) :=
    thetaGamma_termwisePullback_isIso (site := site) hStk hX Z P
  haveI htermP' : IsIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).app
      (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBEt Z) (-1)).obj P')) :=
    thetaGamma_termwisePullback_isIso (site := site) hStk hX Z P'
  let Z1 := asIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z)
    (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).app
    (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
      cochainDoubleFunctor (thetaBEt Z) (-1)).obj P))
  let Z1' := asIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z)
    (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).app
    (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
      cochainDoubleFunctor (thetaBEt Z) (-1)).obj P'))
  let Z2 := (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
    ((cochainDoubleFunctorMapComplexIso (Sheaf.modulePullback (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)) (-1)).app
      ((thetaPEt (site := site) hStk hX Z).mapArrow.obj P)).symm
  let Z2' := (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
    ((cochainDoubleFunctorMapComplexIso (Sheaf.modulePullback (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)) (-1)).app
      ((thetaPEt (site := site) hStk hX Z).mapArrow.obj P')).symm
  let Z3 := (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
    ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).mapIso
      (thetaGammaCounitArrow (site := site) hStk hX Z P))
  let Z3' := (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
    ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).mapIso
      (thetaGammaCounitArrow (site := site) hStk hX Z P'))
  have h1 :
      (Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).map
        ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).map
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).map f)) ≫
        Z1'.hom =
      Z1.hom ≫
        (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
          (((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
            (thetaVZ (site := site) hStk hX Z)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
            (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
              cochainDoubleFunctor (thetaBEt Z) (-1)).map f)) := by
    dsimp only [Z1, Z1']
    exact ringedToposPullbackCochainComparison_natural (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)
      (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBEt Z) (-1)).map f)
  have h2 :
      (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
        (((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).map f)) ≫
        Z2'.hom =
      Z2.hom ≫
        (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
          ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map
            ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
              (thetaVZ (site := site) hStk hX Z)).mapArrow.map
              ((thetaPEt (site := site) hStk hX Z).mapArrow.map f))) := by
    dsimp only [Z2, Z2']
    have hnat := cochainDoubleFunctorMapComplexIso_inv_natural
      (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)) (-1)
      ((thetaPEt (site := site) hStk hX Z).mapArrow.map f)
    simpa only [Functor.comp_map, Functor.map_comp, Functor.mapIso_hom,
      Iso.symm_hom, Iso.app_inv] using
      congrArg (fun t => (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map t) hnat
  have h3 :
      (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
        ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map
          ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
            (thetaVZ (site := site) hStk hX Z)).mapArrow.map
            ((thetaPEt (site := site) hStk hX Z).mapArrow.map f))) ≫
        Z3'.hom =
      Z3.hom ≫
        (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
          (((thetaPFl (site := site) Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map f) := by
    dsimp only [Z3, Z3']
    have hnat := thetaGammaCounitNatural (site := site) hStk hX Z f
    simpa only [Functor.map_comp, Functor.mapIso_hom, Functor.comp_map] using
      congrArg (fun t => (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
        ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map t)) hnat
  have glue {A A' B B' D D' :
        @DerivedCategory (thetaBFl (site := site) Z) _ _
          (thetaLocFl (site := site) Z)}
      (Zc : A ≅ B) (Zc' : A' ≅ B') (Ψ : B ≅ D) (Ψ' : B' ≅ D')
      (s : A ⟶ A') (g : B ⟶ B') (r : D ⟶ D')
      (hT : s ≫ Zc'.hom = Zc.hom ≫ g) (hΨ : g ≫ Ψ'.hom = Ψ.hom ≫ r) :
      s ≫ (Zc' ≪≫ Ψ').hom = (Zc ≪≫ Ψ).hom ≫ r := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hT, Category.assoc, hΨ,
      Category.assoc]
  have h12 := glue Z1 Z1' Z2 Z2'
    ((Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).map
      ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).map
        (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBEt Z) (-1)).map f)))
    ((@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
      (((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
        (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBEt Z) (-1)).map f)))
    ((@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
      ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map
        ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).mapArrow.map
          ((thetaPEt (site := site) hStk hX Z).mapArrow.map f))))
    h1 h2
  have h123 := glue (Z1 ≪≫ Z2) (Z1' ≪≫ Z2') Z3 Z3'
    ((Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).map
      ((@DerivedCategory.Q _ _ _ (thetaLocEt Z)).map
        (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
          cochainDoubleFunctor (thetaBEt Z) (-1)).map f)))
    ((@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
      ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map
        ((Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).mapArrow.map
          ((thetaPEt (site := site) hStk hX Z).mapArrow.map f))))
    ((@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).map
      (((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).map f))
    h12 h3
  have hdefP := thetaGammaLv_def (site := site) hStk hX Z P
  have hdefP' := thetaGammaLv_def (site := site) hStk hX Z P'
  rw [hdefP, hdefP']
  dsimp only [Z1, Z1', Z2, Z2', Z3, Z3'] at h123
  simpa only [Iso.trans_assoc] using h123

end HodgeAtoms.Stack
