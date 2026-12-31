module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.termwise_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic.api
import Mathlib.CategoryTheory.Adjunction.Unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- The bridge between two closed structures is determined by evaluation: evaluating after it for
the second structure is the evaluation of the first. -/
theorem monoidalClosedIhomFlipUnitComponent_hom_ev {C : Type*} [Category* C]
    [MonoidalCategory C] (c₁ c₂ : MonoidalClosed C) (X : Cᵒᵖ) :
    X.unop ◁ (monoidalClosedIhomFlipUnitComponent c₁ c₂ X).hom ≫
        (@ihom.ev C _ _ X.unop (c₂.closed _)).app (𝟙_ C) =
      (@ihom.ev C _ _ X.unop (c₁.closed _)).app (𝟙_ C) :=
  Adjunction.rightAdjointUniq_hom_app_counit
    (@ihom.adjunction C _ _ X.unop (c₁.closed _)) (@ihom.adjunction C _ _ X.unop (c₂.closed _))
    (𝟙_ C)

/-- The components of the bridge between two closed structures. -/
theorem monoidalClosedIhomFlipUnitIsoChange_app {C : Type*} [Category* C]
    [MonoidalCategory C] (c₁ c₂ : MonoidalClosed C) (X : Cᵒᵖ) :
    (monoidalClosedIhomFlipUnitIsoChange c₁ c₂).app X =
      monoidalClosedIhomFlipUnitComponent c₁ c₂ X := by
  rfl

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}

/-- The two components of the counit arrow at a chart are the values of the counit of the chart
morphism on the flat realizations of the two terms. -/
theorem thetaGammaCounitArrow_hom
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (thetaGammaCounitArrow (site := site) hStk hX Z P).hom.left =
        (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
            (thetaVZ (site := site) hStk hX Z)).map
          (eqToHom (Functor.congr_obj (thetaPEt_eq (site := site) hStk hX Z) P.left)) ≫
        (Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).app ((thetaPFl (site := site) Z).obj P.left) ∧
      (thetaGammaCounitArrow (site := site) hStk hX Z P).hom.right =
        (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
            (thetaVZ (site := site) hStk hX Z)).map
          (eqToHom (Functor.congr_obj (thetaPEt_eq (site := site) hStk hX Z) P.right)) ≫
        (Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).app ((thetaPFl (site := site) Z).obj P.right) :=
  arrowIsoOfCounit_hom (thetaPEt_eq (site := site) hStk hX Z) _ P _ _

/-- The inverse of the transpose arrow at a chart is given by the dual realization maps of the
two terms of the presentation. -/
theorem thetaGammaTransposeArrow_inv (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (thetaGammaTransposeArrow (site := site) Z P).inv.left =
        realizationDualMap F site ((thetaQ (F := F)).obj Z) P.right ∧
      (thetaGammaTransposeArrow (site := site) Z P).inv.right =
        realizationDualMap F site ((thetaQ (F := F)).obj Z) P.left :=
  arrowIsoOfIsoSquare_inv _ _
    (@asIso _ _ _ _ (realizationDualMap F site ((thetaQ (F := F)).obj Z) P.right)
      (thetaDualReal_isIso (site := site) Z P.right))
    (@asIso _ _ _ _ (realizationDualMap F site ((thetaQ (F := F)).obj Z) P.left)
      (thetaDualReal_isIso (site := site) Z P.left))
    (realizationDualMap_naturality F site ((thetaQ (F := F)).obj Z) P.hom)

/-- The derived pullback of the etale two-term complex of a presentation, as a composite: the
termwise pullback comparison, the pullback of a two-term complex, and the counit arrow. -/
theorem thetaGammaLv_def
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    letI : (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
        (thetaVZ (site := site) hStk hX Z)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (thetaREt Z)
        (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).choose
    haveI := thetaGamma_termwisePullback_isIso (site := site) hStk hX Z P
    thetaGammaLv (site := site) hStk hX Z P =
      asIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).app
          (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
            cochainDoubleFunctor (thetaBEt Z) (-1)).obj P)) ≪≫
        (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
          ((cochainDoubleFunctorMapComplexIso
              (Sheaf.modulePullback (thetaREt Z) (thetaRFl (site := site) Z)
                (thetaVZ (site := site) hStk hX Z)) (-1)).app
              ((thetaPEt (site := site) hStk hX Z).mapArrow.obj P)).symm ≪≫
            (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
              ((cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).mapIso
                (thetaGammaCounitArrow (site := site) hStk hX Z P)) := by
  rfl

/-- The chartwise presentation dual, as a composite of its five factors: the change of derived
closed structure, the dual of the derived pullback computation, the derived dual of a bounded
finite locally free complex, the signed dual of a two-term complex, and the transpose arrow. -/
theorem thetaGamma_def
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z)))
    (hbound : ∀ i : ℤ, i < -1 ∨ 0 < i →
      IsZero ((((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i))
    (hvanish : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero ((((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i))
    (hfree : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (thetaRFl (site := site) Z))
        ((((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site := site) Z) (-1)).obj P).X i)) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    letI := derived_monoidal_structure (thetaRFl (site := site) Z)
    letI := (derivedSheafMonoidalClosed (thetaRFl (site := site) Z)).some
    thetaGamma (site := site) hStk hX Z P =
      eqToIso (thetaDslice_obj (site := site) hStk hX Z _) ≪≫
    (monoidalClosedIhomFlipUnitIsoChange
      ((derivedSheafMonoidalClosed (thetaRFl (site := site) Z)).some)
      (derivedSheafMonoidalClosedData (thetaRFl (site := site) Z))).app _ ≪≫
    (letI := derivedSheafMonoidalClosedData (thetaRFl (site := site) Z);
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).mapIso
        ((thetaGammaLv (site := site) hStk hX Z P).symm.op)) ≪≫
    derivedSheafDual_of_bounded_finite_locally_free (thetaRFl (site := site) Z)
      (((thetaPFl (site := site) Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBFl (site:=site) Z) (-1)).obj P) (-1) 0 hbound hfree ≪≫
    (@DerivedCategory.Q _ _ _ (thetaLocFl (site := site) Z)).mapIso
      (sheafCochainDualArrowIso (thetaRFl (site := site) Z)
          ((thetaPFl (site := site) Z).mapArrow.obj P) hvanish ≪≫
        (cochainDoubleFunctor (thetaBFl (site := site) Z) 0).mapIso
          (thetaGammaTransposeArrow (site := site) Z P)) := by
  rfl

end HodgeAtoms.Stack
