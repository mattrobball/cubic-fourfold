module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison.as_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ
local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)
local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  L(etaleZariskiRingedToposMorphism X)
local notation "DM[" X "]" =>
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X) : IsDeligneMumford (schemeStack X))

/-- The comparison of derived pullbacks along a Cartesian square of schemes is the composite of the
two composition comparisons with the transport along the equality of the two diagonals. -/
theorem derivedPullbackSquareIso_eq_trans {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g) :
    Scheme.Modules.derivedPullbackComp f' g ≪≫
        eqToIso (congrArg (fun h => L[h]) sq.w.symm) ≪≫
          (Scheme.Modules.derivedPullbackComp g' f).symm =
      Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩ := rfl

/-- The compatibility square with all four base-change maps written as mates. -/
theorem schemeMateAgreement_mates {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    (nativeEtaleDerivedPullbackComparison g).app
          ((Stacks.Duality.derivedPushforward f).obj K) ≫
        (J[S']).map ((mateEquiv (Scheme.Modules.derivedAdjunction f)
          (Scheme.Modules.derivedAdjunction f')
          (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩).hom).app K) ≫
        (mateEquiv (Scheme.Modules.derivedAdjunction f')
          (derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C']))).derivedAdj
          (nativeEtaleDerivedPullbackComparison f')).app (L[g'].obj K) =
      L(inducedEtaleRingedToposMorphism (schemeStackMap g) (DM[S]) (DM[S'])).map
          ((mateEquiv (Scheme.Modules.derivedAdjunction f)
            (derivedPullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[S]) (DM[C]))).derivedAdj
            (nativeEtaleDerivedPullbackComparison f)).app K) ≫
        (mateEquiv (derivedPullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[S]) (DM[C]))).derivedAdj
            (derivedPullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C']))).derivedAdj
            ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[S']) (DM[C'])
                (schemeStackMap g) (schemeStackMap f')).symm ≪≫
              (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C']) (schemeNodalSquareCell sq)).symm ≪≫
              dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[C]) (DM[C'])
                (schemeStackMap f) (schemeStackMap g')).hom).app ((J[C]).obj K) ≫
        (unboundedTotalDirectImage
          (inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C']))).map
          ((nativeEtaleDerivedPullbackComparison g').app K) :=
  mate_square_of_comparisons (JS := J[S])
    (GE := L(inducedEtaleRingedToposMorphism (schemeStackMap g) (DM[S]) (DM[S'])))
    (FE' := L(inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C'])))
    (G := L[g]) (F' := L[f'])
    (JS' := J[S']) (JC' := J[C']) (F := L[f]) (G' := L[g'])
    (FE := L(inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[S]) (DM[C])))
    (GE' := L(inducedEtaleRingedToposMorphism (schemeStackMap g') (DM[C]) (DM[C'])))
    (JC := J[C]) (L₁ := L[f' ≫ g]) (L₂ := L[g' ≫ f])
    (E₁ := L(inducedEtaleRingedToposMorphism (schemeStackMap (f' ≫ g)) (DM[S]) (DM[C'])))
    (E₂ := L(inducedEtaleRingedToposMorphism (schemeStackMap (g' ≫ f)) (DM[S]) (DM[C'])))
    _ _ _ _ (nativeEtaleDerivedPullbackComparison g) (nativeEtaleDerivedPullbackComparison f')
    (nativeEtaleDerivedPullbackComparison f) (nativeEtaleDerivedPullbackComparison g')
    (nativeEtaleDerivedPullbackComparison (f' ≫ g))
    (nativeEtaleDerivedPullbackComparison (g' ≫ f))
    (dmEtaleDerivedTriangleComparison (schemeStackMap g) (schemeStackMap f')
        (schemeStackMap (f' ≫ g)) (eqToIso (schemeStackMap_comp_eq f' g).symm)
        (DM[S']) (DM[S]) (DM[C']))
    (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C'])
        (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
          (schemeStackMap (f' ≫ g)) (schemeStackMap (g' ≫ f))
          (congrArg schemeStackMap sq.w.symm)))
    (dmEtaleDerivedTriangleComparison (schemeStackMap f) (schemeStackMap g')
        (schemeStackMap (g' ≫ f)) (eqToIso (schemeStackMap_comp_eq g' f).symm)
        (DM[C]) (DM[S]) (DM[C']))
    (Scheme.Modules.derivedPullbackComp f' g)
    (eqToIso (congrArg (fun h => L[h]) sq.w.symm))
    (Scheme.Modules.derivedPullbackComp g' f) _ (derivedPullbackSquareIso_eq_trans f g f' g' sq) _
    (schemeSquare_etaleCell_eq f g f' g' sq)
    (nativeEtaleDerivedPullbackComparison_comp f' g)
    (nativeEtaleDerivedPullbackComparison_eqToIso sq.w.symm)
    (nativeEtaleDerivedPullbackComparison_comp_inv g' f) K

/-- The direct-image factor for `f` is the mate of the inverse-image comparison for `f`. -/
theorem schemeFlatBaseChangeCmpA_eq_mate {C S : Scheme.{u}} (f : C ⟶ S)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpA f K =
      (mateEquiv (Scheme.Modules.derivedAdjunction f)
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[S]) (DM[C]))).derivedAdj
        (nativeEtaleDerivedPullbackComparison f)).app K :=
  congr_app (nativeEtaleDerivedPushforwardComparison_eq_mate f) K

/-- The direct-image factor for `f'` is the mate of the inverse-image comparison for `f'`. -/
theorem schemeFlatBaseChangeCmpB_eq_mate {C S' C' : Scheme.{u}} (f' : C' ⟶ S')
    (g' : C' ⟶ C) (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpB f' g' K =
      (mateEquiv (Scheme.Modules.derivedAdjunction f')
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C']))).derivedAdj
        (nativeEtaleDerivedPullbackComparison f')).app (L[g'].obj K) :=
  congr_app (nativeEtaleDerivedPushforwardComparison_eq_mate f') (L[g'].obj K)

/-- The étale base-change factor is the mate of the comparison of étale inverse images given by
the square cell. -/
theorem schemeFlatBaseChangeCmpCE_eq_mate {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpCE f g f' g' sq K =
      (mateEquiv (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[S]) (DM[C]))).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f') (DM[S']) (DM[C']))).derivedAdj
        ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[S']) (DM[C'])
            (schemeStackMap g) (schemeStackMap f')).symm ≪≫
          (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C']) (schemeNodalSquareCell sq)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[C]) (DM[C'])
            (schemeStackMap f) (schemeStackMap g')).hom).app ((J[C]).obj K) :=
  (etaleDerivedBaseChangeSchemeApex_eq_ofCell f g f' g' sq
    (schemeTwoFibreProduct_isDeligneMumford f g) ((J[C]).obj K)).trans
    (congr_app (dmDerivedBaseChangeComparisonOfCell_eq (schemeStackMap f) (schemeStackMap g)
      (schemeStackMap g') (schemeStackMap f') (schemeNodalSquareCell sq)
      (DM[C]) (DM[S]) (DM[C']) (DM[S']) _ _) ((J[C]).obj K))

end HodgeAtoms.SchemeEtaleZariski
