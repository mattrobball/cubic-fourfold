module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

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

/-- The étale cell of a Cartesian square of schemes, written with the chosen comparisons for
compositions, is the paste of the triangle comparisons of its two halves. -/
theorem schemeSquare_etaleCell_eq {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g) :
    dmEtaleDerivedTriangleComparison (schemeStackMap g) (schemeStackMap f')
        (schemeStackMap (f' ≫ g)) (eqToIso (schemeStackMap_comp_eq f' g).symm)
        (DM[S']) (DM[S]) (DM[C']) ≪≫
      dmEtaleDerivedTwoMorphism (DM[S]) (DM[C'])
        (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
          (schemeStackMap (f' ≫ g)) (schemeStackMap (g' ≫ f))
          (congrArg schemeStackMap sq.w.symm)) ≪≫
      (dmEtaleDerivedTriangleComparison (schemeStackMap f) (schemeStackMap g')
        (schemeStackMap (g' ≫ f)) (eqToIso (schemeStackMap_comp_eq g' f).symm)
        (DM[C]) (DM[S]) (DM[C'])).symm =
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[S']) (DM[C'])
        (schemeStackMap g) (schemeStackMap f')).symm ≪≫
      (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C']) (schemeNodalSquareCell sq)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[C]) (DM[C'])
        (schemeStackMap f) (schemeStackMap g') := by
  obtain ⟨-, -, hVert, -, -, -, -, -⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  have hTRefl : ∀ {P' Q' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
      (hQ' : IsDeligneMumford Q') (t : StackInGroupoids.Hom Q' P'),
      dmEtaleDerivedTwoMorphism hP' hQ'
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t) = Iso.refl _ := by
    intro P' Q' hP' hQ' t
    set e0 := dmEtaleDerivedTwoMorphism hP' hQ'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
    have hh := hVert hP' hQ'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
    simp only [Iso.trans_refl] at hh
    calc e0 = Iso.refl _ ≪≫ e0 := (Iso.refl_trans e0).symm
      _ = (e0.symm ≪≫ e0) ≪≫ e0 := by rw [e0.symm_self_id]
      _ = e0.symm ≪≫ (e0 ≪≫ e0) := by rw [Iso.trans_assoc]
      _ = e0.symm ≪≫ e0 := (congrArg (fun x => e0.symm ≪≫ x) hh).symm
      _ = Iso.refl _ := e0.symm_self_id
  have hTsymm : ∀ {P' Q' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
      (hQ' : IsDeligneMumford Q') {u₀ v₀ : StackInGroupoids.Hom Q' P'}
      (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) u₀ v₀),
      dmEtaleDerivedTwoMorphism hP' hQ' θ.symm =
        (dmEtaleDerivedTwoMorphism hP' hQ' θ).symm := by
    intro P' Q' hP' hQ' u₀ v₀ θ
    have h := hVert hP' hQ' θ θ.symm
    rw [Iso.self_symm_id, hTRefl] at h
    apply Iso.ext
    have h2 : (dmEtaleDerivedTwoMorphism hP' hQ' θ).hom ≫
        (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom = 𝟙 _ := by
      simpa using congrArg Iso.hom h.symm
    calc
      (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom
        = 𝟙 _ ≫ (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom := by
            rw [Category.id_comp]
      _ = ((dmEtaleDerivedTwoMorphism hP' hQ' θ).inv ≫
            (dmEtaleDerivedTwoMorphism hP' hQ' θ).hom) ≫
            (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom := by
            rw [Iso.inv_hom_id]
      _ = (dmEtaleDerivedTwoMorphism hP' hQ' θ).inv ≫
            ((dmEtaleDerivedTwoMorphism hP' hQ' θ).hom ≫
              (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom) := by
            rw [Category.assoc]
      _ = (dmEtaleDerivedTwoMorphism hP' hQ' θ).inv := by
            rw [h2, Category.comp_id]
  let cell_f'g : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap f').vcomp (schemeStackMap g)) (schemeStackMap (f' ≫ g)) :=
    eqToIso (schemeStackMap_comp_eq f' g).symm
  let cell_g'f : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap g').vcomp (schemeStackMap f)) (schemeStackMap (g' ≫ f)) :=
    eqToIso (schemeStackMap_comp_eq g' f).symm
  let cell_w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (schemeStackMap (f' ≫ g)) (schemeStackMap (g' ≫ f)) :=
    eqToIso (congrArg schemeStackMap sq.w.symm)
  change dmEtaleDerivedTriangleComparison _ _ _ cell_f'g _ _ _ ≪≫
    dmEtaleDerivedTwoMorphism _ _ cell_w ≪≫
    (dmEtaleDerivedTriangleComparison _ _ _ cell_g'f _ _ _).symm = _
  have hCellEq : (cell_f'g ≪≫ cell_w) ≪≫ cell_g'f.symm = (schemeNodalSquareCell sq).symm := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact Discrete.hom_eq
  rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
    Iso.trans_symm, Iso.symm_symm_eq, ← hTsymm]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C']) cell_f'g),
    ← hVert, ← Iso.trans_assoc (dmEtaleDerivedTwoMorphism (DM[S]) (DM[C']) (cell_f'g ≪≫ cell_w)),
    ← hVert, hCellEq]
  simp only [hTsymm]
  rfl

/-- The native-to-étale comparison of derived inverse images does not change along an equality
of morphisms of schemes. -/
theorem nativeEtaleDerivedPullbackComparison_eqToIso {X S : Scheme.{u}} {h₁ h₂ : X ⟶ S}
    (hw : h₁ = h₂) (Y : DerivedCategory S.Modules) :
    (dmEtaleDerivedTwoMorphism (DM[S]) (DM[X])
        (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
          (schemeStackMap h₁) (schemeStackMap h₂) (congrArg schemeStackMap hw))).hom.app
        ((J[S]).obj Y) ≫
      (nativeEtaleDerivedPullbackComparison h₂).app Y =
    (nativeEtaleDerivedPullbackComparison h₁).app Y ≫
      (J[X]).map ((eqToIso (congrArg (fun h => L[h]) hw)).hom.app Y) := by
  subst hw
  have hr : (dmEtaleDerivedTwoMorphism (DM[S]) (DM[X])
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
        (schemeStackMap h₁))).hom.app ((J[S]).obj Y) = 𝟙 _ :=
    dmEtaleDerivedTwoMorphism_refl_app (DM[S]) (DM[X]) (schemeStackMap h₁) ((J[S]).obj Y)
  have hj : (J[X]).map ((eqToIso (rfl : L[h₁] = L[h₁])).hom.app Y) = 𝟙 _ :=
    CategoryTheory.Functor.map_id (J[X]) _
  exact (congrArg (fun m => m ≫ (nativeEtaleDerivedPullbackComparison h₁).app Y) hr).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (fun m => (nativeEtaleDerivedPullbackComparison h₁).app Y ≫ m) hj.symm)))

/-- The composition law of the native-to-étale comparison of derived inverse images, solved
for the comparison of the composite. -/
theorem nativeEtaleDerivedPullbackComparison_comp_inv {C S C' : Scheme.{u}}
    (g' : C' ⟶ C) (f : C ⟶ S) (Y : DerivedCategory S.Modules) :
    (nativeEtaleDerivedPullbackComparison (g' ≫ f)).app Y ≫
        (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y) =
      (dmEtaleDerivedTriangleComparison (schemeStackMap f) (schemeStackMap g')
          (schemeStackMap (g' ≫ f)) (eqToIso (schemeStackMap_comp_eq g' f).symm)
          (DM[C]) (DM[S]) (DM[C'])).inv.app ((J[S]).obj Y) ≫
        L(inducedEtaleRingedToposMorphism (schemeStackMap g') (DM[C]) (DM[C'])).map
          ((nativeEtaleDerivedPullbackComparison f).app Y) ≫
        (nativeEtaleDerivedPullbackComparison g').app (L[f].obj Y) := by
  let g'E := inducedEtaleRingedToposMorphism (schemeStackMap g') (DM[C]) (DM[C'])
  let cell_g'f : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap g').vcomp (schemeStackMap f)) (schemeStackMap (g' ≫ f)) :=
    eqToIso (schemeStackMap_comp_eq g' f).symm
  have h2 := nativeEtaleDerivedPullbackComparison_comp g' f Y
  let T := dmEtaleDerivedTriangleComparison (schemeStackMap f) (schemeStackMap g')
    (schemeStackMap (g' ≫ f)) cell_g'f (DM[C]) (DM[S]) (DM[C'])
  have h2T : T.hom.app ((J[S]).obj Y) ≫
      (nativeEtaleDerivedPullbackComparison (g' ≫ f)).app Y =
    L(g'E).map ((nativeEtaleDerivedPullbackComparison f).app Y) ≫
      (nativeEtaleDerivedPullbackComparison g').app (L[f].obj Y) ≫
      (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).hom.app Y) := h2
  have hmapc : (J[C']).map
        ((Scheme.Modules.derivedPullbackComp g' f).hom.app Y) ≫
      (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact CategoryTheory.Functor.map_id (J[C']) _
  have h2a := congrArg (fun m => T.inv.app ((J[S]).obj Y) ≫
      m ≫ (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y)) h2T
  simp only [Category.assoc] at h2a
  calc
    (nativeEtaleDerivedPullbackComparison (g' ≫ f)).app Y ≫
        (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y)
      = T.inv.app ((J[S]).obj Y) ≫
          (T.hom.app ((J[S]).obj Y) ≫
            ((nativeEtaleDerivedPullbackComparison (g' ≫ f)).app Y ≫
              (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y))) := by
          rw [Iso.inv_hom_id_app_assoc]
    _ = T.inv.app ((J[S]).obj Y) ≫
          (L(g'E).map ((nativeEtaleDerivedPullbackComparison f).app Y) ≫
            ((nativeEtaleDerivedPullbackComparison g').app (L[f].obj Y) ≫
              ((J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).hom.app Y) ≫
                (J[C']).map ((Scheme.Modules.derivedPullbackComp g' f).inv.app Y)))) := h2a
    _ = T.inv.app ((J[S]).obj Y) ≫
          (L(g'E).map ((nativeEtaleDerivedPullbackComparison f).app Y) ≫
            (nativeEtaleDerivedPullbackComparison g').app (L[f].obj Y)) := by
          rw [hmapc]
          simp only [Functor.comp_obj, Category.comp_id]

end HodgeAtoms.SchemeEtaleZariski
