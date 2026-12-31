module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_scheme_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_marked_charts

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_etale_tests

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular HodgeAtoms.Nodes.Concepts
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

namespace Stack

/-- Compare test pullback with section restriction on the scheme stack of a chart. -/
abbrev pointSectionChartIso {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (z : X.toSchPseudofunctor.CoGrothendieck)
    (J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    {U : Scheme.{0}} (p : U ⟶ z.base) (s : z.base ⟶ U) :=
  (dmModulePullback (projectiveBundlePoint z) hX (schemeStack_isDeligneMumford z.base)).obj J ≅
    stackSectionCotangentModule (schemeStack_isDeligneMumford z.base)
      (schemeStack_isDeligneMumford U) (schemeStackMap p) (schemeStackMap s)

/-- A family of comparisons to section restrictions on scheme stacks
intertwining test transport with the differential of the induced map of curves. -/
structure pointSectionChartModel {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {n : ℕ} (i : Fin n) (g : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    where
  comparison : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        pointSectionChartIso hX ⟨Spec R, x⟩ J P.toBase (P.marking i)
  natural :
    ∀ {R A : CommRingCat.{0}} (f : R ⟶ A)
      (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
      (_ht : t.base = Spec.map f)
      (P_A : PointedPrestableFamily (Spec A) n)
      (e_A : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P_A.total)
      (hbA : e_A.hom ≫ yoneda.map P_A.toBase =
        (MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).space.hom.hom)
      (hmA : ∀ j, yoneda.map (P_A.marking j) ≫ e_A.inv =
        ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).marking j).hom)
      (P_R : PointedPrestableFamily (Spec R) n)
      (e_R : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.left.obj ≅
        yoneda.obj P_R.total)
      (hbR : e_R.hom ≫ yoneda.map P_R.toBase =
        (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom)
      (hmR : ∀ j, yoneda.map (P_R.marking j) ≫ e_R.inv =
        ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).marking j).hom)
      (φ : P_A.total ⟶ P_R.total)
      (_hφ : e_A.hom ≫ yoneda.map φ =
        ((MarkedCurveSections.familyHom ((Pseudofunctor.CoGrothendieck.map g).map t).fiber).left.hom ≫
          Limits.pullback.fst
            (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map t.base).hom) ≫ e_R.hom)
      (hq : φ ≫ P_R.toBase = P_A.toBase ≫ t.base)
      (ha : P_A.marking i ≫ φ = t.base ≫ P_R.marking i),
      (dmPointPullbackIso hX t J).hom ≫ (comparison A x P_A e_A hbA hmA).hom =
        (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap t.base)
          (schemeStack_isDeligneMumford (Spec R)) (schemeStack_isDeligneMumford (Spec A)))).map
          (comparison R y P_R e_R hbR hmR).hom ≫
        schemeSectionTransition P_R.toBase (P_R.marking i) P_A.toBase (P_A.marking i)
          t.base φ hq ha

/-- Compose a comparison on a test arrow with the scheme realization square. -/
theorem testPointCompatible_comp {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {z w : X.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    {J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))}
    (D : schemeSectionChartModel)
    {U V : Scheme.{0}} (p : U ⟶ w.base) (s : w.base ⟶ U) (q : V ⟶ z.base) (r : z.base ⟶ V)
    (g : V ⟶ U) (hp : g ≫ p = q ≫ t.base) (hs : r ≫ g = t.base ≫ s)
    (e : pointSectionChartIso hX w J p s) (e' : pointSectionChartIso hX z J q r)
    (h : (dmPointPullbackIso hX t J).hom ≫ e'.hom =
      (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap t.base)
        (schemeStack_isDeligneMumford w.base) (schemeStack_isDeligneMumford z.base))).map e.hom ≫
        schemeSectionTransition p s q r t.base g hp hs) :
    testPointCompatible (J := J) (N := gwMarkedSectionCotangentLine p s)
      (N' := gwMarkedSectionCotangentLine q r) hX t
      (e ≪≫ D.comparison p s) (e' ≪≫ D.comparison q r)
      (schemeSectionCotangentPullback p s q r t.base g t.base hp hs) := by
  unfold testPointCompatible
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, D.natural]

/-- Combining the two naturalities gives the chart equation used to lift the line. -/
theorem pointSectionChartModel_compatible {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {n : ℕ} (i : Fin n) (g : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))}
    (D : schemeSectionChartModel) (M : pointSectionChartModel hX i g J) :
    testPointMarkedCompatible hX i g (J := J) (fun R x P e hb hm =>
      M.comparison R x P e hb hm ≪≫ D.comparison P.toBase (P.marking i)) := by
  unfold testPointMarkedCompatible
  intro R A f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha
  exact testPointCompatible_comp (J := J) hX t D PR.toBase (PR.marking i) PA.toBase
    (PA.marking i) φ hq ha (M.comparison R y PR eR hbR hmR) (M.comparison A x PA eA hbA hmA)
    (M.natural f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha)

end Stack

/-- A section model of the universal curve and the scheme comparison suffice
for the marked representation of the ordinary psi line. -/
theorem verticalCotangentOfSectionModels (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    [hDclosed : (degreeStableMapProperty V n β).IsClosedUnderMapObj]
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization V n β)) (i : Fin n)
    (g : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (j : (degreeStableMapProperty V n β).fullsubcategory ⟶
      ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).comp
        (stableMapDMRealization V n β).X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty V n β).fullsubcategory j)
    (hg : Nonempty (liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β))
    (D : schemeSectionChartModel)
    (M : let p := chosenStableMapMarkedCotangentPresentation V n β hM.1
      pointSectionChartModel hM.1 i g (stackSectionCotangentModule hM.1 p.hU p.π (p.σ i)))
    (L : StackFiniteLocallyFreeModule (stableMapDMRealization V n β).X)
    (eL : stackFiniteLocallyFree_toEtale L ≅ stableMapPsiPowerCotangentModule V n β hM.1
      (chosenStableMapMarkedCotangentPresentation V n β hM.1) i)
    : IsMarkedCotangentRepresentationAlong i g L := by
  exact verticalCotangentOfMarkedCharts V n β hM i g j hj hg
    ⟨_, pointSectionChartModel_compatible hM.1 i g D M⟩ L eL

end HodgeAtoms
