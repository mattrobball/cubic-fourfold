module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.lift_linearization_general
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.bubble_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_etale_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi_cotangent_aux

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

namespace Stack

variable {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
  {z w : X.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
  {J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing X.toSchPseudofunctor))}
  {N : w.base.Modules} {N' : z.base.Modules}

/-- An identification on the test scheme, in its small étale module category. -/
abbrev testPointChartIso (z : X.toSchPseudofunctor.CoGrothendieck)
    (J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))) (N : z.base.Modules) :=
  (dmModulePullback (projectiveBundlePoint z) hX (schemeStack_isDeligneMumford z.base)).obj J ≅ (normalChartEtaleModule z.base).obj N

/-- A test comparison intertwines étale transport with a given scheme map. -/
def testPointCompatible
    (v : testPointChartIso hX w J N)
    (v' : testPointChartIso hX z J N')
    (b : (Scheme.Modules.pullback t.base).obj N ⟶ N') : Prop :=
  (dmPointPullbackIso hX t J).hom ≫ v'.hom =
    (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap t.base)
      (schemeStack_isDeligneMumford w.base) (schemeStack_isDeligneMumford z.base))).map v.hom ≫
    (normalChartEtaleModulePullbackComparison t.base).inv.app N ≫
    (normalChartEtaleModule z.base).map b

/-- The transitions of a Zariski model commute with lifts of compatible chart comparisons. -/
theorem testPointModel_natural
    {hJ : SheafOfModules.isFiniteLocallyFree.{1,1,1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) J} (B : RepresentModels hX J hJ)
    (v : testPointChartIso hX w J N) (v' : testPointChartIso hX z J N')
    (hN : SheafOfModules.isFiniteLocallyFree w.base.ringCatSheaf N)
    (hN' : SheafOfModules.isFiniteLocallyFree z.base.ringCatSheaf N')
    (b : (Scheme.Modules.pullback t.base).obj N ⟶ N')
    (hv : testPointCompatible hX t v v' b) :
    B.phi t ≫ (normalChartEtaleLiftIso (B.hF0 z) hN' (B.e z ≪≫ v')).hom =
      (Scheme.Modules.pullback t.base).map
        (normalChartEtaleLiftIso (B.hF0 w) hN (B.e w ≪≫ v)).hom ≫ b := by
  refine normalChartEtaleLiftIso_natural (B.hF0 w) hN _ t.base (B.hF0 z) hN' ?_ _ (B.phi t) b ?_
  · let W : FiniteLocallyFreeSheaf w.base := ⟨B.F0 w, B.hF0 w⟩
    have h := ((FiniteLocallyFreeSheaf.pullback t.base).obj W).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
    exact h
  · unfold testPointCompatible at hv
    rw [B.hphi]
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, hv]

/-- The comparisons with marked lines intertwine pullback on every chart arrow. -/
def testPointMarkedCompatible {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {n : ℕ} (i : Fin n) (g : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))}
    (γ : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        testPointChartIso hX ⟨Spec R, x⟩ J (gwMarkedSectionCotangentLine P.toBase (P.marking i)))
    : Prop :=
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
      testPointCompatible (X := X) (J := J) (z := ⟨Spec A, x⟩) (w := ⟨Spec R, y⟩)
        (N := gwMarkedSectionCotangentLine P_R.toBase (P_R.marking i))
        (N' := gwMarkedSectionCotangentLine P_A.toBase (P_A.marking i)) hX t (γ R y P_R e_R hbR hmR) (γ A x P_A e_A hbA hmA)
        (schemeSectionCotangentPullback P_R.toBase (P_R.marking i)
          P_A.toBase (P_A.marking i) t.base φ t.base hq ha)

end Stack

/-- A comparison of the étale realizations of a bundle and a marked cotangent
line induces a representation if the two chart comparisons respect test arrows. -/
theorem verticalCotangentOfEtaleComparisons {X : StackInGroupoids.{0}} {n : ℕ} (i : Fin n)
    (g : X.toSchPseudofunctor ⟶ markedCurveStack n) (L : StackFiniteLocallyFreeModule X)
    (key : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      ∃ (P : PointedPrestableFamily (Spec R) n)
        (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
          yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
            (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom ∧
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom))
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor))
    (J : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (hJ : SheafOfModules.isFiniteLocallyFree.{1,1,1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) J)
    (θ : J ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (unique : ∀ E : StackFiniteLocallyFreeModule X, (stackFiniteLocallyFree_toEtale E ≅ L0) →
      Nonempty (E.carrier ≅ L.carrier))
    (γ : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        testPointChartIso hX ⟨Spec R, x⟩ J (gwMarkedSectionCotangentLine P.toBase (P.marking i)))
    (hu : testPointMarkedCompatible hX i g γ) :
    IsMarkedCotangentRepresentationAlong i g L := by
  obtain ⟨B⟩ := exists_representModels hX J hJ
  let F : ∀ y : X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base :=
    fun y => ⟨B.F0 y, B.hF0 y⟩
  let E := stackFiniteLocallyFree_ofTrans (Z := X) F B.tr B.hid B.hcomp
  obtain ⟨a, ha, hs, hb, hn⟩ := chartEval_of_representModels hX L0 J hJ θ B
  obtain ⟨e⟩ := etaleIso_of_chartEval hX E L0 a ha hs hb hn
  obtain ⟨c⟩ := unique E e
  refine isMarkedCotangentRepresentationAlong_of_carrier_iso i g ?_ c
  unfold testPointMarkedCompatible at hu
  have fin (R : CommRingCat.{0}) (P : PointedPrestableFamily (Spec R) n) :
      SheafOfModules.isFiniteLocallyFree (Spec R).ringCatSheaf
        (gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
    have := gwMarkedSectionCotangentLine_isInvertible_ofPointed P i
    exact ⟨inferInstance, inferInstance⟩
  refine verticalCotangentAssembly i g E key (fun R x P e hb hm =>
    normalChartEtaleLiftIso (B.hF0 ⟨Spec R, x⟩) (fin R P)
      (B.e ⟨Spec R, x⟩ ≪≫ γ R x P e hb hm)) ?_
  intro R A f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha
  dsimp only [E]
  rw [stackFiniteLocallyFree_trans_ofTrans, B.htr, Category.assoc, eqToHom_trans_assoc]
  simpa only [eqToHom_refl, Category.id_comp] using
    testPointModel_natural hX t B (γ R y PR eR hbR hmR) (γ A x PA eA hbA hmA)
      (fin R PR) (fin A PA) _ (hu f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha)

end HodgeAtoms
