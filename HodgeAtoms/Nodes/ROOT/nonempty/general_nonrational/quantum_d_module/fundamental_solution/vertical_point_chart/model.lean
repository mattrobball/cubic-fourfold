module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_models.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_comp.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
set_option quotPrecheck false in
local notation "Ω[" p ", " b ", " x "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

variable {X U : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
  (π : StackInGroupoids.Hom U X) (σ : StackInGroupoids.Hom X U)

/-- The comparisons at two test points are intertwined by the transition of the section
differentials of the charts. -/
theorem pointSectionIso_natural {z w : X.toSchPseudofunctor.CoGrothendieck}
    {v v' : U.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj w ⟶ v') (a : v ⟶ v')
    (h : μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ')
    (p : v.base ⟶ z.base) (p' : v'.base ⟶ w.base) (s : z.base ⟶ v.base) (s' : w.base ⟶ v'.base)
    (hs : μ.base = s) (hs' : μ'.base = s')
    (cart : IsTwoCartesian (projectiveBundlePoint v) (S[p]) π (projectiveBundlePoint z))
    (cart' : IsTwoCartesian (projectiveBundlePoint v') (S[p']) π (projectiveBundlePoint w))
    (φ : v.base ⟶ v'.base) (hφ : a.base = φ)
    (hq : φ ≫ p' = p ≫ t.base) (ha : s ≫ φ = t.base ≫ s') :
    (dmPointPullbackIso hX t (stackSectionCotangentModule hX hU π σ)).hom ≫
        (pointSectionIso hX hU π σ μ p s hs cart).hom =
      (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap t.base)
          (schemeStack_isDeligneMumford w.base) (schemeStack_isDeligneMumford z.base))).map
          (pointSectionIso hX hU π σ μ' p' s' hs' cart').hom ≫
        schemeSectionTransition p' s' p s t.base φ hq ha := by
  subst hs hs' hφ
  have hm : (S[t.base]).vcomp (S[μ'.base]) = (S[μ.base]).vcomp (S[a.base]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ha]
  have hc : (S[a.base]).vcomp (S[p']) = (S[p]).vcomp (S[t.base]) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hq]
  obtain ⟨dφ, hdφ, -⟩ := dmRelativeDifferentialOnSquare (D[w.base]) (D[v'.base]) (D[z.base])
    (D[v.base]) (S[p']) (S[p]) (S[a.base]) (S[t.base]) (eqToIso hc)
  have hF := (dmModulePullback_def (S[t.base]) (D[w.base]) (D[z.base])).symm
  exact pointSectionIso_square_of_eq hX hU π σ t μ μ' a h p p' cart cart' hm dφ hdφ hF _ _
    (dmPointPullbackIso_eqToHom hX t _)
    (schemeSectionTransition_hom p' μ'.base p μ.base t.base a.base hq ha hm dφ hdφ)

/-- Points of a family of curves over the charts of a stack, with arrows from the marked
section and arrows over every map of charts. -/
structure pointSectionCharts {n : ℕ} (i : Fin n) (g : X.toSchPseudofunctor ⟶ markedCurveStack n)
    where
  point : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        U.toSchPseudofunctor.obj ⟨op P.total⟩
  mark : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total)
      (hb : e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom)
      (hm : ∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom),
      (Pseudofunctor.CoGrothendieck.map σ).obj ⟨Spec R, x⟩ ⟶ ⟨P.total, point R x P e hb hm⟩
  mark_base : ∀ R x P e hb hm, (mark R x P e hb hm).base = P.marking i
  cart : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) P e hb hm,
      IsTwoCartesian (projectiveBundlePoint ⟨P.total, point R x P e hb hm⟩)
        (schemeStackMap P.toBase) π (projectiveBundlePoint ⟨Spec R, x⟩)
  arrow :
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
      (_hq : φ ≫ P_R.toBase = P_A.toBase ≫ t.base)
      (_ha : P_A.marking i ≫ φ = t.base ≫ P_R.marking i),
      ∃ a : (⟨P_A.total, point A x P_A e_A hbA hmA⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶
          ⟨P_R.total, point R y P_R e_R hbR hmR⟩,
        a.base = φ ∧ mark A x P_A e_A hbA hmA ≫ a =
          (Pseudofunctor.CoGrothendieck.map σ).map t ≫ mark R y P_R e_R hbR hmR

/-- Points of the universal family over the charts give the comparison of section differentials. -/
def pointSectionChartModel_of_charts {n : ℕ} (i : Fin n)
    (g : X.toSchPseudofunctor ⟶ markedCurveStack n) (M : pointSectionCharts π σ i g) :
    pointSectionChartModel hX i g (stackSectionCotangentModule hX hU π σ) where
  comparison R x P e hb hm := pointSectionIso hX hU π σ (z := ⟨Spec R, x⟩)
    (v := ⟨P.total, M.point R x P e hb hm⟩) (M.mark R x P e hb hm) P.toBase (P.marking i)
    (M.mark_base R x P e hb hm) (M.cart R x P e hb hm)
  natural f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha := by
    obtain ⟨a, h1, h2⟩ := M.arrow f x y t ht PA eA hbA hmA PR eR hbR hmR φ hφ hq ha
    exact pointSectionIso_natural hX hU π σ t _ _ a h2 _ _ _ _ _ _ _ _ φ h1 hq ha

end HodgeAtoms.Stack
