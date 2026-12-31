module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.scheme_section_cotangent_is_invertible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Kaehler.Basic
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.stack_transitions
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

/-- Descend the marked cotangent lines and their pullback comparisons from schematic charts. -/
@[blueprint "HodgeAtoms.Stack.prestableMarkedCotangentChartDescent"]
theorem prestableMarkedCotangentChartDescent : ∃ L : StackFiniteLocallyFreeModule Curves,
    (∀ x, ∀ t : x.base, FiniteLocallyFreeSheaf.rank (L.pullback x) t = 1) ∧
      (∃ α : ∀ (x : (markedCurveStack.{u} n).CoGrothendieck)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom →
          (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom) →
          ((L.pullback x).obj ≅ gwMarkedSectionCotangentLine.{u} P.toBase (P.marking i)),
        ∀ (x y : (markedCurveStack.{u} n).CoGrothendieck) (t : x ⟶ y)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
          (heBase : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
          (heMark : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom)
          (Q : PointedPrestableFamily y.base n)
          (e' : (familyOf y.fiber).space.left.obj ≅ yoneda.obj Q.total)
          (he'Base : e'.hom ≫ yoneda.map Q.toBase = (familyOf y.fiber).space.hom.hom)
          (he'Mark : ∀ j, yoneda.map (Q.marking j) ≫ e'.inv = ((familyOf y.fiber).marking j).hom)
          (φ : P.total ⟶ Q.total),
          e.hom ≫ yoneda.map φ =
            (familyHom t.fiber).left.hom ≫
              pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫
              e'.hom →
          ∀ (hπ : φ ≫ Q.toBase = P.toBase ≫ t.base)
            (hσ : P.marking i ≫ φ = t.base ≫ Q.marking i),
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans L t).hom.hom ≫ (α x P e heBase heMark).hom =
            (Scheme.Modules.pullback t.base).map (α y Q e' he'Base he'Mark).hom ≫
              schemeSectionCotangentPullback Q.toBase (Q.marking i) P.toBase (P.marking i)
                t.base φ t.base hπ hσ) := by
  classical
  let L (x : (markedCurveStack.{u} n).CoGrothendieck) :=
    (markedCotangentChartLines (familyOf x.fiber) i).some
  obtain ⟨τ, hτ, hi, hc⟩ := markedCotangentStackTransitions L
  let obj (x : (markedCurveStack.{u} n).CoGrothendieck) :=
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (L x).M
  let tr {x y : (markedCurveStack.{u} n).CoGrothendieck} (t : x ⟶ y) :
      (FiniteLocallyFreeSheaf.pullback t.base).obj (obj y) ≅ obj x :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (obj y)) ≪≫ τ t)
  have tid (x : (markedCurveStack.{u} n).CoGrothendieck) :
      tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x) := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [tr, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
      eqToIso.hom, hi, Iso.app_hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
    rfl
  have tcomp {x y z : (markedCurveStack.{u} n).CoGrothendieck} (s : x ⟶ y) (t : y ⟶ z) :
      tr (s ≫ t) =
        ((FiniteLocallyFreeSheaf.pullbackComp s.base t.base).symm.app (obj z) ≪≫
          (FiniteLocallyFreeSheaf.pullback s.base).mapIso (tr t)) ≪≫ tr s := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [tr, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom, eqToIso.hom,
      Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Functor.map_comp, eqToHom_map, hc]
    rfl
  refine ⟨stackFiniteLocallyFree_ofTrans (Z := Curves) obj tr tid tcomp,
    fun x t => InvertibleSheaf.rank_toFiniteLocallyFree_apply (L x).M t, ?_⟩
  let A (x : (markedCurveStack.{u} n).CoGrothendieck)
      (P : PointedPrestableFamily x.base n)
      (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
      (h : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
      (k : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom) :
      MarkedCotangentChart (familyOf x.fiber) :=
    ⟨x.base, 𝟙 _, P, e.inv, by
      have hIso : IsIso (yoneda.map (𝟙 x.base)) := by rw [yoneda.map_id]; infer_instance
      exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ inferInstance hIso ⟨by erw [yoneda.map_id, Category.comp_id, ← h, Iso.inv_hom_id_assoc]⟩,
      fun j => by erw [yoneda.map_id, Category.id_comp, k]⟩
  refine ⟨fun x P e h k => (Scheme.Modules.pullbackId x.base).symm.app (L x).M.obj ≪≫
    (L x).α (A x P e h k), ?_⟩
  intro x y t P e h k Q e' h' k' φ hφ hb hm
  let c := (familyHom t.fiber).left.hom ≫
    pullback.fst (familyOf y.fiber).space.hom.hom (yoneda.map t.base)
  have H : IsPullback (e.inv ≫ c) (yoneda.map P.toBase) (familyOf y.fiber).space.hom.hom
      (yoneda.map t.base) := by
    have H := (A x P e h k).cart.paste_horiz (markedFamilyBaseMap_cartesian t).1
    change IsPullback _ _ _ (yoneda.map (𝟙 x.base) ≫ yoneda.map t.base) at H
    erw [yoneda.map_id, Category.id_comp] at H
    exact H
  have K (j) : yoneda.map (P.marking j) ≫ e.inv ≫ c =
      yoneda.map t.base ≫ ((familyOf y.fiber).marking j).hom := by
    rw [← Category.assoc, k]
    exact (markedFamilyBaseMap_cartesian t).2 j
  let C : MarkedCotangentChart (familyOf y.fiber) := ⟨x.base, t.base, P, e.inv ≫ c, H, K⟩
  have he : yoneda.map φ ≫ e'.inv = e.inv ≫ c := by
    apply (cancel_epi e.hom).mp
    erw [← Category.assoc, hφ, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  have ht := hτ t (A x P e h k) t.base (Category.id_comp _) _ rfl H K
  have hj := (L y).natural C (A y Q e' h' k') t.base (Category.comp_id _) φ he hb hm
  have ht' : (Scheme.Modules.pullback (𝟙 x.base)).map (τ t).hom ≫
      ((L x).α (A x P e h k)).hom =
      (Scheme.Modules.pullbackId x.base).hom.app _ ≫ ((L y).α C).hom := by
    refine ht.trans ?_
    exact congrArg (· ≫ ((L y).α C).hom)
      (Stacks.Modules.pullbackComp_id_left_hom_app t.base (L y).M.obj)
  have hj' := (congrArg (· ≫ ((L y).α C).hom)
    (Scheme.Modules.pullbackComp_id_hom t.base (L y).M.obj)).symm.trans hj
  rw [stackFiniteLocallyFree_trans_ofTrans]
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (obj y)).symm ≫
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (obj y)) ≫ (τ t).hom) ≫
      (Scheme.Modules.pullbackId x.base).inv.app (L x).M.obj ≫ ((L x).α (A x P e h k)).hom =
    (Scheme.Modules.pullback t.base).map
      ((Scheme.Modules.pullbackId y.base).inv.app (L y).M.obj ≫ ((L y).α (A y Q e' h' k')).hom) ≫
        schemeSectionCotangentPullback Q.toBase (Q.marking i) P.toBase (P.marking i)
          t.base φ t.base hb hm
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
  have hn : (τ t).hom ≫ (Scheme.Modules.pullbackId x.base).inv.app (L x).M.obj =
      (Scheme.Modules.pullbackId x.base).inv.app _ ≫
        (Scheme.Modules.pullback (𝟙 x.base)).map (τ t).hom :=
    (Scheme.Modules.pullbackId x.base).inv.naturality (τ t).hom
  erw [← Category.assoc (τ t).hom, hn, Category.assoc, ht', Iso.inv_hom_id_app_assoc,
    Category.assoc, ← hj', ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    (Scheme.Modules.pullback t.base).map_id, Category.id_comp]

end HodgeAtoms.Stack
