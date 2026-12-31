module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a covering presieve of the scheme-object étale site pulled back to a chart object, the
induced chart maps of all arrows of the pulled sieve form an fppf covering of the chart scheme
of the covered object. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.cover_fppf"]
theorem chartRealization_cover_fppf (X : AlgSpace.{u})
    (A' B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (k : B' ⟶ A') (R : Presieve A')
    (hR : R ∈ (Precoverage.comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => A.object))
      (etalePrecoverage (ofAlgSpace X).toSchPseudofunctor)).coverings A') :
    Sieve.ofArrows
      (fun p : (Sieve.pullback k (Sieve.generate R)).arrows.category => p.obj.left.U)
      (fun p => AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom)) ∈
      Scheme.fppfTopology B'.U := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let F := inducedFunctor (fun A : SchemeChartEtaleObjectData S => A.object)
  let ob : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object) → AlgebraicSpaceEtaleObject S :=
    fun A => SchemeChartEtaleObjectData.object A
  let mkC : ∀ (P : AlgebraicSpaceEtaleObject S) (U : Scheme.{u}), (P.V.obj ≅ yoneda.obj U) →
      InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object) :=
    fun P U e => (⟨P, U, ObjectProperty.isoMk _ e⟩ : SchemeChartEtaleObjectData S)
  let chartIso : ∀ C : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object),
      (SchemeChartEtaleObjectData.object C).V.obj ≅ yoneda.obj C.U :=
    fun C => (ObjectProperty.ι _).mapIso (SchemeChartEtaleObjectData.chart C)
  have hMapYoneda : ∀ (C D : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object)) (κ : C ⟶ D),
      yoneda.map (AlgSpace.ofScheme.preimage (C.chart.inv ≫ κ.hom.φ ≫ D.chart.hom)) =
        (chartIso C).inv ≫ (EtaleSiteHom.φ κ.hom).hom ≫ (chartIso D).hom := by
    intro C D κ
    rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  obtain ⟨Q, g', hQ, hg', hmem, hsurj⟩ := etaleSite_pullback_refineBySchemes S
    (F.map k) _ hR
  let w : ((ob B').V).obj.obj (op B'.U) := (chartIso B').inv.app (op B'.U) (𝟙 B'.U)
  have hcover := etaleSchemeFamily_localLifting (fun i => (Q i).V)
    (fun i => EtaleSiteHom.φ (g' i)) hQ hg' hsurj B'.U w
  refine Scheme.fppfTopology.superset_covering (iSup_le fun i => ?_) hcover
  obtain ⟨Y, h', r, hr, e⟩ := hmem i
  cases hr with | of hu =>
    let C : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object) :=
      mkC (Q i) (Q i).V.obj.reprX (Q i).V.obj.reprW.symm
    let cover := (Sieve.pullback k (Sieve.generate R)).arrows
    let p := cover.categoryMk (InducedCategory.homMk (g' i) : C ⟶ B')
      ⟨_, InducedCategory.homMk h', _, hu, InducedCategory.hom_ext e⟩
    intro V t ht
    obtain ⟨s, hs⟩ := ht
    let a : V ⟶ C.U := (chartIso C).hom.app (op V) s
    have ha : t = a ≫ AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom) := by
      have hp : p.obj.hom.hom = g' i := rfl
      have hsection : (yoneda.map (AlgSpace.ofScheme.preimage
          (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom))).app (op V) a =
          (yoneda.obj B'.U).map t.op (𝟙 B'.U) := by
        rw [hMapYoneda, hp]
        change (chartIso B').hom.app (op V)
          ((EtaleSiteHom.φ (g' i)).hom.app (op V)
            ((chartIso C).inv.app (op V) ((chartIso C).hom.app (op V) s))) =
          (yoneda.obj B'.U).map t.op (𝟙 B'.U)
        have hC : (chartIso C).inv.app (op V) ((chartIso C).hom.app (op V) s) = s :=
          congrArg (fun φ => φ.app (op V) s) (chartIso C).hom_inv_id
        have hopp : (chartIso B').hom.app (op B'.U) w = (𝟙 B'.U) :=
          congrArg (fun φ => φ.app (op B'.U) (𝟙 B'.U)) (chartIso B').inv_hom_id
        rw [hC, hs, show (chartIso B').hom.app (op V)
            (((F.obj B').V).obj.map t.op w) =
            (yoneda.obj B'.U).map t.op ((chartIso B').hom.app (op B'.U) w) from
          NatTrans.naturality_apply (chartIso B').hom t.op w, hopp]
      rw [yoneda_map_app, yoneda_obj_map] at hsection
      simpa using hsection.symm
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨p, a, ha⟩

end HodgeAtoms.Stack
