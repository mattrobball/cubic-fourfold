module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_chart_overlap_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp

public section

open CategoryTheory AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

open etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor effectiveDescent)

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

local notation "Comp[" f ", " A ", " B ", " r ", " h "]" =>
  Exists.choose (ExistsUnique.exists (chart_comparison_gluing f A B r h))

/-- Effective descent applied to the local determinant lines and their normalized
transitions, for a morphism equipped with the étale lci chart refinement-cover property.
The overlap morphisms feeding the descent datum are the unique family of
`nodalChart_overlap_morphisms`, so no choice enters. -/
noncomputable def schemeNodalDualizingDescentOfCover {S C : Scheme.{u}} (f : C ⟶ S)
    (hcov : ∀ {Y : Scheme.{u}} (q : Y ⟶ C) [Etale q] (y : Y),
      ∃ (A : LCICurveChart f) (g : A.W ⟶ Y), g ≫ q = A.e ∧ y ∈ Set.range g) :
    Σ L : TauCeti.AlgebraicGeometry.InvertibleSheaf C,
      { φ : ∀ A : LCICurveChart f, (Scheme.Modules.pullback A.e).obj L.obj ≅ Line[A] //
        ∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
          (Scheme.Modules.pullback r).mapIso (φ A) ≪≫ Comp[f, A, B, r, hr] =
            (Scheme.Modules.pullbackComp r A.e).app L.obj ≪≫
              (Scheme.Modules.pullbackCongr hr).app L.obj ≪≫ φ B } := by
  let F := invertibleSheafPseudofunctor.{u}
  let e (A : LCICurveChart f) := A.e
  let M (A : LCICurveChart f) : F.obj (.mk (op A.W)) :=
    have := A.smooth
    ⟨Line[A], localDeterminantLine_invertible A.p A.i A.d A.regular A.positive A.conormalRank⟩
  let θ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
      (F.map r.op.toLoc).toFunctor.obj (M A) ≅ M B :=
    ObjectProperty.isoMk (P := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B.W)
      (Comp[f, A, B, r, hr] : (Scheme.Modules.pullback r).obj (Line[A]) ≅ Line[B])
  have hCover : Sieve.ofArrows (fun A : LCICurveChart f => A.W) e ∈
      Scheme.etaleTopology C := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun A => A.etale⟩
    intro x
    obtain ⟨A, g, hg, y, hy⟩ := hcov (𝟙 C) x
    refine ⟨A, y, ?_⟩
    change A.e y = x
    rw [← hg]
    simpa using hy
  have hcoc : ∀ (A B D : LCICurveChart f)
      (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
      (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e),
      θ A D (s ≫ r) (by rw [Category.assoc, hr, hs]) =
        (Cat.Hom.toNatIso (F.mapComp r.op.toLoc s.op.toLoc)).app (M A) ≪≫
          (F.map s.op.toLoc).toFunctor.mapIso (θ A B r hr) ≪≫ θ B D s hs := by
    intro A B D r s _ _ hr hs
    apply Iso.ext
    apply ObjectProperty.hom_ext
    have h := (chart_comparison_gluing f A D (s ≫ r)
      (by rw [Category.assoc, hr, hs])).unique
      (chart_comparison_gluing f A D (s ≫ r)
        (by rw [Category.assoc, hr, hs])).exists.choose_spec
      (normalizedLCIChartComparison_comp r s hr hs
        Comp[f, A, B, r, hr] Comp[f, B, D, s, hs]
        (chart_comparison_gluing f A B r hr).exists.choose_spec
        (chart_comparison_gluing f B D s hs).exists.choose_spec)
    exact congrArg Iso.hom h
  have overlap := (nodalChart_overlap_morphisms f hcov M θ hcoc).exists
  let D : F.DescentData e :=
    { obj := M
      hom := overlap.choose
      pullHom_hom := overlap.choose_spec.1
      hom_self := overlap.choose_spec.2.1
      hom_comp := overlap.choose_spec.2.2.1 }
  let T := F.toDescentData e
  letI : T.IsEquivalence :=
    (Pseudofunctor.isStackFor_ofArrows_iff F e).mp (effectiveDescent e hCover)
  let L := T.objPreimage D
  let a := T.objObjPreimageIso D
  let φ (A : LCICurveChart f) : (Scheme.Modules.pullback A.e).obj L.obj ≅ Line[A] :=
    { hom := (a.hom.hom A).hom
      inv := (a.inv.hom A).hom
      hom_inv_id := congrArg (fun m : T.obj L ⟶ T.obj L => (Pseudofunctor.DescentData.Hom.hom m A).hom) a.hom_inv_id
      inv_hom_id := congrArg (fun m : D ⟶ D => (Pseudofunctor.DescentData.Hom.hom m A).hom) a.inv_hom_id }
  refine ⟨L, φ, ?_⟩
  intro A B r _ hr
  have hnorm : D.hom B.e r (𝟙 B.W) hr (Category.id_comp B.e) =
      (θ A B r hr).hom ≫ (F.mapId (.mk (op B.W))).inv.toNatTrans.app (M B) :=
    overlap.choose_spec.2.2.2 A B r hr
  have hcomm := a.hom.comm B.e r (𝟙 B.W) hr (Category.id_comp B.e)
  rw [hnorm] at hcomm
  have hComp {X Y Z : Scheme.{u}} (r : X ⟶ Y) (e : Y ⟶ Z) (q : X ⟶ Z)
      (h : r ≫ e = q) (N : F.obj (.mk (op Z))) :
      ((F.mapComp' e.op.toLoc r.op.toLoc q.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app N).hom =
        (Scheme.Modules.pullbackComp r e).hom.app N.obj ≫
          (Scheme.Modules.pullbackCongr h).hom.app N.obj := by
    subst q
    have hMap : F.mapComp' e.op.toLoc r.op.toLoc (r ≫ e).op.toLoc rfl =
        F.mapComp e.op.toLoc r.op.toLoc :=
      Pseudofunctor.mapComp'_eq_mapComp F e.op.toLoc r.op.toLoc
    rw [hMap]
    change (Scheme.Modules.pullbackComp r e).hom.app N.obj = _
    change _ = _ ≫ 𝟙 _
    exact (Category.comp_id _).symm
  have hPull : (T.obj L).hom B.e r (𝟙 B.W) hr (Category.id_comp B.e) = _ :=
    Pseudofunctor.DescentData.ofObj_hom (F := F) (f := e) L B.W B.e A B r (𝟙 B.W)
      hr (Category.id_comp B.e)
  rw [hPull] at hcomm
  have hId :
      (F.mapComp' B.e.op.toLoc (𝟙 B.W).op.toLoc B.e.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.id_comp])).hom.toNatTrans.app L =
        (F.mapId (.mk (op B.W))).inv.toNatTrans.app
          ((F.map B.e.op.toLoc).toFunctor.obj L) :=
    Pseudofunctor.mapComp'_comp_id_hom_app F B.e.op.toLoc L
  rw [hId] at hcomm
  have h := congrArg (fun m : (F.map r.op.toLoc).toFunctor.obj ((T.obj L).obj A) ⟶
    (F.map (𝟙 B.W).op.toLoc).toFunctor.obj (M B) => m.hom) hcomm
  change
    (Scheme.Modules.pullback r).map (φ A).hom ≫ (Comp[f, A, B, r, hr]).hom ≫
        (Scheme.Modules.pullbackId B.W).inv.app (Line[B]) =
      (((F.mapComp' A.e.op.toLoc r.op.toLoc B.e.op.toLoc
          (by rw [← hr]; rfl)).inv.toNatTrans.app L).hom ≫
        (Scheme.Modules.pullbackId B.W).inv.app ((Scheme.Modules.pullback B.e).obj L.obj)) ≫
          (Scheme.Modules.pullback (𝟙 B.W)).map (φ B).hom at h
  rw [hComp r A.e B.e hr L] at h
  let κ := (Scheme.Modules.pullbackComp r A.e).hom.app L.obj ≫
    (Scheme.Modules.pullbackCongr hr).hom.app L.obj
  let j := (Scheme.Modules.pullbackId B.W).inv.app ((Scheme.Modules.pullback B.e).obj L.obj)
  let k := (Scheme.Modules.pullbackId B.W).inv.app (Line[B])
  let m := (Scheme.Modules.pullback (𝟙 B.W)).map (φ B).hom
  have hNatural : j ≫ m = (φ B).hom ≫ k :=
    ((Scheme.Modules.pullbackId B.W).inv.naturality (φ B).hom).symm
  apply Iso.ext
  apply (cancel_mono k).mp
  exact (Category.assoc _ _ k).trans
    (h.trans ((Category.assoc κ j m).trans
      ((congrArg (fun x => κ ≫ x) hNatural).trans
        (Category.assoc κ (φ B).hom k).symm)))

end HodgeAtoms
