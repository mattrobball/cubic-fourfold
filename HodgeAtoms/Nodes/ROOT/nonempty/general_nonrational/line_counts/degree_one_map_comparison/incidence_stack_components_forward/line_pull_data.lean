module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.point_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
import Mathlib.Data.Fin.VecNotation

public section
open CategoryTheory AlgebraicGeometry Limits Opposite
namespace HodgeAtoms
open Stack
attribute [local instance] IncidencePatchData.commRing IncidencePatchData.algebraC
local notation:max "S(" A ")" => Spec (CommRingCat.of A)
local notation:max "B(" A ")" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
local notation:max "π(" A ")" => ProjectiveSpace.toBase (Fin 2) S(A)
local notation "pr₀" => pullback.fst incidenceToBaseP5 incidenceToBaseP5
local notation "pr₁" => pullback.snd incidenceToBaseP5 incidenceToBaseP5

theorem incidenceLinePullData (V : SmoothProjectiveComplexVariety)
    (iP5 : V.scheme ⟶ incidenceP5) {I : Inc.IdealSheafData}
    (P : IncidencePatchData I)
    (D : LocalLineFamilyData V.scheme iP5 P.A P.x P.y P.i P.j P.d)
    (hb : D.lV ≫ V.structureMap = π(P.A) ≫ B(P.A).hom)
    {T : Over S(ℂ)} (a : T ⟶ B(P.A)) :
    let x := p1LineMarkedMap V D.lV hb (P.x P.j) (P.y P.i) (P.y P.j) P.d P.hd
    let z := (markedMapPull V.structureMap 2 a).obj x
    ∃ t : z.of.obj.curve.total ⟶ ProjectiveSpace (Fin 2) S(P.A),
      IsPullback t z.of.obj.curve.toBase π(P.A) a.left ∧
      z.of.obj.map ≫ pullback.fst V.structureMap T.hom ≫ iP5 = t ≫ D.l ∧
      z.of.obj.curve.marking 0 ≫ t ≫ D.l = a.left ≫ P.cov ≫ I.subschemeι ≫ openImmP5 ≫ pr₀ ∧
      z.of.obj.curve.marking 1 ≫ t ≫ D.l = a.left ≫ P.cov ≫ I.subschemeι ≫ openImmP5 ≫ pr₁ := by
  intro x z
  let ec := congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
    (p1LineMarkedMap_curve V D.lV hb (P.x P.j) (P.y P.i) (P.y P.j) P.d P.hd)
  let et := p1TwoMarkedFamily_total (P.x P.j) (P.y P.i) (P.y P.j) P.d P.hd
  have castBase {X Y Z : Scheme.{0}} (e : X = Y) (f : Y ⟶ Z) :
      eqToHom e ≫ f = e.symm ▸ f := by cases e; simp
  have castMark {X Y Z : Scheme.{0}} (e : X = Y) (f : Z ⟶ Y) :
      (e.symm ▸ f : Z ⟶ X) ≫ eqToHom e = f := by cases e; simp
  let r : z.of.obj.curve.total ⟶ x.of.obj.curve.total :=
    eqToHom (congrArg (fun W : MarkedMapObject V.structureMap T.hom 2 =>
      W.of.obj.curve.total) (show z = (markedMapPull V.structureMap 2 a).obj x from rfl)) ≫
      pullback.fst x.of.obj.curve.toBase a.left
  obtain ⟨hr, hm⟩ := markedMapPull_isPullback_fst V.structureMap 2 a x z rfl
  change IsPullback r _ _ _ at hr
  change ∀ i, z.of.obj.curve.marking i ≫ r = a.left ≫ x.of.obj.curve.marking i at hm
  refine ⟨r ≫ eqToHom ec ≫ eqToHom et, ?_, ?_, ?_, ?_⟩
  · have h : IsPullback (eqToHom ec ≫ eqToHom et) x.of.obj.curve.toBase π(P.A)
        (𝟙 S(P.A)) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id, Category.assoc, castBase et,
        ← p1TwoMarkedFamily_toBase, p1LineMarkedMap_toBase]
    exact (congrArg (fun u : T.left ⟶ S(P.A) =>
      IsPullback (r ≫ eqToHom ec ≫ eqToHom et) z.of.obj.curve.toBase π(P.A) u)
      (Category.comp_id a.left)).mp (hr.paste_horiz h)
  · have hmap := HilbertGraph.markedMapPull_map_fst (sY := V.structureMap) (n := 2) a x
    have ex : x.of.obj.map ≫ pullback.fst V.structureMap B(P.A).hom =
        eqToHom ec ≫ eqToHom et ≫ D.lV :=
      p1LineMarkedMap_map_fst V D.lV hb (P.x P.j) (P.y P.i) (P.y P.j) P.d P.hd
    have er : r = pullback.fst x.of.obj.curve.toBase a.left := Category.id_comp _
    have proj : z.of.obj.map ≫ pullback.fst V.structureMap T.hom =
        r ≫ x.of.obj.map ≫ pullback.fst V.structureMap B(P.A).hom :=
      hmap.trans (congrArg (fun u : z.of.obj.curve.total ⟶ x.of.obj.curve.total =>
        u ≫ x.of.obj.map ≫ pullback.fst V.structureMap B(P.A).hom) er.symm)
    rw [← Category.assoc, proj, ex, Category.assoc r, Category.assoc (eqToHom ec),
      Category.assoc (eqToHom et), D.hlV_iP5, Category.assoc r, Category.assoc (eqToHom ec)]
  · have he : (fun k => (![1, P.x P.j] : Fin 2 → P.A) 0 * algebraMap P.A P.A (D.a k) +
        (![1, P.x P.j] : Fin 2 → P.A) 1 * algebraMap P.A P.A (D.b k)) = P.x := by
      funext k
      change 1 * D.a k + P.x P.j * D.b k = P.x k
      rw [one_mul]
      exact (D.x_rel k).symm
    have hw := Eq.mpr (congrArg (fun z : Fin 6 → P.A => Ideal.span (Set.range z) = ⊤) he) P.hx
    have aux (hv : Ideal.span (Set.range (![1, P.x P.j] : Fin 2 → P.A)) = ⊤) :=
      (D.hl P.A ![1, P.x P.j] hv hw).trans
        (projectiveCoordinatePoint_congr (R := ℂ) _ _ hw P.hx he)
    rw [Category.assoc r, ← Category.assoc _ r, hm, Category.assoc a.left, Category.assoc (eqToHom ec),
      ← Category.assoc _ (eqToHom ec), p1LineMarkedMap_marking_zero,
      ← Category.assoc _ (eqToHom et), p1TwoMarkedFamily_marking_zero, castMark,
      P.hfst]
    exact congrArg (a.left ≫ ·) (aux _)
  · have he : (fun k => (![P.y P.i, P.y P.j] : Fin 2 → P.A) 0 * algebraMap P.A P.A (D.a k) +
        (![P.y P.i, P.y P.j] : Fin 2 → P.A) 1 * algebraMap P.A P.A (D.b k)) = P.y := by
      funext k
      exact (D.y_rel k).symm
    have hw := Eq.mpr (congrArg (fun z : Fin 6 → P.A => Ideal.span (Set.range z) = ⊤) he) P.hy
    have aux (hv : Ideal.span (Set.range (![P.y P.i, P.y P.j] : Fin 2 → P.A)) = ⊤) :=
      (D.hl P.A ![P.y P.i, P.y P.j] hv hw).trans
        (projectiveCoordinatePoint_congr (R := ℂ) _ _ hw P.hy he)
    rw [Category.assoc r, ← Category.assoc _ r, hm, Category.assoc a.left, Category.assoc (eqToHom ec),
      ← Category.assoc _ (eqToHom ec), p1LineMarkedMap_marking_one,
      ← Category.assoc _ (eqToHom et), p1TwoMarkedFamily_marking_one, castMark,
      P.hsnd]
    exact congrArg (a.left ≫ ·) (aux _)

end HodgeAtoms
