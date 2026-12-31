module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.marked_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map

public section
open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

attribute [local instance] IncidencePatchData.commRing IncidencePatchData.algebraC
local notation:max "S(" A ")" => Spec (CommRingCat.of A)
local notation:max "L(" A ")" => ProjectiveSpace (Fin 2) S(A)
local notation:max "π(" A ")" => ProjectiveSpace.toBase (Fin 2) S(A)

variable {I : Inc.IdealSheafData} {X : Scheme.{0}} {iP5 : X ⟶ incidenceP5}
    {T : Scheme.{0}} {s : T ⟶ S(ℂ)} {sX : X ⟶ S(ℂ)}

theorem incidenceLineCartesianComparison
    (P Q : IncidencePatchData I)
    (D : LocalLineFamilyData X iP5 P.A P.x P.y P.i P.j P.d)
    (E : LocalLineFamilyData X iP5 Q.A Q.x Q.y Q.i Q.j Q.d)
    (u : T ⟶ S(P.A)) (v : T ⟶ S(Q.A)) (huv : u ≫ P.cov = v ≫ Q.cov)
    {C B : Scheme.{0}} (p : C ⟶ T) (q : B ⟶ T)
    (r : C ⟶ L(P.A)) (t : B ⟶ L(Q.A))
    (hr : IsPullback r p π(P.A) u) (ht : IsPullback t q π(Q.A) v) :
    ∃! f : C ⟶ B, f ≫ q = p ∧ f ≫ t ≫ E.l = r ≫ D.l := by
  obtain ⟨a, ⟨ha, he⟩, uniq⟩ := incidenceLineLift P Q D E (p ≫ u) (p ≫ v)
    (by rw [Category.assoc, huv, Category.assoc]) r hr.w
  refine ⟨ht.lift a p ha, ⟨ht.lift_snd _ _ _, ?_⟩, fun b hb => ?_⟩
  · rw [← Category.assoc, ht.lift_fst, he]
  · apply ht.hom_ext
    · rw [ht.lift_fst]
      apply uniq
      constructor
      · rw [Category.assoc, ht.w, ← Category.assoc, hb.1]
      · rw [Category.assoc, hb.2]
    · rw [ht.lift_snd, hb.1]

theorem incidenceLineCartesianCancel
    (P : IncidencePatchData I)
    (D : LocalLineFamilyData X iP5 P.A P.x P.y P.i P.j P.d)
    (u : T ⟶ S(P.A)) {C Z : Scheme.{0}} (p : C ⟶ T) (r : C ⟶ L(P.A))
    (hr : IsPullback r p π(P.A) u)
    (a b : Z ⟶ C) (h : a ≫ p = b ≫ p) (he : a ≫ r ≫ D.l = b ≫ r ≫ D.l) :
    a = b := by
  refine hr.hom_ext (line_cancel D.a D.b P.i P.j D.hai D.haj D.hbi D.hbj D.l D.hl _ _ ?_ ?_) h
  · rw [Category.assoc, hr.w, ← Category.assoc, h, Category.assoc, Category.assoc, hr.w]
  · rw [Category.assoc, Category.assoc, he]

theorem incidenceLineMarkedComparison [Mono iP5]
    (P Q : IncidencePatchData I)
    (D : LocalLineFamilyData X iP5 P.A P.x P.y P.i P.j P.d)
    (E : LocalLineFamilyData X iP5 Q.A Q.x Q.y Q.i Q.j Q.d)
    (u : T ⟶ S(P.A)) (v : T ⟶ S(Q.A)) (huv : u ≫ P.cov = v ≫ Q.cov)
    (x y : MarkedMapObject sX s 2)
    (r : x.of.obj.curve.total ⟶ L(P.A)) (t : y.of.obj.curve.total ⟶ L(Q.A))
    (hr : IsPullback r x.of.obj.curve.toBase π(P.A) u)
    (ht : IsPullback t y.of.obj.curve.toBase π(Q.A) v)
    (hx : x.of.obj.map ≫ pullback.fst sX s ≫ iP5 = r ≫ D.l)
    (hy : y.of.obj.map ≫ pullback.fst sX s ≫ iP5 = t ≫ E.l)
    (hm : ∀ i, x.of.obj.curve.marking i ≫ r ≫ D.l =
      y.of.obj.curve.marking i ≫ t ≫ E.l) :
    Nonempty (x ≅ y) ∧ Subsingleton (x ⟶ y) := by
  obtain ⟨f, ⟨fp, fl⟩, -⟩ := incidenceLineCartesianComparison P Q D E u v huv _ _ r t hr ht
  obtain ⟨g, ⟨gp, gl⟩, -⟩ := incidenceLineCartesianComparison Q P E D v u huv.symm _ _ t r ht hr
  have fg : f ≫ g = 𝟙 _ := by
    apply incidenceLineCartesianCancel P D u _ r hr
    · rw [Category.assoc, gp, fp, Category.id_comp]
    · rw [Category.assoc, gl, fl, Category.id_comp]
  have gf : g ≫ f = 𝟙 _ := by
    apply incidenceLineCartesianCancel Q E v _ t ht
    · rw [Category.assoc, fp, gp, Category.id_comp]
    · rw [Category.assoc, fl, gl, Category.id_comp]
  have marks (i : Fin 2) : x.of.obj.curve.marking i ≫ f = y.of.obj.curve.marking i := by
    apply incidenceLineCartesianCancel Q E v _ t ht
    · rw [Category.assoc, fp, x.of.obj.curve.marking_comp_toBase,
        y.of.obj.curve.marking_comp_toBase]
    · rw [Category.assoc, fl, hm]
  have hf : f ≫ y.of.obj.map ≫ pullback.fst sX s = x.of.obj.map ≫ pullback.fst sX s := by
    apply (cancel_mono iP5).mp
    simp only [Category.assoc, hy, hx, fl]
  obtain ⟨e, -⟩ := markedMapIso_of_totalIso x y ⟨f, g, fg, gf⟩ fp marks hf
  refine ⟨⟨e⟩, ⟨fun a b => ?_⟩⟩
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.Hom.ext
  apply PointedPrestableFamily.Hom.ext
  apply incidenceLineCartesianCancel Q E v _ t ht
  · exact a.iso.hom.hom.curve.hom_comp_toBase.trans b.iso.hom.hom.curve.hom_comp_toBase.symm
  · rw [← hy, ← Category.assoc, a.iso.hom.hom.hom_comp_map,
      ← Category.assoc b.iso.hom.hom.curve.hom, b.iso.hom.hom.hom_comp_map]

end HodgeAtoms
