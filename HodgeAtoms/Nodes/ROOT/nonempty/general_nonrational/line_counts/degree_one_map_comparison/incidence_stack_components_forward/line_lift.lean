module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_lift_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
import Mathlib.AlgebraicGeometry.Gluing

public section
open CategoryTheory AlgebraicGeometry Limits
namespace HodgeAtoms

attribute [local instance] IncidencePatchData.commRing IncidencePatchData.algebraC

local notation:max "S(" A ")" => Spec (CommRingCat.of A)
local notation:max "L(" A ")" => ProjectiveSpace (Fin 2) S(A)
local notation:max "π(" A ")" => ProjectiveSpace.toBase (Fin 2) S(A)

theorem incidenceLineLift {I : Inc.IdealSheafData} {X : Scheme.{0}} {iP5 : X ⟶ incidenceP5}
    (P Q : IncidencePatchData I)
    (D : LocalLineFamilyData X iP5 P.A P.x P.y P.i P.j P.d)
    (E : LocalLineFamilyData X iP5 Q.A Q.x Q.y Q.i Q.j Q.d)
    {Z : Scheme.{0}}
    (u : Z ⟶ S(P.A)) (v : Z ⟶ S(Q.A)) (huv : u ≫ P.cov = v ≫ Q.cov)
    (r : Z ⟶ L(P.A)) (hr : r ≫ π(P.A) = u) :
    ∃! s : Z ⟶ L(Q.A), s ≫ π(Q.A) = v ∧ s ≫ E.l = r ≫ D.l := by
  classical
  let U := Z.affineOpenCover.openCover
  have loc (a : U.I₀) : ∃ s : U.X a ⟶ L(Q.A),
      s ≫ π(Q.A) = U.f a ≫ v ∧ s ≫ E.l = U.f a ≫ r ≫ D.l := by
    have hcov : (U.f a ≫ u) ≫ P.cov = (U.f a ≫ v) ≫ Q.cov := by
      rw [Category.assoc, huv, Category.assoc]
    have hbase : (U.f a ≫ r) ≫ π(P.A) = U.f a ≫ u := by rw [Category.assoc, hr]
    obtain ⟨s, hs, he⟩ := incidenceLineLiftSpec P Q D E
      (B := Z.affineOpenCover.X a) (U.f a ≫ u) (U.f a ≫ v)
      hcov (U.f a ≫ r) hbase
    exact ⟨s, hs, he.trans (Category.assoc _ _ _)⟩
  choose s hs he using loc
  have compat (a b : U.I₀) :
      pullback.fst (U.f a) (U.f b) ≫ s a = pullback.snd _ _ ≫ s b := by
    apply line_cancel E.a E.b Q.i Q.j E.hai E.haj E.hbi E.hbj E.l E.hl
    · rw [Category.assoc, hs, Category.assoc, hs, pullback.condition_assoc]
    · rw [Category.assoc, he, Category.assoc, he, pullback.condition_assoc]
  have hb : U.glueMorphisms s compat ≫ π(Q.A) = v := by
    apply U.hom_ext
    intro a
    rw [← Category.assoc, U.ι_glueMorphisms, hs]
  have hl : U.glueMorphisms s compat ≫ E.l = r ≫ D.l := by
    apply U.hom_ext
    intro a
    rw [← Category.assoc, U.ι_glueMorphisms, he]
  refine ⟨_, ⟨hb, hl⟩, fun y h => ?_⟩
  exact line_cancel E.a E.b Q.i Q.j E.hai E.haj E.hbi E.hbj E.l E.hl y _
    (h.1.trans hb.symm) (h.2.trans hl.symm)

end HodgeAtoms
