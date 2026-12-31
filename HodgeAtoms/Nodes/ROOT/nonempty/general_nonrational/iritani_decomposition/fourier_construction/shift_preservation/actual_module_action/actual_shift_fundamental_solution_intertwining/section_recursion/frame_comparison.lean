module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
namespace HodgeAtoms
variable {A B C D Z : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
  {M M' : B.Modules} {N N' : C.Modules}

/-- Evaluating the change from an iterated pullback to a single pullback
gives the corresponding comparison at the point. -/
theorem pointedFrameValue_pullbackComp (u : D ⟶ A) {b : D ⟶ B} (hb : u ≫ x = b)
    (f : B ⟶ Z) (L : Z.Modules) {c : D ⟶ Z} (hc : u ≫ x ≫ f = c) (h : b ≫ f = c) :
    pointedFrameValue ((pullbackComp x f).app L) u hb hc =
      (pullbackComp b f ≪≫ pullbackCongr h).app L := by
  apply Iso.ext
  apply (cancel_epi ((pullbackComp u x ≪≫ pullbackCongr hb).app ((pullback f).obj L)).hom).mp
  rw [pointedFrameValue_hom]
  have H := Stack.pullbackComp_assoc_of_eq (rfl : x ≫ f = x ≫ f) hb hc h L
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at H
  exact H

/-- A square of two frames with vertical arrows pulled from their respective
bases induces the corresponding square at every point. -/
theorem pointedFrameValue_square (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C}
    (hb : u ≫ x = b) (hc : u ≫ y = c)
    (e : (pullback x).obj M ≅ (pullback y).obj N)
    (g : (pullback x).obj M' ≅ (pullback y).obj N')
    (i : M ⟶ M') (j : N ⟶ N')
    (h : (pullback x).map i ≫ g.hom = e.hom ≫ (pullback y).map j) :
    (pullback b).map i ≫ (pointedFrameValue g u hb hc).hom =
      (pointedFrameValue e u hb hc).hom ≫ (pullback c).map j := by
  let l := pullbackComp u x ≪≫ pullbackCongr hb
  let r := pullbackComp u y ≪≫ pullbackCongr hc
  apply (cancel_epi (l.app M).hom).mp
  have a : (l.app M).hom ≫ (pullback b).map i =
      (pullback u).map ((pullback x).map i) ≫ (l.app M').hom := (l.hom.naturality i).symm
  have d : (r.app N).hom ≫ (pullback c).map j =
      (pullback u).map ((pullback y).map j) ≫ (r.app N').hom := (r.hom.naturality j).symm
  rw [← Category.assoc, a, Category.assoc, pointedFrameValue_hom,
    ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    ← d, ← Category.assoc (l.app M).hom, pointedFrameValue_hom, Category.assoc]

end HodgeAtoms
