module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_from_modules
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_data

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On underlying modules the comparison for the pullback of a target line agrees with the module pullback composition map followed by transport along the specified equality. -/
theorem frameTargetLineComparison {U V X : Scheme} (H : InvertibleSheaf X) (k : V ⟶ U)
    (x : U ⟶ X) (y : V ⟶ X) (e : k ≫ x = y) :
    eqToHom (InvertibleSheaf.pullback_obj_obj k ((InvertibleSheaf.pullback x).obj H)).symm ≫
      ((InvertibleSheaf.pullbackCompIsoOfEq e).app H).hom.hom =
    (Scheme.Modules.pullbackComp k x).hom.app H.obj ≫
      eqToHom (congrArg (fun j => (Scheme.Modules.pullback j).obj H.obj) e) := by
  subst y
  simp only [Iso.app_hom, InvertibleSheaf.pullbackCompIsoOfEq_hom_app, eqToHom_refl,
    Category.comp_id, InvertibleSheaf.pullbackComp_hom_app_hom]
  simp only [Category.id_comp]

/-- A coherent linearization on a target line induces a linearization of its pullback to all marked curves. -/
theorem frameLiftTarget {B : Scheme} {G : Over B} [GrpObj G] {X : Scheme} (p : X ⟶ B)
    [ModObj G (Over.mk p)] (H : InvertibleSheaf X) (n : ℕ)
    (lin : CoherentLinearizationGeneral (G := G) p H.obj) :
    Nonempty (FrameLineLift G (MarkedLineSystem.ofTarget (Y := Over.mk p) (n := n) H)) := by
  obtain ⟨F,nat,mul,unit⟩ := frameLinearizationPoint p lin
  refine frameLineLiftOfModules _ (fun g x y e => F g x.target y.target e)
    (fun x => unit x.target) (fun g h x y z => mul g h x.target y.target z.target) ?_
  intro S T C D a k sq hm g x y e h u v e' hg ex ey c d
  have w := framePolarizationHyperplane H.obj k.left x.target.left y.target.left u.target.left
    v.target.left ex ey _ _ (nat k g x.target y.target e h u.target v.target e' hg ex ey)
  rw [← frameTargetLineComparison H _ _ _ ex, ← frameTargetLineComparison H _ _ _ ey,
    Category.assoc] at w
  exact w

open HilbertGraph
local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A coherent linearization on the cube of the target hyperplane line induces a linearization of the canonical stable-map polarization system. -/
theorem frameLiftPolarization (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)))
    {G : Over Base} [GrpObj G] [ModObj G Y.over] :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    CoherentLinearizationGeneral (G := G) Y.structureMap H₃.obj →
    Nonempty (FrameLineLift G (MarkedLineSystem.ofPolarization
      (hilbertGraphPolarizationData Y N j n d hd hH))) := by
  intro H H₃ lin
  obtain ⟨F,law,nat⟩ := framePolarizationNatural (G := G) Y.structureMap H n lin
  refine frameLineLiftOfModules _ (fun {S C} g x y e => F S C g x.target y.target e)
    (fun {S C} x => (law S C).2 x.target)
    (fun {S C} g h x y z => (law S C).1 g h x.target y.target z.target) ?_
  intro S T C D a k sq hm g x y e h u v e' hg ex ey c d
  exact nat T S D C a k sq hm g x.target y.target e h u.target v.target e' hg ex ey

end HodgeAtoms
