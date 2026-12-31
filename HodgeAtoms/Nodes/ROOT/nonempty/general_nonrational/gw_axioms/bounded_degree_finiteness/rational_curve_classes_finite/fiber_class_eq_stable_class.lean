module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The fibre class of the relative-line family over a complex point of the base is the stable
map class of the fibre: there is a single genus-zero marked family from the relative projective
line to `Y`, and at every complex point it restricts to the given map `g` (as the base change
together with `F`), so the two homology classes agree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class"]
theorem fiberClassEqStableClass
    (Y : SmoothProjectiveComplexVariety)
    (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ))
    (F : ℙ(Fin 2; T) ⟶ Y.scheme)
    (hF : F ≫ Y.structureMap = ProjectiveSpace.toBase (Fin 2) T ≫ q) :
    ∃ ξ : Stack.MarkedMapObject Y.over.hom q 0,
      ∀ (t' : ComplexPoint (Over.mk q))
        (g : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) ⟶ Y.over),
        g.left = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
            (terminal.from T) (terminal.from _) t'.left (𝟙 _) (𝟙 _)
            (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F →
        complexFiberClass Y.over (Over.mk q) 0 ξ t' =
          stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap g) := by
  have hYhom : Y.over.hom = Y.structureMap := rfl
  have hF' : F ≫ Y.over.hom = ProjectiveSpace.toBase (Fin 2) T ≫ q := by
    simp only [hYhom]
    exact hF
  have hMw : (pullback.lift F (ProjectiveSpace.toBase (Fin 2) T) hF') ≫
      pullback.snd Y.over.hom q = ProjectiveSpace.toBase (Fin 2) T :=
    pullback.lift_snd _ _ _
  haveI : PrestableFamily (ProjectiveSpace.toBase (Fin 2) T) := relativeLinePrestable T
  let hCurve : PointedPrestableFamily T 0 :=
    ⟨ℙ(Fin 2; T), ProjectiveSpace.toBase (Fin 2) T,
      (fun i => Fin.elim0 i : Fin 0 → (T ⟶ ℙ(Fin 2; T))),
      fun i => Fin.elim0 i, fun i j _ => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hGenus : Stack.GenusZero (ProjectiveSpace.toBase (Fin 2) T) := relativeLineGenusZero T
  let hPM : PrestableMap (pullback.snd Y.over.hom q) 0 :=
    ⟨hCurve, pullback.lift F (ProjectiveSpace.toBase (Fin 2) T) hF', hMw⟩
  have hGenusPM : Stack.GenusZero hPM.curve.toBase := by
    change Stack.GenusZero (ProjectiveSpace.toBase (Fin 2) T)
    exact hGenus
  let hXi : Stack.MarkedMapObject Y.over.hom q 0 := ⟨⟨hPM, hGenusPM⟩⟩
  have heToBase : (Iso.refl _ : ℙ(Fin 2; T) ≅ ℙ(Fin 2; T)).hom ≫
      ProjectiveSpace.toBase (Fin 2) T = hXi.of.obj.curve.toBase := by
    exact Category.id_comp _
  have heMapFst : (Iso.refl _ : ℙ(Fin 2; T) ≅ ℙ(Fin 2; T)).inv ≫
      hXi.of.obj.map ≫ pullback.fst Y.over.hom q = F := by
    show (pullback.lift F (ProjectiveSpace.toBase (Fin 2) T) hF') ≫
      pullback.fst Y.over.hom q = F
    exact pullback.lift_fst _ _ _
  refine ⟨hXi, fiberHomologyEquality Y.scheme Y.structureMap T q F hF hXi (Iso.refl _) heToBase heMapFst⟩

end HodgeAtoms
