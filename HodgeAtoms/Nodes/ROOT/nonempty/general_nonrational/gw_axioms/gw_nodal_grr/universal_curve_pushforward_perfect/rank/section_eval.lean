module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical sections of the families recover evaluation at the target. -/
theorem exists_tautologicalCurve_section_eval [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] :
    ∃ s : ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        T.left ⟶ x.fst.obj.of.obj.curve.total,
      (∀ T x, s T x ≫ x.fst.obj.of.obj.curve.toBase = 𝟙 T.left) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x ⟶ y),
        s T x ≫ φ.fst.down.hom.iso.hom.hom.curve.hom = s T y) ∧
      (∀ {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        s T' (((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x) ≫
          pullback.fst x.fst.obj.of.obj.curve.toBase f.left = f.left ≫ s T x) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ ψ : x ⟶ y),
        φ.fst = ψ.fst → φ = ψ) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x.fst ⟶ y.fst),
        s T x ≫ φ.down.hom.iso.hom.hom.curve.hom = s T y → ∃ ψ : x ⟶ y, ψ.fst = φ) ∧
      (∀ T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
        (z : T.left ⟶ ξ.obj.of.obj.curve.total), z ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left →
        ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ ξ),
          s T x ≫ e.hom.down.hom.iso.hom.hom.curve.hom = z) ∧
      ∀ T x, ((universalTargetMorphism Y n β).app ⟨op T⟩).toFunctor.obj x =
        ULift.up (Discrete.mk (s T x ≫ x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom)) :=
  ⟨fun _ x => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom),
    section_comp_toBase Y n β, fun T _ _ φ => section_comp_hom Y n β T φ, section_map Y n β,
    fun T _ _ φ ψ => hom_eq_of_fst_eq Y n β T φ ψ,
    fun T _ _ φ => exists_hom_of_section Y n β T φ, exists_obj_of_section Y n β,
    fun _ _ => rfl⟩

end HodgeAtoms.Stack
