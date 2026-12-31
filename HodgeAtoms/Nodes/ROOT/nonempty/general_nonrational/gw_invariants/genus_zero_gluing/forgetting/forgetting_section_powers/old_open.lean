module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.lift_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.away_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.slice_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api

public section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The natural open away from one marking on the presented curve,
with its test on slice objects and containment of every other marking. -/
theorem markedCotangent_opens
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    ∃ O : ∀ T : Scheme.{0}, p.U.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens,
      (∀ T x y, (x ≅ y) → O T x = O T y) ∧
      (∀ (T V : Scheme.{0}) (g : V ⟶ T) x,
        O V ((p.U.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x) ∧
      (∀ (T : Scheme.{0}) (c : T ⟶ Spec (.of ℂ))
          (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk c)⟩)
          (u : p.U.toSchPseudofunctor.obj ⟨op T⟩),
        ((p.eU.app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) T c).obj x) ≅ ULiftHom.objUp.{1,1} u) →
        (O T u = ⊤ ↔ ∀ t : T,
          (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) t ∉
            Set.range (x.fst.obj.of.obj.curve.marking i))) ∧
      ∀ (j : Fin n), j ≠ i → ∀ T x, O T (((p.σ j).app ⟨op T⟩).toFunctor.obj x) = ⊤ := by
  have := degreeStableMapProperty_isClosed Y n β
  obtain ⟨U,inv,nat,crit,mark⟩ := tautologicalCurve_away_mark Y n β i
  obtain ⟨D,iso,pull,ev⟩ := natural_opens_of_slice p.isSliceInclusion_iU p.eU
    p.eU_isEquivalence U inv nat
  let O := fun (T : Scheme.{0}) (x : p.U.toSchPseudofunctor.obj ⟨op T⟩) =>
    D T (ULiftHom.objUp.{1,1} x)
  have value (T : Scheme.{0}) (c : T ⟶ Spec (.of ℂ))
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk c)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (e : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T c).obj x) ≅ ULiftHom.objUp.{1,1} u) :
      O T u = U (Over.mk c) x := by
    have hh := ev T c x
    change D T ((p.eU.app ⟨op T⟩).toFunctor.obj
      ((p.iU.app ⟨op (Over.mk c)⟩).toFunctor.obj x)) = _ at hh
    rw [p.isSliceInclusion_iU.1 (Over.mk c)] at hh
    exact (iso T _ _ e.symm).trans hh
  refine ⟨O,?_,?_,?_,?_⟩
  · intro T x y e
    exact iso T _ _ ((ULiftHom.up : p.U.toSchPseudofunctor.obj ⟨op T⟩ ⥤ ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨op T⟩)).mapIso e)
  · intro T V g x
    have hh := pull T V g (ULiftHom.objUp.{1,1} x)
    change D V ((catULift.{1}.map (p.U.toSchPseudofunctor.map g.op.toLoc)).toFunctor.obj _) = _ at hh
    rw [catULift_map_toFunctor] at hh
    exact hh
  · intro T c x u e
    rw [value T c x u e, ← top_le_iff]
    exact ⟨fun h t => (crit _ x t).mp (h (show t ∈ (⊤ : T.Opens) from trivial)),
      fun h t _ => (crit _ x t).mpr (h t)⟩
  · intro j hj T x
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    obtain ⟨c,ξ,hx⟩ := exists_inclFibre_obj_eq (F := M) (V := T) x
    have hx' : (inclFibre (F := M) T c).obj ξ = x := hx
    subst x
    obtain ⟨e⟩ := markedCotangent_lift_mark p T c ξ j
    exact (value T c _ _ e).trans (mark (Over.mk c) (ULiftHom.objUp.{1,1} ξ) j hj)

end HodgeAtoms.Stack
