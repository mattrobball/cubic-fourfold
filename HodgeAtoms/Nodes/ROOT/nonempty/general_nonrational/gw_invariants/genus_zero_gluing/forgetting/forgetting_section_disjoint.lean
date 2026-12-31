module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Distinct marked sections have disjoint images on every nonempty test scheme. -/
theorem forgettingSection_disjoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n) (i j : Fin n) (hij : i ≠ j)
    (s : ForgettingMarkedSection Y n β h i) (t : ForgettingMarkedSection Y n β h j)
    (S : Scheme.{0}) [Nonempty S]
    (x y : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    IsEmpty ((s.hom.left.app ⟨op S⟩).toFunctor.obj x ≅
      (t.hom.left.app ⟨op S⟩).toFunctor.obj y) := by
  refine ⟨fun φ => ?_⟩
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  let M := (degreeStableMapProperty Y n β).fullsubcategory
  let N := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
  let e := (actualStabilizationStableRange Y n β h).2.val.2.2.1
  have present (k : Fin n) (r : ForgettingMarkedSection Y n β h k)
      (a : (sliceExtension M).obj ⟨op S⟩) :
      ∃ (g : S ⟶ Spec (.of ℂ)) (z : N.obj ⟨op (Over.mk g)⟩) (u : M.obj ⟨op (Over.mk g)⟩),
        Nonempty ((r.hom.left.app ⟨op S⟩).toFunctor.obj a ≅ (inclFibre (F := N) S g).obj z) ∧
        Nonempty ((e.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,0} z) ≅
          ((universalSections Y n β k).app ⟨op (Over.mk g)⟩).toFunctor.obj
            (ULiftHom.objUp.{1,0} u)) := by
    obtain ⟨σ, ⟨l⟩, hc⟩ := r.isLift
    unfold IsCoherentSliceComparison at hc
    dsimp only at hc
    let g := SliceExtension.g a
    let u : M.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
    let v := Classical.choose hc S g
    exact ⟨g, (σ.app ⟨op (Over.mk g)⟩).toFunctor.obj u, u,
      ⟨(r.hom.left.app ⟨op S⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta a).symm) ≪≫
        v.app u⟩, ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l
          ⟨op (Over.mk g)⟩)).app (ULiftHom.objUp.{1,0} u)⟩⟩
  obtain ⟨g, z, u, ⟨a⟩, ⟨l⟩⟩ := present i s x
  obtain ⟨g', w, v, ⟨b⟩, ⟨r⟩⟩ := present j t y
  have eq := eq_of_inclFibre_iso (F := N) (a.symm ≪≫ φ ≪≫ b)
  subst g'
  let T := Over.mk g
  let ψ := (inclFibre (F := N) S g).preimageIso (a.symm ≪≫ φ ≪≫ b)
  let ω := l.symm ≪≫ (e.app ⟨op T⟩).toFunctor.mapIso (ULiftHom.up.mapIso ψ) ≪≫ r
  obtain ⟨sec, _, hhom, _, _, _, _, hmark⟩ := exists_tautologicalCurve_section Y n β
  have he := hhom T _ _ ω.hom
  rw [hmark, hmark, PointedPrestableFamily.Hom.marking_comp_hom] at he
  let P := (((universalSections Y n β j).app ⟨op T⟩).toFunctor.obj
    (ULiftHom.objUp.{1,0} v)).fst.obj.of.obj.curve
  let p : S := Classical.arbitrary S
  exact P.marking_apply_ne hij p (congrArg (fun f : S ⟶ P.total => f p) he)

end HodgeAtoms.Stack
