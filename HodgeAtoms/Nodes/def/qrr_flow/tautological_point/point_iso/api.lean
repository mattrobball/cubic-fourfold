module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import all HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Two points of the tautological curve, given by sections of the curves of two stable maps, are isomorphic exactly
when an isomorphism of the stable maps carries one section to the other. -/
theorem tautologicalCurvePoint_iso_iff (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] (T : Over (Spec (.of ℂ)))
    (ξ ξ' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left)
    (s' : T.left ⟶ ξ'.obj.of.obj.curve.total) (hs' : s' ≫ ξ'.obj.of.obj.curve.toBase = 𝟙 T.left) :
    Nonempty (tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1, 1} ξ) s hs ≅
        tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1, 1} ξ') s' hs') ↔
      ∃ θ : ξ ≅ ξ', s ≫ θ.hom.hom.iso.hom.hom.curve.hom = s' := by
  have sec : ∀ (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
      (r : T.left ⟶ ξ.obj.of.obj.curve.total) (hr : r ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left),
      let x := tautologicalCurvePoint Y n β T ξ r hr
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) = r := fun ξ r hr => by
    change yoneda.preimage (yoneda.map r ≫ 𝟙 _) = r
    rw [Category.comp_id, yoneda.preimage_map]
  constructor
  · rintro ⟨r⟩
    have h := (tautologicalCurve_section_spec Y n β).2.1 T _ _ r.hom
    dsimp only at h
    rw [sec, sec] at h
    exact ⟨⟨r.hom.fst.down, r.inv.fst.down, congrArg (fun q => q.fst.down) r.hom_inv_id,
      congrArg (fun q => q.fst.down) r.inv_hom_id⟩, h⟩
  · rintro ⟨θ, hθ⟩
    let θ' : (tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1, 1} ξ) s hs).fst ≅
        (tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1, 1} ξ') s' hs').fst :=
      (ULiftHom.up : _ ⥤ ULiftHom.{1} _).mapIso θ
    obtain ⟨l, -⟩ := tautologicalCurve_iso_of_point Y n β T _ _ θ' (by rw [sec, sec]; exact hθ)
    exact ⟨l⟩

end HodgeAtoms.Stack
