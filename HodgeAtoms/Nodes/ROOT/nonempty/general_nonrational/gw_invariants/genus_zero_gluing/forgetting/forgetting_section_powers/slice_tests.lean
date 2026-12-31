module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.marked_fibre

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Over a fixed test scheme, given a slice lift of the `i`-th universal section
through the stable-range comparison together with a retraction and a compatible
curve contraction, every point of the old tautological curve avoiding marking `i`
lifts into the essential image of the section, and the contraction is bijective
on arrows between lifted points avoiding marking `i` whenever forgetting is. -/
theorem forgettingSection_slice_tests
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (T : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let M := (Mn.comp catULift.{1}).obj ⟨op T⟩
    let N := (Mn1.comp catULift.{1}).obj ⟨op T⟩
    let C := (tautologicalCurve Y n β).1.obj ⟨op T⟩
    let D := (tautologicalCurve Y (n + 1) β).1.obj ⟨op T⟩
    let z := fun x : D => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
    let w := fun x : C => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let q : N ⥤ M := ((liftStrongTrans.{1} d.1).app ⟨op T⟩).toFunctor
    let r : ∀ a : N, a.obj.of.obj.curve.total ⟶ (q.obj a).obj.of.obj.curve.total := d.2.2.2 T
    ∀ (σ : Mn ⟶ Mn1) (_e : liftStrongTrans.{1} σ ≫ d.2.2.1 ≅ universalSections Y n β i)
      (_ret : ((liftStrongTrans.{1} σ).app ⟨op T⟩).toFunctor ⋙ q ≅ 𝟭 M)
      (R : D ⥤ C)
      (θ : R ⋙ ((tautologicalCurve Y n β).2.app ⟨op T⟩).toFunctor ≅
        ((tautologicalCurve Y (n + 1) β).2.app ⟨op T⟩).toFunctor ⋙ q)
      (_hθ : ∀ a : D, w (R.obj a) ≫ (θ.hom.app a).down.hom.iso.hom.hom.curve.hom =
        z a ≫ r a.fst),
      let E := fun x : D => (σ.app ⟨op T⟩).toFunctor.essImage (ULiftHom.objDown.{1, 1} x.fst)
      let U := fun u : C => ∀ t : T.left, w u t ∉ Set.range (u.fst.obj.of.obj.curve.marking i)
      (∀ x y : D, E x → E y → Function.Bijective (fun f : x.fst ⟶ y.fst => q.map f)) →
      (∀ u : C, U u → ∃ x : D, E x ∧ Nonempty (R.obj x ⟶ u)) ∧
      (∀ x y : D, E x → E y → U (R.obj x) → U (R.obj y) →
        Function.Bijective (fun f : x ⟶ y => R.map f)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn Mn1 M N C D z w d q r σ e ret R θ hθ E U hbij
  constructor
  · intro u hu
    let L : M ⥤ N := ((liftStrongTrans.{1} σ).app ⟨op T⟩).toFunctor
    let η : N := L.obj u.fst
    obtain ⟨hbase, -, hf, -, h0, -⟩ :=
      section_family_contraction_spec Y n β hStable i σ e T (ULiftHom.objDown.{1, 1} u.fst)
    obtain ⟨x, hx, hhom⟩ :=
      tautologicalCurve_surjective Y n β T q r R θ hθ u η (ret.app u.fst).symm i hbase hf h0 hu
    refine ⟨x, ?_, hhom⟩
    change (σ.app ⟨op T⟩).toFunctor.essImage (ULiftHom.objDown.{1, 1} x.fst)
    rw [hx]
    exact ⟨ULiftHom.objDown.{1, 1} u.fst, ⟨Iso.refl _⟩⟩
  · intro x y hx hy hUx _hUy
    obtain ⟨ξ, ⟨iso⟩⟩ := hx
    let φ : ((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ ⟶
        (d.2.2.1.app ⟨op T⟩).toFunctor.obj (ULiftHom.objDown.{1, 1} x.fst) :=
      ((e.inv.as.app ⟨op T⟩).toNatTrans.app ξ) ≫
        (d.2.2.1.app ⟨op T⟩).toFunctor.map (ULiftHom.up.mapIso iso).hom
    obtain ⟨hbase, -, h0, -, hdesc⟩ :=
      stabilization_at_marked_section Y n β hStable i T ξ (ULiftHom.objDown.{1, 1} x.fst) φ
    have hf := isForgottenMarkFiberContraction_of_extra_at_marking _ _
      x.fst.obj.of.property _ hbase i h0 hdesc
    exact tautologicalCurve_bijective Y n β T q r R θ hθ x y i hbase hf h0 hUx
      (hbij x y ⟨ξ, ⟨iso⟩⟩ hy)

end HodgeAtoms.Stack
