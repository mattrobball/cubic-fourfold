module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.markedCotangent_base_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.slicePresentation_mark_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.slicePresentation_projection_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
public section
open CategoryTheory.Bicategory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Descend the two contraction squares through the chosen curve presentations. -/
theorem markedCotangent_contraction_squares
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    {hN : IsDeligneMumford (stableMapDMRealization Y (n+1) β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (q : StableMapMarkedCotangentPresentation Y (n+1) β hN) (j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∀ (f : N ⟶ M) (Q : sliceExtension N ⟶ sliceExtension M)
      (ρ : (tautologicalCurve Y (n+1) β).1 ⟶ (tautologicalCurve Y n β).1)
      (R : q.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor)
      (π : p.U.toSchPseudofunctor ⟶ sliceExtension M)
      (π' : q.U.toSchPseudofunctor ⟶ sliceExtension N)
      (a : sliceExtension M ⟶ p.U.toSchPseudofunctor)
      (b : sliceExtension N ⟶ q.U.toSchPseudofunctor),
      Nonempty ((p.iU ≫ A.whiskerLeft p.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} π) ≅
        (tautologicalCurve Y n β).2 ≫ p.jM) →
      Nonempty ((q.iU ≫ A.whiskerLeft q.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} π') ≅
        (tautologicalCurve Y (n+1) β).2 ≫ q.jM) →
      Nonempty (p.jM ≫ A.whiskerLeft (liftStrongTrans.{1} a) ≅
        universalSections Y n β j ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      Nonempty (q.jM ≫ A.whiskerLeft (liftStrongTrans.{1} b) ≅
        universalSections Y (n+1) β j.succ ≫ (q.iU ≫ A.whiskerLeft q.eU)) →
      IsCoherentSliceComparison rfl rfl f Q →
      Nonempty ((q.iU ≫ A.whiskerLeft q.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      Nonempty (ρ ≫ (tautologicalCurve Y n β).2 ≅
        (tautologicalCurve Y (n+1) β).2 ≫ liftStrongTrans.{1} f) →
      Nonempty (universalSections Y (n+1) β j.succ ≫ ρ ≅
        liftStrongTrans.{1} f ≫ universalSections Y n β j) →
      Nonempty (R ≫ π ≅ π' ≫ Q) ∧ Nonempty (b ≫ R ≅ Q ≫ a) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N A f Q ρ R π π' a b hp hq ha hb hQ hR ht hm
  let ep := p.exists_jM_iso_liftStrongTrans.choose
  let eq := q.exists_jM_iso_liftStrongTrans.choose
  have base := markedCotangent_base_square (F := N) (G := M)
    q.isSliceInclusion_iM p.isSliceInclusion_iM f Q hQ
    q.jM eq q.exists_jM_iso_liftStrongTrans.choose_spec
    p.jM ep p.exists_jM_iso_liftStrongTrans.choose_spec
  constructor
  · exact slicePresentation_projection_comp (P := q.U.toSchPseudofunctor)
      (Q := p.U.toSchPseudofunctor) (M := N) (N := M)
      (U := (tautologicalCurve Y (n+1) β).1) (V := (tautologicalCurve Y n β).1)
      q.isSliceInclusion_iU q.eU q.eU_isEquivalence
      (p.iU ≫ A.whiskerLeft p.eU) q.jM p.jM f ρ Q R
      (tautologicalCurve Y (n+1) β).2 (tautologicalCurve Y n β).2 π' π base hR
      hq hp ht
  · exact slicePresentation_mark_comp (M := N) (N := M.comp catULift.{1})
      (X := sliceExtension M) (P := q.U.toSchPseudofunctor) (Q := p.U.toSchPseudofunctor)
      (U := (tautologicalCurve Y (n+1) β).1) (V := (tautologicalCurve Y n β).1)
      (q := liftStrongTrans.{1} f) (r := ρ) (D := Q) (R := R)
      (a := universalSections Y (n+1) β j.succ) (b := universalSections Y n β j)
      (A := b) (B := a) (jN := p.jM)
      (J := q.iU ≫ A.whiskerLeft q.eU) (K := p.iU ≫ A.whiskerLeft p.eU)
      q.isSliceInclusion_iM q.jM eq q.exists_jM_iso_liftStrongTrans.choose_spec
      base hR hb ha hm

end HodgeAtoms.Stack
