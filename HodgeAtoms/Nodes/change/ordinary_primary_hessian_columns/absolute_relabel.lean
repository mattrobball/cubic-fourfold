module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.left_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.presentation_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatGroupoid

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- The projection comparison expressed with the actual presented projection. -/
theorem StableMapMarkedCotangentPresentation.projection_on_slice
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A₀ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let proj : p.U.toSchPseudofunctor ⟶ A₀ := p.π
    Nonempty ((p.iU ≫ A.whiskerLeft p.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} proj) ≅
      (tautologicalCurve Y n β).2 ≫ p.jM) := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro A₀ A proj
  let P (u : p.U.toSchPseudofunctor ⟶ A₀) := Nonempty
    ((p.iU ≫ A.whiskerLeft p.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} u) ≅
      (tautologicalCurve Y n β).2 ≫ p.jM)
  have h : p.exists_projection_iso.choose = proj :=
    eq_of_heq p.exists_projection_iso.choose_spec.1
  exact Eq.mp (congrArg P h) p.exists_projection_iso.choose_spec.2

/-- Section comparisons expressed with the actual presented sections. -/
theorem StableMapMarkedCotangentPresentation.sections_on_slice
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A₀ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let sec : Fin n → (A₀ ⟶ p.U.toSchPseudofunctor) := p.σ
    ∀ i, Nonempty (p.jM ≫ A.whiskerLeft (liftStrongTrans.{1} (sec i)) ≅
      universalSections Y n β i ≫ (p.iU ≫ A.whiskerLeft p.eU)) := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro A₀ A sec i
  let P (u : A₀ ⟶ p.U.toSchPseudofunctor) := Nonempty
    (p.jM ≫ A.whiskerLeft (liftStrongTrans.{1} u) ≅ universalSections Y n β i ≫
      (p.iU ≫ A.whiskerLeft p.eU))
  have h : (p.exists_section_iso i).choose = sec i :=
    eq_of_heq (p.exists_section_iso i).choose_spec.1
  exact Eq.mp (congrArg P h) (p.exists_section_iso i).choose_spec.2

theorem relabel_pack {M U : StackInGroupoids.{0}} {I : Type} (π : StackInGroupoids.Hom U M)
    (σ : I → StackInGroupoids.Hom M U) (R : StackInGroupoids.Hom M M) (τ : I → I)
    (h : ∃ φ : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor,
      (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (φ ≫ (show U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from π) ≅
        (show U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from π) ≫
          (show M.toSchPseudofunctor ⟶ M.toSchPseudofunctor from R)) ∧
      ∀ i, Nonempty ((show M.toSchPseudofunctor ⟶ U.toSchPseudofunctor from σ (τ i)) ≫ φ ≅
        (show M.toSchPseudofunctor ⟶ M.toSchPseudofunctor from R) ≫
          (show M.toSchPseudofunctor ⟶ U.toSchPseudofunctor from σ i))) :
    ∃ φ : StackInGroupoids.Hom U U, φ.IsFiberwiseEquiv ∧
      Nonempty (Cell(U, M; φ.vcomp π, π.vcomp R)) ∧
      ∀ i, Nonempty (Cell(M, U; (σ (τ i)).vcomp φ,
        Pseudofunctor.StrongTrans.vcomp R (σ i))) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mpr h1, h2, h3⟩

theorem StableMapMarkedCotangentPresentation.slice_groupoid
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) (T : Scheme.{0}ᵒᵖ) :
    IsGroupoid ((sliceExtension (tautologicalCurve Y n β).1).obj ⟨T⟩) := by
  have e : (p.eU.app ⟨T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence T.unop
  let down : ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨T⟩) ⥤
      p.U.toSchPseudofunctor.obj ⟨T⟩ := ULiftHom.down
  have h : ((p.eU.app ⟨T⟩).toFunctor ⋙ down).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ e ULiftHom.equiv.isEquivalence_inverse
  exact @Stacks.CategoryTheory.isGroupoid_of_fullyFaithful _ _ _ _
    ((p.eU.app ⟨T⟩).toFunctor ⋙ down) h.full h.faithful (p.U.isGroupoid T.unop)

/-- Transfer the relabelling of the tautological curve from the slice to
any marked cotangent presentation of the stable-map stack. -/
theorem StableMapMarkedCotangentPresentation.relabel_raw
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (τ : Equiv.Perm (Fin n)) {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let r := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
    let M := (stableMapDMRealization Y n β).X
    let R := stableMapRelabelingMorphism Y n β τ
    let U := tautologicalCurve Y n β
    ∀ ρ : U.1 ⟶ U.1, (∀ a, (ρ.app a).toFunctor.IsEquivalence) →
      Nonempty (ρ ≫ U.2 ≅ U.2 ≫ liftStrongTrans.{1} r) →
      (∀ i, Nonempty (universalSections Y n β (τ i) ≫ ρ ≅
        liftStrongTrans.{1} r ≫ universalSections Y n β i)) →
      ∃ φ : p.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
        (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        Nonempty (φ ≫ (show p.U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from p.π) ≅
          (show p.U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from p.π) ≫
            (show M.toSchPseudofunctor ⟶ M.toSchPseudofunctor from R.left)) ∧
        ∀ i, Nonempty ((show M.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor from p.σ (τ i)) ≫ φ ≅
          (show M.toSchPseudofunctor ⟶ M.toSchPseudofunctor from R.left) ≫
            (show M.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor from p.σ i)) := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro r M R U ρ hρ hp hs
  have hu (a : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      (p.eU.app a).toFunctor.IsEquivalence := p.eU_isEquivalence a.as.unop
  exact exists_relabel_of_slice_presentation
    U.2 (universalSections Y n β) p.isSliceInclusion_iM p.isSliceInclusion_iU
    p.jM p.exists_jM_iso_liftStrongTrans.choose p.exists_jM_iso_liftStrongTrans.choose_spec
    p.eU hu _ _ p.projection_on_slice p.sections_on_slice p.slice_groupoid τ r _
    (StableMapMarkedCotangentPresentation.relabel_cell Y n β τ p).some ρ hρ hp.some hs

end HodgeAtoms.Stack
