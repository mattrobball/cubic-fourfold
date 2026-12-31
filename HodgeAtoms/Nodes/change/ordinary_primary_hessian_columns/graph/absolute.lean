module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.transfer

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transfer the relabelling of the tautological curve from the slice to
any marked cotangent presentation of the stable-map stack. -/
theorem StableMapMarkedCotangentPresentation.relabel_of_slice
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
      ∃ φ : StackInGroupoids.Hom p.U p.U, φ.IsFiberwiseEquiv ∧
        Nonempty (Cell(p.U, M; φ.vcomp p.π, p.π.vcomp R.left)) ∧
        ∀ i : Fin n, Nonempty (Cell(M, p.U; (p.σ (τ i)).vcomp φ,
          Pseudofunctor.StrongTrans.vcomp R.left (p.σ i))) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro r M R U ρ hρ hp hs
  have pack (V W : StackInGroupoids.{0}) (π : StackInGroupoids.Hom V W)
      (s : Fin n → StackInGroupoids.Hom W V) (g : StackInGroupoids.Hom W W)
      (h : ∃ φ : V.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
        (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        Nonempty (Cell(V, W; φ.vcomp π, π.vcomp g)) ∧
        ∀ i, Nonempty (Cell(W, V; (s (τ i)).vcomp φ, g.vcomp (s i)))) :
      ∃ φ : StackInGroupoids.Hom V V, φ.IsFiberwiseEquiv ∧
        Nonempty (Cell(V, W; φ.vcomp π, π.vcomp g)) ∧
        ∀ i, Nonempty (Cell(W, V; (s (τ i)).vcomp φ, g.vcomp (s i))) := by
    obtain ⟨φ, hφ, h⟩ := h
    exact ⟨φ, (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mpr hφ, h⟩
  apply pack p.U M p.π p.σ R.left
  exact StableMapMarkedCotangentPresentation.relabel_comparisons Y n β τ p ρ hρ hp hs

end HodgeAtoms.Stack
