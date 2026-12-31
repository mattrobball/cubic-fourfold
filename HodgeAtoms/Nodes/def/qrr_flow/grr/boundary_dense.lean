module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.pointed_prestable_marking_is_effective_cartier
import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
import StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.AmbientOpen
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The complement of a marking in a pointed prestable family is scheme-theoretically dense:
its inclusion has zero kernel, and it contains no point of the marking. -/
theorem qrrMarkingDense {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n) :
    ∃ W : P.total.Opens, W.ι.ker = ⊥ ∧ ∀ x ∈ W, x ∉ Set.range (P.marking i) := by
  classical
  have hclosed : IsClosedImmersion (P.marking i) :=
    (P.marking i).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase i)
  let W : P.total.Opens := (P.marking i).ker.support.compl
  have hStacks := Stack.pointedPrestableMarking_isEffectiveCartier P i
  have hdense := Stacks.CartierAffineLocal.isSchemeTheoreticallyDense_supportCompl
    (P.marking i).ker hStacks
  have htop := hdense ⊤
  let e := Stacks.AlgebraicGeometry.isoPreimageOfLE (⊤ : P.total.Opens) W le_top
  have hcomp : e.hom ≫ (((⊤ : P.total.Opens).ι ⁻¹ᵁ W).ι ≫ (⊤ : P.total.Opens).ι) = W.ι := by
    rw [← Category.assoc, Stacks.AlgebraicGeometry.isoPreimageOfLE_hom_ι, Scheme.homOfLE_ι]
  have hker : W.ι.ker = ⊥ := by
    calc W.ι.ker = (e.hom ≫ (((⊤ : P.total.Opens).ι ⁻¹ᵁ W).ι ≫ (⊤ : P.total.Opens).ι)).ker := by
            rw [hcomp]
        _ = (((⊤ : P.total.Opens).ι ⁻¹ᵁ W).ι ≫ (⊤ : P.total.Opens).ι).ker :=
            Scheme.Hom.ker_comp_of_isIso e.hom _
        _ = ((⊤ : P.total.Opens).ι).ker :=
            @Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant _ _ _ _ htop _
        _ = ⊥ := by
            rw [← Scheme.topIso_hom]
            exact Scheme.Hom.ker_eq_bot_of_isIso _
  refine ⟨W, hker, ?_⟩
  intro x hx hxrange
  change x ∉ ((P.marking i).ker.support : Set P.total) at hx
  rw [Stacks.AffineClosedUnion.support_ker_eq_range] at hx
  exact hx hxrange

end HodgeAtoms
