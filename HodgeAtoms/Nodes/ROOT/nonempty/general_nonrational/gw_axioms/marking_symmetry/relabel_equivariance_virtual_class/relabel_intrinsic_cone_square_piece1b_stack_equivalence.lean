module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_roundtrip_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_families_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_roundtrip
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api
public import Mathlib.CategoryTheory.Equivalence

/-!
# The marked-curve stack reindexed by σ, then by σ⁻¹

`markedCurveStackReindex n σ` is the strong self-transformation of `markedCurveStack n`
that renumbers the markings by `σ`. This file records, over a scheme `T`:

* the round trip `markedCurveStackReindex n σ ≫ markedCurveStackReindex n σ.symm` is
  naturally isomorphic, at the component over `⟨op T⟩`, to the identity of the fibre
  (`markedCurveStackReindex_comp_natIso`), the stack-level specialization of the
  general round-trip isomorphism `shrinkTransport_comp_natIso` along the
  families-level round trip `reindexFibreRoundTripIso`;
* that component of the composite is therefore an equivalence
  (`markedCurveStackReindex_comp_app_isEquivalence`);
* the component of a single reindexing is an equivalence
  (`markedCurveStackReindex_app_isEquivalence`).

This is the stack-level round trip step of board #109146 for
`relabel_equivariance_virtual_class.relabel_intrinsic_cone_square`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The round trip by `σ` then `σ⁻¹`, at the level of the marked-curve stack, is naturally
isomorphic to the identity of the fibre over `T`: it is the specialization of the general
round-trip natural isomorphism `shrinkTransport_comp_natIso` to
`F := markedCurveFamilies n`, `t := markedCurveFamiliesReindex n σ`,
`t' := markedCurveFamiliesReindex n σ.symm`, along the families-level round trip
`reindexFibreRoundTripIso`. -/
def markedCurveStackReindex_comp_natIso (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Scheme.{u}) :
    ((markedCurveStackReindex.{u} n σ ≫ markedCurveStackReindex n σ.symm).app ⟨op T⟩).toFunctor ≅
      𝟭 (ShrinkHoms ((markedCurveFamilies.{u} n).obj ⟨op T⟩)) :=
  shrinkTransport_comp_natIso (markedCurveFamiliesReindex n σ) (markedCurveFamiliesReindex n σ.symm)
    ⟨op T⟩ (by
      rw [markedCurveFamiliesReindex_app, markedCurveFamiliesReindex_app]
      exact reindexFibreRoundTripIso σ T)

/-- The composite of reindexing by `σ` and then by `σ⁻¹` is an equivalence of the fibre
of `markedCurveStack n` over `T`. -/
theorem markedCurveStackReindex_comp_app_isEquivalence (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) :
    ((markedCurveStackReindex.{u} n σ ≫ markedCurveStackReindex n σ.symm).app ⟨op T⟩).toFunctor.IsEquivalence :=
  (CategoryTheory.Functor.isEquivalence_iff_of_iso
    (markedCurveStackReindex_comp_natIso n σ T)).mpr CategoryTheory.Functor.isEquivalence_refl

/-- The fibre of `markedCurveStack n` over `T` is renumbered by the reindexing
`markedCurveStackReindex n σ`: the component functor is an equivalence. -/
theorem markedCurveStackReindex_app_isEquivalence (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) :
    ((markedCurveStackReindex.{u} n σ).app ⟨op T⟩).toFunctor.IsEquivalence :=
  shrinkTransport_app_isEquivalence (markedCurveFamiliesReindex n σ) ⟨op T⟩
    (h := markedCurveFamiliesReindex_isEquivalence n σ T)

end HodgeAtoms.Stack
