module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.UniversalPrestableCurve

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u



/-- The universal projection is representable by algebraic spaces with proper, flat and
locally finitely presented projections to the test schemes. -/
theorem UniversalPrestableCurve.isRepresentable {n : ℕ} (C : UniversalPrestableCurve.{u} n) :
    IsRepresentableWith (fun _ _ q => IsProperHom q ∧ HoldsViaSome @Flat q ∧
      HoldsViaSome @LocallyOfFinitePresentation q) C.data.projection := by
  refine ⟨C.data.isGroupoid, C.data.base_isGroupoid, fun T t => ?_⟩
  obtain ⟨R, _, _, hp, hf, hl, _⟩ := C.fibres T t
  exact ⟨R, hp, hf, hl⟩





end HodgeAtoms.Stack
