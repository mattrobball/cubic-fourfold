module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-! # Big fppf site of a stack

Site data only: the category `CoGrothendieck X`, the fppf Grothendieck topology
induced from `Scheme.fppfTopology.over S`, and the structure sheaf
`(T, x) ↦ Γ(T, O_T)`. Total-stack and affine-line-action results are separate
lemma nodes.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe v u

/-- The big fppf site of a groupoid-valued pseudofunctor `X` on `Over S`:
the category `CoGrothendieck X`, the fppf Grothendieck topology induced from
`Scheme.fppfTopology.over S`, and the structure sheaf
`(T, x) ↦ Γ(T, O_T)`. The fields are equality-constrained to the concrete
induced topology and the pulled-back global-sections sheaf, so there is no
hollow topology or presheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site"]
structure StackBigFlatSite
    (S : Scheme.{0})
    (X : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [hX : ∀ T : Over S, IsGroupoid (X.obj ⟨op T⟩)] where
  /-- The underlying Grothendieck topology on `CoGrothendieck X`. -/
  siteTopology : GrothendieckTopology (Pseudofunctor.CoGrothendieck X)
  /-- The topology is the fppf topology induced from `Scheme.fppfTopology.over S`. -/
  siteTopology_eq : siteTopology =
    (Pseudofunctor.CoGrothendieck.forget X).inducedTopology
      (Scheme.fppfTopology.over S)
  /-- The structure sheaf `O_{X_fl}(T, x) = Γ(T, O_T)`. -/
  carrierSheaf : Sheaf siteTopology CommRingCat.{0}
  /-- The structure sheaf is the pull-back of `Scheme.Γ` along the site projection. -/
  carrierSheaf_eq : carrierSheaf.obj =
    (Pseudofunctor.CoGrothendieck.forget X).op ⋙ (Over.forget _).op ⋙ Scheme.Γ

end HodgeAtoms.Stack
