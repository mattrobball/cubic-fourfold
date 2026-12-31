module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.UniformSpace.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans

universe w

/-- The total pullback comparison for pasted base morphisms: the iterated total left derived
pullback `Lp1 ⋙ Lp2` is identified with the total left derived pullback along `pPa` via the
inverse of the composition comparison followed by the inverse of the 2-morphism comparison
(the composition comparison itself goes from `L(p1.comp p2)` to `Lp1 ⋙ Lp2` and the
2-morphism comparison itself goes from `L pPa` to `L(p1.comp p2)`, so both are inverted to
go `Lp1 ⋙ Lp2 → L pPa`). The additivity and total-left-derived-functor hypotheses for
`p1`, `p2`, `p1.comp p2` and `pPa` are supplied by `ringedToposTotalLeftPullback_coherence`. -/
noncomputable def ringedToposPastedPullbackComp
    {D₁ D₂ D₃ : Type w} [SmallCategory D₁] [SmallCategory D₂] [SmallCategory D₃]
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    {B₁ : Sheaf K₁ CommRingCat.{w}} {B₂ : Sheaf K₂ CommRingCat.{w}} {B₃ : Sheaf K₃ CommRingCat.{w}}
    (p₁ : RingedToposMorphism B₁ B₂) (p₂ : RingedToposMorphism B₂ B₃)
    (pPa : RingedToposMorphism B₁ B₃)
    (σP : RingedToposMorphism.Iso pPa (p₁.comp p₂))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₃))] :
    (ringedToposTotalLeftPullback B₁ B₂ p₁ ⋙ ringedToposTotalLeftPullback B₂ B₃ p₂) ≅
      ringedToposTotalLeftPullback B₁ B₃ pPa := by
  have h1 := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := B₁) (S := B₂) p₁
  have h2 := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := B₂) (S := B₃) p₂
  have hC := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := B₁) (S := B₃) (p₁.comp p₂)
  have hPa := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := B₁) (S := B₃) pPa
  letI := h1.choose
  letI := h2.choose
  letI := hC.choose
  letI := hPa.choose
  letI := h1.choose_spec
  letI := h2.choose_spec
  letI := hC.choose_spec
  letI := hPa.choose_spec
  exact (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} p₁ p₂).symm ≪≫
    (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} σP).symm


end HodgeAtoms.Stack
