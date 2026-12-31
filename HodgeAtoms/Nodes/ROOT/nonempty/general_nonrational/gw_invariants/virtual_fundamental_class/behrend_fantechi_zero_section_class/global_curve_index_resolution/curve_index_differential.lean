module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_twist_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w

/-- For a morphism of small ringed topoi `φ : (Sh(D, K), S) → (Sh(C, J), R)`, this functor
sends a sheaf of `S`-modules `M` to `H¹(Rφ_*(M[0]))`, where `M` is placed in degree zero
before applying the unbounded total derived direct image. -/
def curveFirstDirectImage {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) :
    SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf R) :=
  letI := _root_.Child1 φ
  DerivedCategory.singleFunctor _ 0 ⋙ unboundedTotalDirectImage φ ⋙
    DerivedCategory.homologyFunctor _ 1

/-- For a morphism of small ringed topoi `φ : (Sh(D, K), S) → (Sh(C, J), R)`,
let `e : F ⟶ V` be the twisted evaluation determined by the `S`-modules `L` and `V`
and the exponent `N`. With `H = ker e` and kernel inclusion `ι : H ⟶ F`,
the index differential is `R¹φ_*(ι) : R¹φ_* H ⟶ R¹φ_* F` in sheaves of `R`-modules,
where `R¹φ_*` is `curveFirstDirectImage φ`. -/
@[blueprint "curve_index_differential", no_expose]
def curveIndexDifferential {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    (L V : SheafOfModules.{w} (ringCatSheaf S)) (N : ℕ) :=
  (curveFirstDirectImage φ).map (kernel.ι (curveTwistEvaluation φ L V N))

end HodgeAtoms.Stack
