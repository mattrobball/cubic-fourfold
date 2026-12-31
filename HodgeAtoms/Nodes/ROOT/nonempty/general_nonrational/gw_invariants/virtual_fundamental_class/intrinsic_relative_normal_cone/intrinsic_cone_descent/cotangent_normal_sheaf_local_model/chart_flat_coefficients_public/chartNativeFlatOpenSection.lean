module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end




/-- The canonical section of the pulled-back module over a flat test that
represents the given open, obtained by pulling back the section along the
open immersion. -/
def chartNativeFlatOpenSection {U U' : Scheme.{0}} (h : U' = U) (W : Over U')
    (N : QuasicoherentSheaf U) (V : U.Opens) (o : IsOpenImmersion W.hom)
    (range : HEq W.hom.opensRange V) (s : N.obj.val.obj (op V)) :
    (Scheme.Modules.bigPresheaf (h.symm ▸ N : QuasicoherentSheaf U').obj).obj (op W) := by
  subst U'
  have hV : (⊤ : W.left.Opens) ≤ W.hom ⁻¹ᵁ V := by
    intro x _
    have hr : W.hom.opensRange = V := eq_of_heq range
    rw [← hr]
    exact ⟨x, rfl⟩
  exact Scheme.Hom.pullbackSectionsLE W.hom N.obj V ⊤ hV s






end HodgeAtoms.Stack
