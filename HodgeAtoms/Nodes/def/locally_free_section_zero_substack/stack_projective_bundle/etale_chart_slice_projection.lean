module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The slice projection for a representable etale chart: its inverse image is identified
with pullback to the slice site, its structure map is compatible with that identification,
and its module pullback is ordinary restriction of modules to the slice. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_projection"]
theorem chartEtaleSliceProjection {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let R := structureSheafCommRing Y.toSchPseudofunctor
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over Z)),
      ∃ (eEt : rEt.geometric.L ≅
        (etaleTopology Y.toSchPseudofunctor).overPullback (Type (u + 1)) Z),
        (CategoryTheory.Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
            (sheafCompose ((etaleTopology Y.toSchPseudofunctor).over Z)
              (forget CommRingCat.{u + 1})).map rEt.structureMap =
          eEt.hom.app ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj R) ∧
        Nonempty (Sheaf.modulePullback R (R.over Z) rEt ≅
          SheafOfModules.overFunctor (ringCatSheaf R) Z) := by
  obtain ⟨rEt, eEt, tEt, h1, h2, hMod⟩ := sliceProjectionRingedMorphism
    (structureSheafCommRing Y.toSchPseudofunctor)
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }
  exact ⟨rEt, eEt, h1, hMod⟩

end HodgeAtoms.Stack
