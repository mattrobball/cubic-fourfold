module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- The descended cotangent comparison is the adjoint mate of its defining
composite on the total sites. -/
theorem ringedToposCotangentDescendedMap_apply :
    ringedToposCotangentDescendedMap ε ε' η p q F F' e d =
      let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
      let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
      let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)
      let K := ringedToposCotangentComplex.{w} F
      let K' := ringedToposCotangentComplex.{w} F'
      let θ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p e
      let γ := ringedToposCotangentBaseChange.{w} F F' q p d
      (A'.homEquiv ((ringedToposTotalLeftPullback R R' η).obj L) K')
        (θ.hom.app L ≫ (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫ γ) := by
  rfl

/-- When the derived unit for `ε′` and the derived counit for `ε` are invertible
on the relevant complexes, the descended cotangent comparison is induced by an
isomorphism from the pullback of the descended source object. -/
theorem ringedToposCotangentDescendedMap_sourceIso
    (hu : IsIso ((derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj.unit.app
      ((ringedToposTotalLeftPullback R R' η).obj
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)))))
    (hc : IsIso ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} F))) :
    ∃ i : (ringedToposTotalLeftPullback R R' η).obj
          ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ≅
        (unboundedTotalDirectImage ε').obj
          ((ringedToposTotalLeftPullback B B' p).obj (ringedToposCotangentComplex.{w} F)),
      i.hom ≫ (unboundedTotalDirectImage ε').map
          (ringedToposCotangentBaseChange.{w} F F' q p d) =
        ringedToposCotangentDescendedMap ε ε' η p q F F' e d := by
  let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
  let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
  let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)
  let K := ringedToposCotangentComplex.{w} F
  let K' := ringedToposCotangentComplex.{w} F'
  let θ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p e
  let γ := ringedToposCotangentBaseChange.{w} F F' q p d
  let M := (ringedToposTotalLeftPullback R R' η).obj L
  let Fp := ringedToposTotalLeftPullback B B' p
  letI : IsIso (A.counit.app K) := hc
  let m := θ.hom.app L ≫ Fp.map (A.counit.app K)
  have hm : IsIso m := by
    dsimp only [m]
    infer_instance
  rw [ringedToposCotangentDescendedMap_apply]
  exact adjunctionIsoWithEndpointTransport A' m γ hu hm rfl rfl _ _
    (Category.id_comp _)
    ((Category.id_comp _).trans
      (congrArg (A'.homEquiv M K')
        (Category.assoc (θ.hom.app L) (Fp.map (A.counit.app K)) γ).symm))

end DescendedMapApply

end HodgeAtoms.Stack
