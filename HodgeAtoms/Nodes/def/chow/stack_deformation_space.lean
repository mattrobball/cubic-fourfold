module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.def.chow.deformation_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A deformation to the normal cone of a closed immersion over a scheme. The scheme
deformation to the normal cone of the pulled-back immersion represents its pullback to
each étale scheme chart, compatibly with the parameter. -/
@[blueprint "stack_deformation_space"]
structure StackDeformationSpace {B : Scheme.{u}} {W Z : StackOver B} (w : StackOver.Hom W Z) where
  centreClosed : IsClosedImmersion w.left
  total : StackOver B
  projection : StackOver.Hom total Z
  parameter : StackInGroupoids.Hom total.X (schemeStack 𝔸(PUnit.{u + 1}; B))
  parameter_over :
    parameter.vcomp (schemeStackMap (𝔸(PUnit.{u + 1}; B) ↘ B)) = total.toBase
  zero : ClosedSubstack total.X
  zero_isFibre : IsTwoCartesian (zero.toStackOver total).toBase (zero.inclusionOver total).left
    (schemeStackMap (AffineSpace.homOfVector (𝟙 B) fun _ => 0)) parameter
  zeroProjection : StackOver.Hom (zero.toStackOver total) W
  zeroProjection_comm :
    let f : (zero.toStackOver total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      zeroProjection.left.vcomp w.left
    let g : (zero.toStackOver total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      (zero.inclusionOver total).left.vcomp projection.left
    Nonempty (f ≅ g)
  chart (T : Over B) (t : StackOver.Hom (schemeOverStack T) Z)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) t.left)
      (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
      (j : StackInGroupoids.Hom (schemeStack U) W.X)
      (_ : IsTwoCartesian j (schemeStackMap i) w.left t.left) :
    let d := Scheme.IdealSheafData.deformationSpace i.ker
    ∃ a : StackInGroupoids.Hom (schemeStack d.left) total.X,
      IsTwoCartesian a
        (schemeStackMap (d.hom ≫ (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)))
        projection.left t.left ∧
      a.vcomp parameter = schemeStackMap (d.hom ≫ AffineSpace.map PUnit.{u + 1} T.hom)

end HodgeAtoms.Stack
