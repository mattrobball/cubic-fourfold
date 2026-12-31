module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.postcomposition_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Postcomposing a relative Čech étale lift with a morphism over `X` gives a lift of the
target, with composite map and induced isomorphism. -/
@[blueprint "HodgeAtoms.Stack.relativeCechEtaleLiftPostcompose"]
def relativeCechEtaleLiftPostcompose (hX : IsDeligneMumford X)
    {U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (k : V ⟶ W) (p : relativeCechEtaleLift hS f hf a U V) :
    relativeCechEtaleLift hS f hf a U W :=
  let U₀ : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1}
          (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj
          U.obj.right)).toSchPseudofunctor :=
    ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
      (isEtaleSpaceHom_iff _).1 U.property⟩
  let q := (sectionPairPostcomposition (relativeCechSourceAugmentation hS f hf a U.obj.right) k hX
    (algebraicSpace_isDeligneMumford _)).hom.app (Opposite.op U₀) ⟨p.liftedMap, p.comparison.symm⟩
  relativeCechEtaleLift.mk q.1 q.2.symm

end HodgeAtoms.Stack
