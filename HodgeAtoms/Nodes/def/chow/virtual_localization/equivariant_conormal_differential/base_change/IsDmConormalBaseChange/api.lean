module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The transpose of a conormal base-change map, evaluated at the class of a section `x` and at a
point `a` of the inverse image, is the class of the image `x'` of `x`. -/
theorem IsDmConormalBaseChange.app_dmConormalClass {F X F' X' : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)}
    {θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF'}
    (hθ : IsDmConormalBaseChange hF hX hF' hX' i f g i' c θ)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V'))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
    (x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V'))
    (hx : dmConormalKernelInclusion i' hX' hF' V' x' =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
        (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) a
        (dmConormalKernelInclusion i hX hF V x)) :
    dmEvaluateDirectImage g hF hF' _ a
        (((dmModulePullbackAdj g hF hF').homEquiv _ _ θ).val.app (op V)
          (dmConormalClass i hX hF V x)) =
      dmConormalClass i' hX' hF' V' x' :=
  hθ V V' a x x' hx

/-- A map is the conormal base-change map as soon as it takes classes to classes. -/
theorem isDmConormalBaseChange_of_app_dmConormalClass {F X F' X' : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)}
    {θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF'}
    (h : ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
        ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op V'))
      (x : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
      (x' : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V')),
      dmConormalKernelInclusion i' hX' hF' V' x' =
        cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) a
          (dmConormalKernelInclusion i hX hF V x) →
      dmEvaluateDirectImage g hF hF' _ a
          (((dmModulePullbackAdj g hF hF').homEquiv _ _ θ).val.app (op V)
            (dmConormalClass i hX hF V x)) =
        dmConormalClass i' hX' hF' V' x') :
    IsDmConormalBaseChange hF hX hF' hX' i f g i' c θ :=
  h

end HodgeAtoms
