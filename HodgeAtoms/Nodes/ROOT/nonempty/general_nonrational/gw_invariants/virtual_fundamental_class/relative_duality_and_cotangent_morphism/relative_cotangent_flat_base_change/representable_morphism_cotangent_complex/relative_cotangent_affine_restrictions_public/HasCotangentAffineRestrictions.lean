module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

open scoped Pseudofunctor.StrongTrans
open AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)


/-- The quasi-coherence, nonpositive degrees, and full affine comparisons of a candidate
relative cotangent complex. The affine source is étale over the base-changed source. -/
@[blueprint "relative_cotangent_affine_restrictions"]
def HasCotangentAffineRestrictions
    {S X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (L : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) : Prop :=
  L.IsLE 0 ∧
  (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj L)) ∧
  ∀ (V : Scheme.{u}) (A : CommRingCat.{u}) (eV : V ≅ Spec A)
    (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (U : Scheme.{u}) (R : CommRingCat.{u}) (eU : U ≅ Spec R)
    (hU : IsDeligneMumford (schemeStack U))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))]
    (a : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f v))
    (_ : IsRepresentableWith (HoldsViaSome @Etale) a)
    (g : U ⟶ V)
    (_ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)))),
    Nonempty ((dmStackDerivedPullback (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) hX hU).obj L ≅
      dmEtaleCotangentComplex (schemeStackMap g) hU
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))

end HodgeAtoms.Stack
