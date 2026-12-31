module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_functor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_functor

public section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Under the étale derived module equivalence, the perfect dual of `P` is the derived internal
Hom of `P` into the structure sheaf. -/
@[blueprint "etale_perfect_dual_functor_obj_iso"]
theorem etalePerfectDual_obj_iso (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (P : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    Nonempty ((etaleDerivedModuleEquivalence X hX).functor.obj
        ((etalePerfectDual X hX).obj (op P)).obj.obj ≅
      (ihom ((etaleDerivedModuleEquivalence X hX).functor.obj P.obj.obj)).obj (𝟙_ _)) :=
  ⟨(etaleDerivedModuleEquivalence X hX).counitIso.app _⟩

end HodgeAtoms.Stack
