module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StackProjNativeComparison

variable (Y : StackInGroupoids.{u}) (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {ρ : ℕ} (hF : EtaleModuleHasRank F ρ)

/-- The native comparison isomorphism `a.base^* E_x ≅ E_{x'}` for an arrow
`a : x' ⟶ x` in the big site of a Deligne–Mumford stack. -/
def stackProjNativeComparison
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (FiniteLocallyFreeSheaf.pullback a.base).obj
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)) ≅
      projectiveBundleTestModule hY F hF (projectiveBundlePoint x') :=
  let E := projectiveBundleTestModule hY F hF (projectiveBundlePoint x)
  let c := projectiveBundleNativeComparison hY F hF a
  ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base E) ≪≫ c)

/-- The native transition on underlying modules is the native comparison after the
identification of the two pullback functors. -/
@[blueprint "native_test_module_transition_underlying"]
theorem stackProjNativeComparison_hom_hom
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (stackProjNativeComparison Y hY F hF a).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x))) ≫
      (projectiveBundleNativeComparison hY F hF a).hom := by
  rfl

end StackProjNativeComparison

end HodgeAtoms.Stack
