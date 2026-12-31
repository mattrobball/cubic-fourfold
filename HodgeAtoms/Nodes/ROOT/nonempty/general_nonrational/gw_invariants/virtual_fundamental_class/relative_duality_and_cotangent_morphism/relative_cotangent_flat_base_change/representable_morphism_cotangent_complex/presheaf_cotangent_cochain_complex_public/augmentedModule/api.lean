module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf

public noncomputable section
open CategoryTheory Opposite PresheafOfModulesOfCommRing
open PresheafOfModulesOfCommRing.DifferentialsConstruction
namespace HodgeAtoms.Stack.PresheafCotangent
universe w

/-- Maps out of the augmented module correspond to derivations into the
target with its scalar action restricted along the augmentation. -/
theorem augmentedModule_derivationEquiv {C : Type w} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} {φ : A ⟶ B}
    (P : Over (Under.mk φ)) (M : PresheafOfModulesOfCommRing.{w} B) :
    let N := (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
      (R := B ⋙ forget₂ CommRingCat RingCat.{w})
      (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj M
    ∃ e : (augmentedModule P ⟶ M) ≃ Derivation' N P.left.hom,
      ∀ (f : augmentedModule P ⟶ M) (V : Cᵒᵖ) (x : P.left.right.obj V),
        (e f).d x = f.app V (generator P V x) := by
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{w})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))
  refine ⟨(adj.homEquiv _ M).trans ((isUniversal' P.left.hom).homEquiv _), ?_⟩
  intro f V x
  rw [Equiv.trans_apply, Derivation.Universal.homEquiv_apply, Adjunction.homEquiv_unit]
  rfl

end HodgeAtoms.Stack.PresheafCotangent
