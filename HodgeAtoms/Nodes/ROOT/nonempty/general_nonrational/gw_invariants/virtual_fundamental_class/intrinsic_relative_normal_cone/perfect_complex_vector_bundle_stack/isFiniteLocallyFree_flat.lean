module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A zero object is flat. -/
@[blueprint "isZero_flat"]
theorem isZero_flat
    (R : Sheaf J CommRingCat.{w})
    (X : SheafOfModules.{w} (ringCatSheaf R)) (hX : IsZero X) : Flat R X := by
  have hz : ∀ Y, IsZero ((MonoidalCategory.tensorLeft X).obj Y) := fun Y => by
    rw [IsZero.iff_id_eq_zero]
    have h : 𝟙 ((MonoidalCategory.tensorLeft X).obj Y) =
        MonoidalCategoryStruct.whiskerRight (𝟙 X) Y :=
      (MonoidalCategory.id_whiskerRight X Y).symm
    rw [h, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
  refine ⟨⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩,
    ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩⟩
  · exact { lift := fun _ => 0
            fac := fun _ _ => (hz _).eq_of_tgt _ _
            uniq := fun _ _ _ => (hz _).eq_of_tgt _ _ }
  · exact { desc := fun _ => 0
            fac := fun _ _ => (hz _).eq_of_src _ _
            uniq := fun _ _ _ => (hz _).eq_of_src _ _ }

/-- A finite locally free sheaf of modules is flat, in the sense of [node:`unbounded_flat_k_flat_resolutions.flat`]: left tensoring with it is exact. -/
@[blueprint "isFiniteLocallyFree_flat"]
theorem isFiniteLocallyFree_flat
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    Flat R M := by
  letI : M.IsLocallyFree := hM.1
  letI : M.IsFinitePresentation := hM.2
  haveI : IsIso (TauCeti.dualTensorIhom M) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree R M hM
  letI : ExactPairing ((ihom M).obj (𝟙_ _)) M :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  letI : ExactPairing M ((ihom M).obj (𝟙_ _)) :=
    BraidedCategory.exactPairing_swap _ _
  let adj₁ := tensorLeftAdjunction ((ihom M).obj (𝟙_ _)) M
  let adj₂ := tensorLeftAdjunction M ((ihom M).obj (𝟙_ _))
  haveI : (tensorLeft M).IsLeftAdjoint := Adjunction.isLeftAdjoint adj₁
  haveI : (tensorLeft M).IsRightAdjoint := Adjunction.isRightAdjoint adj₂
  exact ⟨inferInstance, inferInstance⟩

end CategoryTheory.Sheaf
