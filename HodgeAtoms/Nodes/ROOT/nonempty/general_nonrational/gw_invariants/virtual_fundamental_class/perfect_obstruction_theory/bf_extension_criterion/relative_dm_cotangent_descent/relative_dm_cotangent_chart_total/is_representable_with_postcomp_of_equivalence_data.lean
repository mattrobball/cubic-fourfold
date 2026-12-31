module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Representability with a property is preserved by postcomposition with a
strong transformation equipped with an inverse up to isomorphism. -/
@[blueprint "is_representable_with_postcomp_of_equivalence_data"]
theorem isRepresentableWith_postcomp_of_equivalenceData
    {F G G' : SchPseudofunctor.{u}} {P : BaseHomProperty.{u}}
    {f : F ⟶ G} (hf : IsRepresentableWith P f) (e : G ⟶ G') (einv : G' ⟶ G)
    (h1 : e ≫ einv ≅ 𝟙 G) (h2 : einv ≫ e ≅ 𝟙 G') :
    IsRepresentableWith P (f ≫ e) := by
  have equiv (T : AlgebraicGeometry.Scheme.{u}) :
      (einv.app ⟨Opposite.op T⟩).toFunctor.IsEquivalence := by
    let t : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ := ⟨Opposite.op T⟩
    let unit : 𝟭 (G'.obj t) ≅ (einv.app t).toFunctor ⋙ (e.app t).toFunctor :=
      Cat.Hom.toNatIso
        (Iso.mk (h2.inv.as.app t) (h2.hom.as.app t)
          (congrArg (fun m => m.as.app t) h2.inv_hom_id)
          (congrArg (fun m => m.as.app t) h2.hom_inv_id))
    let counit : (e.app t).toFunctor ⋙ (einv.app t).toFunctor ≅ 𝟭 (G.obj t) :=
      Cat.Hom.toNatIso
        (Iso.mk (h1.hom.as.app t) (h1.inv.as.app t)
          (congrArg (fun m => m.as.app t) h1.hom_inv_id)
          (congrArg (fun m => m.as.app t) h1.inv_hom_id))
    exact (CategoryTheory.Equivalence.mk (einv.app t).toFunctor (e.app t).toFunctor
      unit counit).isEquivalence_functor
  refine isRepresentableWith_of_comp_fullyFaithful (f ≫ e) einv ?_ ?_ ?_
  · intro T
    let _ := hf.2.1 T
    let _ := equiv T
    exact isGroupoid_of_reflects_iso (einv.app ⟨Opposite.op T⟩).toFunctor
  · intro T
    let _ := equiv T
    exact ⟨inferInstance, inferInstance⟩
  · exact isRepresentableWith_of_iso
      ((α_ f e einv) ≪≫ Bicategory.whiskerLeftIso f h1 ≪≫ ρ_ f).symm hf

end HodgeAtoms.Stack
