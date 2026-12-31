module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A morphism of DM stacks admits a surjective étale source chart
mapping to any prescribed surjective étale target chart. -/
theorem exists_surjective_etale_chart_span
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) Y)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) q) :
    ∃ (P : Scheme.{u}) (i : StackInGroupoids.Hom (schemeStack P) X)
      (j : StackInGroupoids.Hom (schemeStack P) (schemeStack U)),
      IsRepresentableWith (HoldsViaSome @Etale) i ∧
      IsRepresentableWith (HoldsViaSome @Surjective) i ∧ Nonempty
        (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack P).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
          (i.vcomp φ) (j.vcomp q)) := by
  let B := twoFibreProductStack φ q
  have hB : IsDeligneMumford B :=
    dmStackFibreProduct_isDeligneMumford φ q hX hY (schemeStack_isDeligneMumford U)
  obtain ⟨P, c, hc, hcS⟩ := hB.exists_etale_atlas
  let f : StackInGroupoids.Hom B X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φ q
  let g : StackInGroupoids.Hom B (schemeStack U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ q
  have hf : IsRepresentableWith (HoldsViaSome @Etale) f :=
    twoFiberProductFst_isRepresentableWith_gen φ q (fun T => X.isGroupoid T)
      (fun T => (schemeStack U).isGroupoid T) hq
  have hfS : IsRepresentableWith (HoldsViaSome @Surjective) f :=
    twoFiberProductFst_isRepresentableWith_gen φ q (fun T => X.isGroupoid T)
      (fun T => (schemeStack U).isGroupoid T) hsurj
  let i : StackInGroupoids.Hom (schemeStack P) X := c.vcomp f
  have hi := compositionRepresentableEtale c f hc hf
  have hiS := compositionRepresentableSurjective c f hc hcS hfS
  let η : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (f.vcomp φ) (g.vcomp q) := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} φ q
  have w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack P).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (c.vcomp (f.vcomp φ)) (c.vcomp (g.vcomp q)) :=
    @Bicategory.whiskerLeftIso _ _ (schemeStack P).toSchPseudofunctor
      B.toSchPseudofunctor Y.toSchPseudofunctor c _ _ η
  refine ⟨P, i, c.vcomp g, hi, hiS, ⟨?_⟩⟩
  exact Pseudofunctor.StrongTrans.associator c f φ ≪≫ w ≪≫
    (Pseudofunctor.StrongTrans.associator c g q).symm

end HodgeAtoms.Stack
