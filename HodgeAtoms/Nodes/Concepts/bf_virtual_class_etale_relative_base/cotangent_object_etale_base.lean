module

public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory

/-- For a representable étale base change `h : S' → S`, compatible with `f : X → S` and
`f' : X → S'` through the 2-cell `e`, the descended relative cotangent objects of any
presentations `A`, `A'` are isomorphic. The isomorphism is the inverse identity-pullback
transport followed by the descended cotangent comparison, which is invertible because `h` is
representable étale. -/
theorem cotangentObject_etaleBase_iso
    {X S S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : StackInGroupoids.Hom X S) (f' : StackInGroupoids.Hom X S')
    (h : StackInGroupoids.Hom S' S)
    (e : ((𝟙 X : StackInGroupoids.Hom X X) ≫ f :
      X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ f' ≫ h)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f') :
    Nonempty (A.cotangentObject hX hS ≅ A'.cotangentObject hX hS') := by
  let κ : (dmStackDerivedPullback (𝟙 X) hX hX).obj (A.cotangentObject hX hS) ⟶
      A'.cotangentObject hX hS' :=
    (RelativeDmCotangentDescent hX hX hS hS' f f' (𝟙 X) h e A A').val
  have hIso : IsIso κ :=
    relativeDmCotangent_etaleBase_isIso hX hS hS' f f' h e etale A A'
  let idIso := dmDerivedPullbackIdentityIso X hX
  exact ⟨(idIso.app (A.cotangentObject hX hS)).symm ≪≫ asIso κ⟩

/-- Slice-model form of `cotangentObject_etaleBase_iso`: the comparison for the 2-cell pasted
from the base change 2-cell `e` and the slice equivalence `eSlice`. -/
theorem cotangentObject_etaleBase_iso_slice
    {S : Scheme.{0}} {X B B' : StackOver S}
    (hB : IsAlgebraicStack B.X) (hB' : IsAlgebraicStack B'.X)
    (p : StackOver.Hom X B) (p' : StackOver.Hom X B')
    (i : StackInGroupoids.Hom B'.X B.X)
    (e : ((𝟙 X.X : StackInGroupoids.Hom X.X X.X) ≫ p.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (hM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (eSlice : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation (eSlice.hom ≫ p.left))
    (A' : RelativeDmCotangentPresentation (eSlice.hom ≫ p'.left)) :
    Nonempty (A.cotangentObject hM hB ≅ A'.cotangentObject hM hB') := by
  let M := StackOver.ofSlice F hF hStk
  let f : M.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := eSlice.hom ≫ p.left
  let f' : M.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor := eSlice.hom ≫ p'.left
  let mapCell : (𝟙 M.X.toSchPseudofunctor) ≫ f ≅ f' ≫ i :=
    (Bicategory.leftUnitor (a := M.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) f) ≪≫
      (Bicategory.whiskerLeftIso eSlice.hom
        (Bicategory.leftUnitor (a := X.X.toSchPseudofunctor)
          (b := B.X.toSchPseudofunctor) p.left).symm) ≪≫
      Bicategory.whiskerLeftIso eSlice.hom e ≪≫
      (Bicategory.associator eSlice.hom p'.left i).symm
  let κ : (dmStackDerivedPullback (𝟙 M.X) hM hM).obj (A.cotangentObject hM hB) ⟶
      A'.cotangentObject hM hB' :=
    (RelativeDmCotangentDescent hM hM hB hB' f f' (𝟙 M.X) i mapCell A A').val
  have hIso : IsIso κ :=
    relativeDmCotangent_etaleBase_isIso hM hB hB' f f' i mapCell etale A A'
  let idIso := dmDerivedPullbackIdentityIso M.X hM
  exact ⟨(idIso.app (A.cotangentObject hM hB)).symm ≪≫ asIso κ⟩

end HodgeAtoms.Stack
