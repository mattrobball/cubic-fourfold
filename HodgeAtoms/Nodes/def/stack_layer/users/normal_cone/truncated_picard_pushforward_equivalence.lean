module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_equivalence_of_kernel_cokernel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Good truncation of a quasi-isomorphism induces an additive equivalence
of the quotient diagrams. -/
@[blueprint "truncated_picard_pushforward_equivalence"]
theorem truncatedPicardPushforward_isEquivalence
    (T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}))
    (W : MorphismProperty (@CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _))
    (hT : T = transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
    (hW : W = (by
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      exact HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (.up ℤ))) :
    ∀ {K L} (f : K ⟶ L), W f →
    ∀ (g : (PicardStackDiagram.ofArrow J (T.obj K)).Hom
        (PicardStackDiagram.ofArrow J (T.obj L))
        (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L))),
      IsAdditiveQuotientPushforward J (T.map f) g → PicardStackDiagram.IsEquivalence g := by
  intro K L f hf g hg
  have hkerCoker := truncatedPicardPushforward_kernel_cokernel_iso (hA := hA)
    T W (by rw [hT]; congr 1 <;> first | exact Subsingleton.elim _ _ | exact proof_irrel_heq _ _) hW f hf
  have h1 : IsIso (Limits.kernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right ((T.map f).w).symm) := by
    convert hkerCoker.1 using 2 <;> exact Subsingleton.elim _ _
  have h2 : IsIso (Limits.cokernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right (T.map f).w) := by
    convert hkerCoker.2 using 2 <;> exact Subsingleton.elim _ _
  exact additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso
    (J := J) (sq := T.map f) h1 h2 g hg

end HodgeAtoms.Stack
