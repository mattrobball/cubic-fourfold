module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.relative_diagonal_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

local notation "RepEt" => IsRepresentableWith (HoldsViaSome @Etale)

/-- If `b` and `a ≫ b` are representable étale, then so is `a`. Pull back the relative diagonal
of `b` along `a` to get the graph of `a`, then project to the second factor. -/
@[blueprint "representable_etale_cancellation"]
theorem isRepresentableEtale_of_comp {A B H : SchPseudofunctor.{u}}
    (a : A ⟶ B) (b : B ⟶ H) (hb : RepEt b) (hab : RepEt (a ≫ b)) : RepEt a := by
  have hA := ((isRepresentableWith_iff _).mp hab).1
  have hB := ((isRepresentableWith_iff _).mp hb).1
  let δ := relativeStackDiagonal.{u, u + 1} b
  obtain ⟨e₁, e₂, -⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} b b B).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  have h₁ : δ ≫ fst.{u + 1, u} b b ≅ 𝟙 B := e₁
  have h₂ : δ ≫ snd.{u + 1, u} b b ≅ 𝟙 B := e₂
  obtain ⟨m, -, hm, ⟨hfst⟩, -⟩ := repEtale_twoFiberProduct_lift a δ
    (isRepresentableEtale_relativeStackDiagonal hb) h₂ hB hA
  let s := snd.{u + 1, u} (𝟙 B) a
  have hs : ∀ x, (s.app x).toFunctor.IsEquivalence := by
    intro x
    have : ((𝟙 B : B ⟶ B).app x).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 (B.obj x)).IsEquivalence
    exact isEquivalence_snd_app.{u + 1, u} (𝟙 B) a x
  let E := s.equivalenceOfIsEquivalence
  have hu : 𝟙 A ≅ E.inv ≫ s := by
    rw [← Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom s]
    exact E.counit.symm
  have hp := isRepresentableEtale_twoFiberProduct_fst hab hB b
  have he := compositionRepresentableEtale _ _ hm hp
  have hi : m ≫ fst.{u + 1, u} b (a ≫ b) ≅ s ≫ a :=
    hfst ≪≫ Bicategory.whiskerLeftIso _ h₁ ≪≫ (ρ_ _) ≪≫
      (ρ_ _).symm ≪≫ (iso.{u + 1, u} (𝟙 B) a)
  have ht := (isRepresentableWith_of_iso hi he).comp_equivalence E.symm
  exact isRepresentableWith_of_iso
    ((α_ E.inv s a).symm ≪≫ Bicategory.whiskerRightIso hu.symm a ≪≫ (λ_ a)) ht

end HodgeAtoms.Stack
