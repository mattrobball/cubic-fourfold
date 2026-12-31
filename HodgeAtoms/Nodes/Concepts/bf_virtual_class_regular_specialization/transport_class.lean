module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Transport of the class does not require the chosen equivalence over the
original bundle to preserve a linear marking. The closed base map forces the
triangle over the new base to commute. -/
theorem regularSpecialization_transportClass {K : Type} [Field K]
    {X X' V P W : StackOver (Spec (CommRingCat.of K))}
    (hX' : IsSeparatedDMFiniteType X') (hP : IsSeparatedDMFiniteType P)
    (hW : IsSeparatedDMFiniteType W)
    (g : StackOver.Hom X' X) (hg : IsClosedImmersion g.left)
    (π : StackOver.Hom V X) (s : StackOver.Hom P V) (t : StackOver.Hom W V)
    (q : StackOver.Hom P X') (r : StackOver.Hom W X')
    (hs : IsTwoCartesian s.left q.left π.left g.left)
    (ht : IsTwoCartesian t.left r.left π.left g.left)
    (φ : StackOver.Hom W P) (he : φ.left.IsFiberwiseEquiv)
    (ε : @Iso _ Pseudofunctor.StrongTrans.homCategory (φ.left.vcomp s.left) t.left)
    (n : ℕ) (hq : IsFlatMorphismDMStacks q.left) (hr : IsFlatMorphismDMStacks r.left)
    (dq : IsPureRelativeDimensionDMStacks q.left n)
    (dr : IsPureRelativeDimensionDMStacks r.left n)
    (k : ℤ) (z : rationalChowGroup X'.X k) (R : ClosedSubstack P.X)
    (hz : rationalChowFlatPullback hW hX' r hr n dr k z =
      closedSubstackFundamentalChowClass W hW (R.inverseImage φ.left) (k + n)) :
    rationalChowFlatPullback hP hX' q hq n dq k z =
      closedSubstackFundamentalChowClass P hP R (k + n) := by
  classical
  obtain ⟨a⟩ := hs.twoCell
  obtain ⟨b⟩ := ht.twoCell
  have ff : ∀ S, (g.left.app S).toFunctor.FullyFaithful := by
    rintro ⟨⟨S⟩⟩
    obtain ⟨hf, hfull⟩ := isClosedImmersion_fibrewise_fullyFaithful g.left hg S
    exact Functor.FullyFaithful.ofFullyFaithful _
  have paste {A B C D E : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (l : A ⟶ B) (u : B ⟶ C) (v : B ⟶ D) (w : D ⟶ E) (m : C ⟶ E)
      (t' : A ⟶ D) (r' : A ⟶ C)
      (h₁ : v ≫ w ≅ u ≫ m) (h₂ : t' ≫ w ≅ r' ≫ m) (h₃ : l ≫ v ≅ t') :
      (l ≫ u) ≫ m ≅ r' ≫ m :=
    (α_ l u m) ≪≫ Bicategory.whiskerLeftIso l h₁.symm ≪≫
      (α_ l v w).symm ≪≫ Bicategory.whiskerRightIso h₃ w ≪≫ h₂
  obtain ⟨e⟩ := cancel_fullyFaithful_iso (φ.left.vcomp q.left) r.left g.left ff
    (paste φ.left q.left s.left π.left g.left t.left r.left a b ε)
  obtain ⟨ψ, _, ⟨cellψφ⟩, ⟨cellφψ⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv φ he
  obtain ⟨hf, df, bij⟩ := flatPullback_bijective_of_mutualTwoIso hW hP φ ψ cellφψ cellψφ
  obtain ⟨hc, dc, hcomp⟩ := rationalChowFlatPullback_comp_zero hW hP hX' φ q hf hq n df dq
  let c : StackOver.Hom W X' :=
    Over.homMk (φ.left ≫ q.left) (by rw [Category.assoc, Over.w q, Over.w φ])
  have hiso := LinearMap.congr_fun (dmFlatPullbackIsoInvariance hW hX' c r e hc hr n dc dr k) z
  apply (bij (k + n)).1
  rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hW hP φ hf df R]
  have hinj {i j : ℤ} (h : i = j) :
      Function.Injective (rationalChowReindex (X := W.X) h) := by
    subst j
    intro x y hxy
    rwa [rationalChowReindex_rfl, rationalChowReindex_rfl] at hxy
  apply hinj (Int.add_zero (k + n))
  rw [← hcomp k z]
  exact (hiso.trans hz).trans (closedSubstackFundamentalChowClass_reindex hW (R.inverseImage φ.left) (Int.add_zero (k + (n : ℤ)))).symm

end HodgeAtoms.Stack
