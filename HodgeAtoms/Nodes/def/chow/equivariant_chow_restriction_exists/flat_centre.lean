module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The Cartesian model over the new test is properly equivalent to the new
centre, compatibly with projection to the test. -/
theorem refinedGysin_flat_centre {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ Z₁ U U₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hU : IsSeparatedDMFiniteType U) (hU₁ : IsSeparatedDMFiniteType U₁)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z₁ Y₁) (d : ℕ)
    (p : StackOver.Hom Z₁ Z)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left)))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (r : StackOver.Hom U₁ U) (hr : IsFlatMorphismDMStacks r.left)
    (hrn : IsPureRelativeDimensionDMStacks r.left n)
    (b : StackOver.Hom U₁ Z₁) (s : StackOver.Hom U Z)
    (hcart : IsTwoCartesian r.left b.left s.left p.left)
    (f : StackOver.Hom (StackOver.twoFibreProduct g i) U)
    (hf : f.left.IsFiberwiseEquiv)
    (hf' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU f)
    (h₂ : Nonempty (@Iso ((StackOver.twoFibreProduct g i).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.left.vcomp s.left) (StackOver.twoFibreProductFst g i).left)) :
    ∃ (e : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) U₁)
      (_he' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁) hU₁ e),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp b.left) (StackOver.twoFibreProductFst g₁ i₁).left) := by
  obtain ⟨q, hsq, _⟩ := exists_cartesian_change_of_centre i i₁ g g₁ p v v' hbase hg
  obtain ⟨θ⟩ := h₂
  have h := isTwoCartesian_of_iso_top_bot (Iso.refl _) θ.symm (isTwoCartesian_swap hsq)
  have hc := isTwoCartesian_postcomp_left_of_equiv (e := f.left) (bot' := s.left) h
    (fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hf V.as.unop) rfl
  obtain ⟨e, he, ⟨j, hj⟩, _⟩ := exists_equiv_over_of_isTwoCartesian
    (q.left.vcomp f.left) (StackOver.twoFibreProductFst g₁ i₁) r.left b
    (isTwoCartesian_swap hc) hcart
  exact ⟨e, (equiv_isProper_flat_pureDimensionZero
    (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁) hU₁ e he).1, he,
    nonempty_iso_of_modification_isIso j hj⟩

end HodgeAtoms.Stack
