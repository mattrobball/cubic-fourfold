module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_transport_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.plain_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The projection-preserving equivalence from the base-changed cut to
the original cut pushes the refined Gysin class to the original class. -/
theorem bigJFixed_pullback_cut
    {Y' Y Z Y₁' Y₁ : StackOver (Spec (CommRingCat.of ℂ))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z Y₁) (d : ℕ)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : g₁.left.vcomp v.left = g.left)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left) :
    let Q₁ := StackOver.twoFibreProduct g₁ i₁
    let Q := StackOver.twoFibreProduct g i
    let π₁ := StackOver.twoFibreProductFst g₁ i₁
    let π := StackOver.twoFibreProductFst g i
    let hQ₁ := twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁
    let hQ := twoFibreProduct_dmFiniteType hY' hY hZ i g
    ∃ e : StackOver.Hom Q₁ Q, e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso (Q₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp π.left) π₁.left) ∧
      ∃ he : IsProperMorphismDMStacks hQ₁ hQ e, ∀ (a : ℤ) (x : rationalChowGroup Z.X a),
        chowProperPushforward ℂ (a - d) hQ₁ hQ e he (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ a x) =
          refinedGysin hY' hY hZ i g d hi a x := by
  intro Q₁ Q π₁ π hQ₁ hQ
  let y : StackOver.Hom Q₁ Y' :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of ℂ)))) inferInstance _ _ _
      (StackOver.twoFibreProductSnd g₁ i₁) v'
  have sq : IsTwoCartesian y.left π₁.left i.left g.left :=
    isTwoCartesian_paste_left hbase (isTwoCartesian_swap (twoFibreProduct_cartesian g₁ i₁)) rfl hg.symm
  obtain ⟨e, he, hπ, _⟩ := bigJFixed_cartesian_compare π₁ y π (StackOver.twoFibreProductSnd g i)
    (isTwoCartesian_swap sq) (twoFibreProduct_cartesian g i)
  have hp := (equiv_isProper_flat_pureDimensionZero hQ₁ hQ e he).1
  refine ⟨e, he, hπ, hp, fun a x => ?_⟩
  let r : Q.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := π.left
  have H := bigJFixed_diagonal_transport_eq hY' hY hY₁' hY₁ hZ hQ i i₁ g g₁ d v v' hv l hl
    hbase ⟨eqToIso hg⟩ hi hi₁ π e (𝟙 Q.toOver) he (StackInGroupoids.Hom.isFiberwiseEquiv_id Q.X)
    hp (dmStackProperIdentity Q hQ) hπ ⟨λ_ r⟩ a x
  rw [(chowProperPushforward_id ℂ (a - d) hQ).2] at H
  exact H

end HodgeAtoms.Stack
