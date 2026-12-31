module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_bundle_base_change_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_tautological_line

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Segre expression `q_* (c_1(L)^e ∩ q^* γ)` commutes with flat pullback along the bottom map
of a 2-Cartesian square, for a line `M` on the pulled-back stack isomorphic to the pullback of
`L`. -/
theorem segreExpression_flatPullback
    {K : Type u} [Field K]
    {Y Y' P P' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y') (n d : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (hp : IsProperMorphismDMStacks hP hY p) (hp' : IsProperMorphismDMStacks hP' hY' p')
    (hpf : IsFlatMorphismDMStacks p.left) (hpd : IsPureRelativeDimensionDMStacks p.left d)
    (hpf' : IsFlatMorphismDMStacks p'.left) (hpd' : IsPureRelativeDimensionDMStacks p'.left d)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (M : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) M]
    (hBase : ∃ gp : StackOver.Hom P' P, IsTwoCartesian gp.left p'.left p.left g.left ∧
      Nonempty (rationalSectionPullbackTarget gp.left hP'.1 hP.1 L ≅ M))
    (m : ℤ) (e : ℕ) {a b : ℤ} (ha : m + (d : ℤ) - (e : ℤ) = a)
    (hb : m + (n : ℤ) + (d : ℤ) - (e : ℤ) = b) (hab : a + (n : ℤ) = b)
    (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X) hab)
      (rationalChowFlatPullback hY' hY g hg n hgn a
        (cast (congrArg (rationalChowGroup Y.X) ha)
          (chowProperPushforward K _ hP hY p hp (firstChernChowOperationIter P hP L e (m + (d : ℤ))
            (rationalChowFlatPullback hP hY p hpf d hpd m γ))))) =
    cast (congrArg (rationalChowGroup Y'.X) hb)
      (chowProperPushforward K _ hP' hY' p' hp'
        (firstChernChowOperationIter P' hP' M e (m + (n : ℤ) + (d : ℤ))
          (rationalChowFlatPullback hP' hY' p' hpf' d hpd' (m + (n : ℤ))
            (rationalChowFlatPullback hY' hY g hg n hgn m γ)))) := by
  obtain ⟨gp, hsq, ⟨θ⟩⟩ := hBase
  obtain ⟨hf, hd⟩ := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hY' hP g p hg n hgn
  obtain ⟨hgpf, hgpd⟩ := segreCartesianFlat hP' hP hY' hY p g gp p' hsq n hf hd
  subst ha
  have h₁ := segreCapBaseChange hY hY' hP hP' g p p' gp n hg hgn hp hp' hgpf hgpd hsq L M θ e
    (m + (d : ℤ)) (rationalChowFlatPullback hP hY p hpf d hpd m γ)
  have h₂ := openImmersionFlatPullback_baseChange Y Y' P P' hY hY' hP hP' g p p' gp n d hg hgn
    hgpf hgpd hpf hpd hpf' hpd' hsq m γ
  have key : ∀ {j k : ℤ} (h : j = k) (w : rationalChowGroup P'.X j) (w' : rationalChowGroup P'.X k)
      (x : rationalChowGroup Y'.X (m + (d : ℤ) - (e : ℤ) + (n : ℤ)))
      (hj : m + (d : ℤ) - (e : ℤ) + (n : ℤ) = j - (e : ℤ)) (hk : k - (e : ℤ) = b),
      cast (congrArg (rationalChowGroup P'.X) h) w = w' →
      cast (congrArg (rationalChowGroup Y'.X) hj) x = chowProperPushforward K _ hP' hY' p' hp'
        (firstChernChowOperationIter P' hP' M e j w) →
      cast (congrArg (rationalChowGroup Y'.X) hab) x =
        cast (congrArg (rationalChowGroup Y'.X) hk) (chowProperPushforward K _ hP' hY' p' hp'
          (firstChernChowOperationIter P' hP' M e k w')) := by
    intro j k h w w' x hj hk hw hx
    subst h
    subst hk
    subst hw
    exact hx
  exact key (by omega) _ _ _ (by omega) hb h₂ h₁

end HodgeAtoms.Stack
