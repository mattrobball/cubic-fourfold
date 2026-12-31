module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_cycle_map_comp
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_eq_two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of the generator flat base-change identity along the comparison
equivalence from a 2-Cartesian apex to the canonical 2-fibre product: for an
integral closed substack `W` of `P` of dimension `k`, pushforward along `p'`
of the flat pullback of `[W]` along `gp` equals pushforward along the second
projection of the flat pullback of `[W]` along the first projection, for the
canonical data derived in the proof. The pullback side is composition of flat
pullbacks along `e` and the first projection, identified with pullback along
`gp` by 2-isomorphism invariance; the pushforward side is
`cyclePushforward_comp_eq_of_iso` for `e` followed by the second projection
versus the identity followed by `p'`, combined with cycle-level cancellation
of pushforward after pullback along the equivalence `e`. -/
@[blueprint "cycle_pushforward_flat_pullback_equiv_transport"]
theorem cyclePushforward_flatPullback_equiv_transport
    {K : Type u} [Field K]
    (Y Y' P P' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (n : ℕ)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left n)
    (hpProper : IsProperMorphismDMStacks hP hY p)
    (hpProper' : IsProperMorphismDMStacks hP' hY' p')
    (hgpFlat : IsFlatMorphismDMStacks gp.left)
    (hgpDim : IsPureRelativeDimensionDMStacks gp.left n)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (e : StackOver.Hom P' (StackOver.twoFibreProduct p g))
    (heEquiv : e.left.IsFiberwiseEquiv)
    (hsnd : Nonempty (@Iso (P'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e.left ≫ (StackOver.twoFibreProductSnd p g).left) p'.left))
    (hfst : Nonempty (@Iso (P'.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e.left ≫ (StackOver.twoFibreProductFst p g).left) gp.left)) :
    ∃ (hQ : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
      (hpS : IsProperMorphismDMStacks hQ hY' (StackOver.twoFibreProductSnd p g))
      (hFflat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst p g).left)
      (hFdim : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst p g).left n),
      ∀ (k : ℤ)
        (w : {W : IntegralClosedSubstack P //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ)))
        ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
            (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k)
          (Finsupp.single w 1)) =
      (cyclePushforward hQ hY' (StackOver.twoFibreProductSnd p g) hpS (k + (n : ℤ)))
        ((flatPullbackCycleMap hQ hP (StackOver.twoFibreProductFst p g) hFflat n hFdim
            (flat_pullback_dimension_over_field K hQ hP
              (StackOver.twoFibreProductFst p g) hFflat n hFdim) k)
          (Finsupp.single w 1)) := by
  classical
  -- Canonical data for the 2-fibre product, derived.
  have hQ := twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hY' hP g p
  obtain ⟨hFflat, hFdim⟩ := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    hY hY' hP g p hgFlat n hgDim
  have hpS := twoFibreProductSnd_isProper_of_isTwoCartesian hY hY' hP g p hQ hpProper
  obtain ⟨heProper, heFlat, heDim0⟩ :=
    equiv_isProper_flat_pureDimensionZero hP' hQ e heEquiv
  refine ⟨hQ, hpS, hFflat, hFdim, ?_⟩
  intro k w
  obtain ⟨cellS⟩ := hsnd
  obtain ⟨cellF⟩ := hfst
  -- The composite `e ≫ fst` as a morphism over the field.
  set fg : StackOver.Hom P' P := Over.homMk (e.left ≫ (StackOver.twoFibreProductFst p g).left)
    (by rw [Category.assoc, Over.w (StackOver.twoFibreProductFst p g), Over.w e]) with hfgdef
  obtain ⟨hfgFlat, hfgDim, hcomp⟩ := flatPullbackCycleMap_comp hP' hQ hP e
    (StackOver.twoFibreProductFst p g) heFlat hFflat 0 n heDim0 hFdim k
  have hfgDim' : IsPureRelativeDimensionDMStacks fg.left n := by
    exact hfgDim
  -- Pullback along `gp` agrees with pullback along the composite, by 2-isomorphism.
  have hmapEq := flatPullbackCycleMap_eq_of_twoIso hP' hP gp fg cellF.symm
    hgpFlat hfgFlat n hgpDim hfgDim' k
  have hgp_eq : (flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
        (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k)
        (Finsupp.single w 1) =
      (flatPullbackCycleMap hP' hP fg hfgFlat n hfgDim'
        (flat_pullback_dimension_over_field K hP' hP fg hfgFlat n hfgDim') k)
        (Finsupp.single w 1) :=
    DFunLike.congr_fun hmapEq _
  -- Casts commute with proper pushforward (degree-preserving family), by `subst`.
  have hcastPush : ∀ {X₁ Y₁ : StackOver (Spec (CommRingCat.of K))}
      (hX₁ : IsDeligneMumford X₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X₁)
      (hY₁ : IsDeligneMumford Y₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y₁)
      (f₁ : StackOver.Hom X₁ Y₁) (hf₁ : IsProperMorphismDMStacks hX₁ hY₁ f₁)
      {a b : ℤ} (h : a = b)
      (x : rationalCycleGroupDMStack X₁ hX₁.1 hX₁.2.1 hX₁.2.2 a),
      (cyclePushforward hX₁ hY₁ f₁ hf₁ b)
          (cast (congrArg (rationalCycleGroupDMStack X₁ hX₁.1 hX₁.2.1 hX₁.2.2) h) x) =
        cast (congrArg (rationalCycleGroupDMStack Y₁ hY₁.1 hY₁.2.1 hY₁.2.2) h)
          ((cyclePushforward hX₁ hY₁ f₁ hf₁ a) x) := by
    intro X₁ Y₁ hX₁ hY₁ f₁ hf₁ a b h x
    subst h
    rfl
  have hcastPush' : ∀ {X₁ Y₁ : StackOver (Spec (CommRingCat.of K))}
      (hX₁ : IsDeligneMumford X₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X₁)
      (hY₁ : IsDeligneMumford Y₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y₁)
      (f₁ : StackOver.Hom X₁ Y₁) (hf₁ : IsProperMorphismDMStacks hX₁ hY₁ f₁)
      {a b : ℤ} (h : a = b)
      (x : rationalCycleGroupDMStack X₁ hX₁.1 hX₁.2.1 hX₁.2.2 a),
      (cyclePushforward hX₁ hY₁ f₁ hf₁ a) x =
        cast (congrArg (rationalCycleGroupDMStack Y₁ hY₁.1 hY₁.2.1 hY₁.2.2) h.symm)
          ((cyclePushforward hX₁ hY₁ f₁ hf₁ b)
            (cast (congrArg (rationalCycleGroupDMStack X₁ hX₁.1 hX₁.2.1 hX₁.2.2) h) x)) := by
    intro X₁ Y₁ hX₁ hY₁ f₁ hf₁ a b h x
    subst h
    rfl
  -- Pushforward side: `S_* ∘ e_* = p'_* ∘ id_*` across the 2-isomorphism `e ≫ S ≅ p'`.
  have hidP' : IsProperMorphismDMStacks hP' hP' (𝟙 P'.toOver) :=
    dmStackProperIdentity P' hP'
  have hiso : Nonempty (@Iso (P'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e.left ≫ (StackOver.twoFibreProductSnd p g).left)
      (Over.Hom.left (𝟙 P'.toOver) ≫ p'.left)) := by
    have hleftIso : @Iso (P'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory p'.left
        (Over.Hom.left (𝟙 P'.toOver) ≫ p'.left) :=
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (show p'.left = (Over.Hom.left (𝟙 P'.toOver) ≫ p'.left) by simp))
    exact ⟨cellS ≪≫ hleftIso⟩
  have hcompPush := cyclePushforward_comp_eq_of_iso hP' hQ hP' hY' e
    (StackOver.twoFibreProductSnd p g) (𝟙 P'.toOver) p' heProper hpS hidP' hpProper'
    hiso ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))
  have hidEq : (cyclePushforward hP' hP' (𝟙 P'.toOver) hidP'
        ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) =
      LinearMap.id :=
    (properCyclePushforwardFunctoriality P' hP' ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))).1 hidP'
  -- The generator cycle and its two pullbacks.
  set δ : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2 k := Finsupp.single w 1 with hδdef
  set β : rationalCycleGroupDMStack (StackOver.twoFibreProduct p g)
      hQ.1 hQ.2.1 hQ.2.2 (k + (n : ℤ)) :=
    (flatPullbackCycleMap hQ hP (StackOver.twoFibreProductFst p g) hFflat n hFdim
      (flat_pullback_dimension_over_field K hQ hP
        (StackOver.twoFibreProductFst p g) hFflat n hFdim) k) δ with hβdef
  set γ : rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2
      ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) :=
    (flatPullbackCycleMap hP' hQ e heFlat 0 heDim0
      (flat_pullback_dimension_over_field K hP' hQ e heFlat 0 heDim0) (k + (n : ℤ))) β with hγdef
  -- Composition of pullbacks identifies `gp^* δ` (via `fg`) with `γ`, up to cast.
  have hcompδ := hcomp δ
  -- Cancellation along `e`: pushforward after pullback is the identity on `β`.
  have hcancel := cyclePushforward_comp_flatPullback_of_isEquivalence hP' hQ e heEquiv
    heProper heFlat heDim0 (k + (n : ℤ)) β
  -- Hence `p'_* γ = S_* β` after pushing along `p'` the 2-isomorphism `e ≫ S ≅ p'`.
  have hpushγ : (cyclePushforward hP' hY' p' hpProper' ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) γ =
      (cyclePushforward hQ hY' (StackOver.twoFibreProductSnd p g) hpS
        ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)))
        ((cyclePushforward hP' hQ e heProper ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) γ) := by
    have h := DFunLike.congr_fun hcompPush γ
    simp only [LinearMap.comp_apply] at h
    rw [hidEq] at h
    simpa using h.symm
  -- Assemble: cast `gp^* δ` to `γ`, push by `p'`, rewrite by `hpushγ`, cancel `e`, cast back.
  have hSβ : (cyclePushforward hQ hY' (StackOver.twoFibreProductSnd p g) hpS (k + (n : ℤ))) β =
      cast (congrArg (rationalCycleGroupDMStack Y' hY'.1 hY'.2.1 hY'.2.2)
          (show ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) = (k + (n : ℤ)) by simp))
        ((cyclePushforward hQ hY' (StackOver.twoFibreProductSnd p g) hpS
          ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)))
          ((cyclePushforward hP' hQ e heProper ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) γ)) := by
    rw [← hcastPush hQ hY' (StackOver.twoFibreProductSnd p g) hpS
      (show ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) = (k + (n : ℤ)) by simp)
      ((cyclePushforward hP' hQ e heProper ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) γ), hcancel]
  -- Cast `gp^* δ` (identified with pullback along `fg`, then with `γ` by composition).
  have hcastgp : cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2)
        (show (k + (n : ℤ)) = ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) by simp))
      ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
          (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k) δ) = γ := by
    rw [hgp_eq]
    exact hcompδ
  have hLHS : (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ)))
        ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
            (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k) δ) =
      cast (congrArg (rationalCycleGroupDMStack Y' hY'.1 hY'.2.1 hY'.2.2)
          (show ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) = (k + (n : ℤ)) by simp))
        ((cyclePushforward hP' hY' p' hpProper' ((k + (n : ℤ)) + ((0 : ℕ) : ℤ))) γ) := by
    rw [hcastPush' hP' hY' p' hpProper'
      (show (k + (n : ℤ)) = ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) by simp)
      ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
          (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k) δ), hcastgp]
  rw [hLHS, hpushγ]
  exact hSβ.symm

end HodgeAtoms.Stack
