module

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_over
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale

/-!
# The restriction of a compatible family of obstruction theories along open immersions of mixed spaces
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "BTor(" k "," r ")" =>
  quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "restr(" b ", " hw ")" =>
  (⟨EdidinGrahamStablePair.codim b, hw b, EdidinGrahamStablePair.pair b,
    EdidinGrahamStablePair.classifying b, EdidinGrahamStablePair.classifies b⟩ :
    EdidinGrahamStablePair _ _ _)

/-- The diagram of relative morphisms on the mixed spaces of `Q'` obtained by composing the maps from the
mixed spaces of `Q'` to those of `Q` with the diagram of `Q`. -/
private noncomputable def restrictedMixedDiagram
    {k : Type} [Field k] {r : ℕ} {Q Q' : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q BTor(k, r)} {q' : StackOver.Hom Q' BTor(k, r)} {w d' : ℤ}
    (D : EdidinGrahamRelativeMixedSpaces q) (map' : StackOver.Hom Q' D.base)
    (over' : (map'.left ≫ D.baseAction.left :
      Q'.X.toSchPseudofunctor ⟶ (BTor(k, r)).X.toSchPseudofunctor) ≅ q'.left)
    (A : EdidinGrahamRelativeMixedDiagram D w d')
    (m : ∀ b : EdidinGrahamStablePair (K := k) r w d', StackOver.Hom (b.mixed q') (b.mixed q))
    (stageQuotient : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, D.base.X; (b.toQuotient q').left.vcomp map'.left,
        (m b).left.vcomp ((b.toQuotient q).left.vcomp D.map.left)))
    (stageTorsor : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, schemeStack b.pair.quotient.left;
        (StackOver.twoFibreProductSnd q' b.classifying).left,
        (m b).left.vcomp (StackOver.twoFibreProductSnd q b.classifying).left))
    (h : ∀ b c : EdidinGrahamStablePair (K := k) r w d',
      StackOver.Hom (b.common c q') (b.common c q))
    (θ₁ : ∀ b c, Cell((b.common c q').X, (b.mixed q).X;
      (b.commonFst c q').left.vcomp (m b).left, (h b c).left.vcomp (b.commonFst c q).left))
    (θ₂ : ∀ b c, Cell((b.common c q').X, (c.mixed q).X;
      (b.commonSnd c q').left.vcomp (m c).left, (h b c).left.vcomp (b.commonSnd c q).left)) :
    EdidinGrahamRelativeMixedDiagram
      (⟨D.base, D.baseAction, map', over'⟩ : EdidinGrahamRelativeMixedSpaces q') w d' :=
  { stage := fun b => @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
      (b.mixed q').toOver (b.mixed q).toOver (b.mixed D.baseAction).toOver (m b)
      (A.stage b)
    common := fun b c => @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
      (b.common c q').toOver (b.common c q).toOver (b.common c D.baseAction).toOver (h b c)
      (A.common b c)
    stageQuotient := fun b => stageQuotient b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (m b).left
        (A.stageQuotient b) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
    stageTorsor := fun b => stageTorsor b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (m b).left
        (A.stageTorsor b) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
    fstCell := fun b c =>
      (Bicategory.associator (B := SchPseudofunctor.{0}) (b.commonFst c q').left (m b).left
        (A.stage b).left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (θ₁ b c) (A.stage b).left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) (h b c).left (b.commonFst c q).left
        (A.stage b).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (h b c).left (A.fstCell b c) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (h b c).left (A.common b c).left
        (b.commonFst c D.baseAction).left).symm
    sndCell := fun b c =>
      (Bicategory.associator (B := SchPseudofunctor.{0}) (b.commonSnd c q').left (m c).left
        (A.stage c).left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (θ₂ b c) (A.stage c).left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) (h b c).left (b.commonSnd c q).left
        (A.stage c).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (h b c).left (A.sndCell b c) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (h b c).left (A.common b c).left
        (b.commonSnd c D.baseAction).left).symm }

/-- The case of equal degrees. Let the mixed spaces of `Q'` map to those of `Q` by open immersions, compatibly with the common
comparison spaces, the projections to the base and the pairs. Then a compatible family of
obstruction theories on the mixed spaces of `Q` restricts to one on the mixed spaces of `Q'`, over
the same bases, and its virtual classes are the restricted classes. -/
private theorem exists_restrictedFamily_sameDegree {k : Type} [Field k] {r : ℕ} {Q Q' : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q BTor(k, r)} {q' : StackOver.Hom Q' BTor(k, r)} {w d' : ℤ}
    (D : EdidinGrahamRelativeMixedSpaces q) (map' : StackOver.Hom Q' D.base)
    (over' : (map'.left ≫ D.baseAction.left :
      Q'.X.toSchPseudofunctor ⟶ (BTor(k, r)).X.toSchPseudofunctor) ≅ q'.left)
    (D' : EdidinGrahamRelativeMixedSpaces q') (hD : D' = ⟨D.base, D.baseAction, map', over'⟩)
    {C : EdidinGrahamChowComparisons q w d'} (C' : EdidinGrahamChowComparisons q' w d') {r₁ r₀ : ℕ}
    (F : EdidinGrahamCompatibleObstructionTheories D C 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F)
    (m : ∀ b : EdidinGrahamStablePair (K := k) r w d', StackOver.Hom (b.mixed q') (b.mixed q))
    (hm : ∀ b, representableOpenImmersion (b.mixed q).X.toSchPseudofunctor
      (b.mixed q').X.toSchPseudofunctor (m b).left)
    (stageQuotient : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, D.base.X; (b.toQuotient q').left.vcomp map'.left,
        (m b).left.vcomp ((b.toQuotient q).left.vcomp D.map.left)))
    (stageTorsor : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, schemeStack b.pair.quotient.left;
        (StackOver.twoFibreProductSnd q' b.classifying).left,
        (m b).left.vcomp (StackOver.twoFibreProductSnd q b.classifying).left))
    (h : ∀ b c : EdidinGrahamStablePair (K := k) r w d',
      StackOver.Hom (b.common c q') (b.common c q))
    (θ₁ : ∀ b c, Cell((b.common c q').X, (b.mixed q).X;
      (b.commonFst c q').left.vcomp (m b).left, (h b c).left.vcomp (b.commonFst c q).left))
    (θ₂ : ∀ b c, Cell((b.common c q').X, (c.mixed q).X;
      (b.commonSnd c q').left.vcomp (m c).left, (h b c).left.vcomp (b.commonSnd c q).left))
    (cart₁ : ∀ b c, IsTwoCartesianWithCell (m b).left (b.commonFst c q).left
      (b.commonFst c q').left (h b c).left (θ₁ b c))
    (cart₂ : ∀ b c, IsTwoCartesianWithCell (m c).left (b.commonSnd c q).left
      (b.commonSnd c q').left (h b c).left (θ₂ b c)) :
    ∃ (F' : EdidinGrahamCompatibleObstructionTheories D' C' 0 r₁ r₀)
      (H' : EdidinGrahamVirtualConeHypotheses F'),
      ∀ b : EdidinGrahamStablePair (K := k) r w d',
        (∃ (l : StackInGroupoids.Hom (b.mixed D'.baseAction).X (b.mixed D.baseAction).X)
          (_ : l.IsFiberwiseEquiv)
          (_ : Nonempty (Cell((b.mixed D'.baseAction).X, schemeStack b.pair.quotient.left;
            l.vcomp (StackOver.twoFibreProductSnd D.baseAction b.classifying).left,
            (StackOver.twoFibreProductSnd D'.baseAction b.classifying).left)))
          (e : ((m b).left ≫ (F.diagram.stage b).left :
            (b.mixed q').X.toSchPseudofunctor ⟶
              (b.mixed D.baseAction).X.toSchPseudofunctor) ≅
              (F'.diagram.stage b).left ≫ l),
          Nonempty ((F.stage b).Pullback (F'.stage b) (m b).left l e)) ∧
        ∀ hm : representableOpenImmersion (b.mixed q).X.toSchPseudofunctor
            (b.mixed q').X.toSchPseudofunctor (m b).left,
          openChowRestriction (C'.mixedDM b) (C.mixedDM b) (m b) hm _
              (behrendFantechiVirtualClass (C.mixedDM b) (F.stageBase b)
                (F.diagram.stage b) (F.stage b) (H.stage b)) =
            behrendFantechiVirtualClass (C'.mixedDM b) (F'.stageBase b)
              (F'.diagram.stage b) (F'.stage b) (H'.stage b) := by
  subst hD
  have étm := fun b => isRepresentableWith_etale_of_representableOpenImmersion (hm b)
  have éth : ∀ b c, IsRepresentableWith (HoldsViaSome @Etale) (h b c).left := by
    intro b c
    obtain ⟨sq, hA, hf, hs, -⟩ := (cart₁ b c).exists_square
    exact isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap ⟨sq, hA, hf, hs⟩) (étm b)
  choose E pull ranks using fun b : EdidinGrahamStablePair (K := k) r w d' =>
    exists_etaleRestriction_over (C'.mixedDM b).1 (F.stage b) (m b) (étm b)
  choose G fst snd cranks using fun b c : EdidinGrahamStablePair (K := k) r w d' =>
    exists_restrictedCommonPullback_over (C'.comparisonDM b c).1 (F.stage b) (F.stage c)
      (F.common b c) (F.fstPullback b c) (F.sndPullback b c) (E b) (E c) (pull b).some
      (pull c).some (h b c) (éth b c) (b.commonFst c q') (b.commonSnd c q') (θ₁ b c) (θ₂ b c)
  let A' := restrictedMixedDiagram D map' over' F.diagram m stageQuotient stageTorsor h θ₁ θ₂
  let F' : EdidinGrahamCompatibleObstructionTheories
      (⟨D.base, D.baseAction, map', over'⟩ : EdidinGrahamRelativeMixedSpaces q') C' 0 r₁ r₀ :=
    { diagram := A'
      stageBase := F.stageBase
      commonBase := F.commonBase
      stage := E
      common := G
      stageRanks := fun b => ranks b r₁ r₀ (F.stageRanks b)
      commonRanks := fun b c => cranks b c r₁ r₀ (F.commonRanks b c)
      fstPullback := fun b c => (fst b c).some
      sndPullback := fun b c => (snd b c).some }
  let H' : EdidinGrahamVirtualConeHypotheses F' :=
    { stage := fun b => Classical.choice (relativeBehrendFantechiConePresentation
        (C'.mixedDM b) (F'.stageBase b) (F'.diagram.stage b) (F'.stage b)
        (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
          (C'.mixedDM b) (F'.stageBase b) (F'.diagram.stage b) (F'.stage b) (F'.stageRanks b)))
      common := fun b c => Classical.choice (relativeBehrendFantechiConePresentation
        (C'.comparisonDM b c) (F'.commonBase b c) (F'.diagram.common b c) (F'.common b c)
        (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
          (C'.comparisonDM b c) (F'.commonBase b c) (F'.diagram.common b c) (F'.common b c)
          (F'.commonRanks b c)))
      fstCartesian := fun b c => isObstructionBaseChangeSquare_restrict (H.fstCartesian b c) (cart₁ b c)
      sndCartesian := fun b c => isObstructionBaseChangeSquare_restrict (H.sndCartesian b c) (cart₂ b c)
      fstSmooth := H.fstSmooth
      sndSmooth := H.sndSmooth }
  refine ⟨F', H', fun b => ⟨?_, fun hmb => ?_⟩⟩
  · exact exists_pullback_over_equiv (pull b).some
      (StackOver.twoFibreProductSnd D.baseAction b.classifying).left
  · exact openChowRestriction_virtualClass_of_pullback (C.mixedDM b) (C'.mixedDM b)
      (F.stageBase b) (m b) hmb (F.diagram.stage b) _ (F.stage b) (E b) (H.stage b) (H'.stage b)
      (pull b).some

/-- Let the mixed spaces of `Q'` map to those of `Q` by open immersions, compatibly with the common
comparison spaces, the projections to the base and the pairs. Then a compatible family of
obstruction theories on the mixed spaces of `Q` restricts to one on the mixed spaces of `Q'`, over
the same bases, and its virtual classes are the restricted classes. -/
theorem exists_restrictedFamily_of_maps {k : Type} [Field k] {r : ℕ} {Q Q' : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q BTor(k, r)} {q' : StackOver.Hom Q' BTor(k, r)} {v w d d' : ℤ}
    (D : EdidinGrahamRelativeMixedSpaces q) (map' : StackOver.Hom Q' D.base)
    (over' : (map'.left ≫ D.baseAction.left :
      Q'.X.toSchPseudofunctor ⟶ (BTor(k, r)).X.toSchPseudofunctor) ≅ q'.left)
    (D' : EdidinGrahamRelativeMixedSpaces q') (hD : D' = ⟨D.base, D.baseAction, map', over'⟩)
    {C : EdidinGrahamChowComparisons q v d} (C' : EdidinGrahamChowComparisons q' w d') {r₁ r₀ : ℕ}
    (F : EdidinGrahamCompatibleObstructionTheories D C 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F)
    (hw : ∀ b : EdidinGrahamStablePair (K := k) r w d', d - v < (b.codim : ℤ))
    (m : ∀ b : EdidinGrahamStablePair (K := k) r w d', StackOver.Hom (b.mixed q') (b.mixed q))
    (hm : ∀ b, representableOpenImmersion (b.mixed q).X.toSchPseudofunctor
      (b.mixed q').X.toSchPseudofunctor (m b).left)
    (stageQuotient : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, D.base.X; (b.toQuotient q').left.vcomp map'.left,
        (m b).left.vcomp ((b.toQuotient q).left.vcomp D.map.left)))
    (stageTorsor : ∀ b : EdidinGrahamStablePair (K := k) r w d',
      Cell((b.mixed q').X, schemeStack b.pair.quotient.left;
        (StackOver.twoFibreProductSnd q' b.classifying).left,
        (m b).left.vcomp (StackOver.twoFibreProductSnd q b.classifying).left))
    (h : ∀ b c : EdidinGrahamStablePair (K := k) r w d',
      StackOver.Hom (b.common c q') (b.common c q))
    (θ₁ : ∀ b c, Cell((b.common c q').X, (b.mixed q).X;
      (b.commonFst c q').left.vcomp (m b).left, (h b c).left.vcomp (b.commonFst c q).left))
    (θ₂ : ∀ b c, Cell((b.common c q').X, (c.mixed q).X;
      (b.commonSnd c q').left.vcomp (m c).left, (h b c).left.vcomp (b.commonSnd c q).left))
    (cart₁ : ∀ b c, IsTwoCartesianWithCell (m b).left (b.commonFst c q).left
      (b.commonFst c q').left (h b c).left (θ₁ b c))
    (cart₂ : ∀ b c, IsTwoCartesianWithCell (m c).left (b.commonSnd c q).left
      (b.commonSnd c q').left (h b c).left (θ₂ b c)) :
    ∃ (F' : EdidinGrahamCompatibleObstructionTheories D' C' 0 r₁ r₀)
      (H' : EdidinGrahamVirtualConeHypotheses F'),
      ∀ b : EdidinGrahamStablePair (K := k) r w d',
        (∃ (l : StackInGroupoids.Hom (b.mixed D'.baseAction).X (restr(b, hw).mixed D.baseAction).X)
          (_ : l.IsFiberwiseEquiv)
          (_ : Nonempty (Cell((b.mixed D'.baseAction).X, schemeStack b.pair.quotient.left;
            l.vcomp (StackOver.twoFibreProductSnd D.baseAction b.classifying).left,
            (StackOver.twoFibreProductSnd D'.baseAction b.classifying).left)))
          (e : ((m b).left ≫ (F.diagram.stage restr(b, hw)).left :
            (b.mixed q').X.toSchPseudofunctor ⟶
              (restr(b, hw).mixed D.baseAction).X.toSchPseudofunctor) ≅
              (F'.diagram.stage b).left ≫ l),
          Nonempty ((F.stage restr(b, hw)).Pullback (F'.stage b) (m b).left l e)) ∧
        ∀ hm : representableOpenImmersion (restr(b, hw).mixed q).X.toSchPseudofunctor
            (b.mixed q').X.toSchPseudofunctor (m b).left,
          openChowRestriction (C'.mixedDM b) (C.mixedDM restr(b, hw)) (m b) hm _
              (behrendFantechiVirtualClass (C.mixedDM restr(b, hw)) (F.stageBase restr(b, hw))
                (F.diagram.stage restr(b, hw)) (F.stage restr(b, hw)) (H.stage restr(b, hw))) =
            behrendFantechiVirtualClass (C'.mixedDM b) (F'.stageBase b)
              (F'.diagram.stage b) (F'.stage b) (H'.stage b) := by
  let C₁ : EdidinGrahamChowComparisons q w d' :=
    { mixedDM := fun b => C.mixedDM restr(b, hw)
      comparisonDM := fun b c => C.comparisonDM restr(b, hw) restr(c, hw)
      fstFlat := fun b c => C.fstFlat restr(b, hw) restr(c, hw)
      sndFlat := fun b c => C.sndFlat restr(b, hw) restr(c, hw)
      fstDim := fun b c => C.fstDim restr(b, hw) restr(c, hw)
      sndDim := fun b c => C.sndDim restr(b, hw) restr(c, hw) }
  let F₁ : EdidinGrahamCompatibleObstructionTheories D C₁ 0 r₁ r₀ :=
    { diagram :=
        { stage := fun b => F.diagram.stage restr(b, hw)
          common := fun b c => F.diagram.common restr(b, hw) restr(c, hw)
          stageQuotient := fun b => F.diagram.stageQuotient restr(b, hw)
          stageTorsor := fun b => F.diagram.stageTorsor restr(b, hw)
          fstCell := fun b c => F.diagram.fstCell restr(b, hw) restr(c, hw)
          sndCell := fun b c => F.diagram.sndCell restr(b, hw) restr(c, hw) }
      stageBase := fun b => F.stageBase restr(b, hw)
      commonBase := fun b c => F.commonBase restr(b, hw) restr(c, hw)
      stage := fun b => F.stage restr(b, hw)
      common := fun b c => F.common restr(b, hw) restr(c, hw)
      stageRanks := fun b => F.stageRanks restr(b, hw)
      commonRanks := fun b c => F.commonRanks restr(b, hw) restr(c, hw)
      fstPullback := fun b c => F.fstPullback restr(b, hw) restr(c, hw)
      sndPullback := fun b c => F.sndPullback restr(b, hw) restr(c, hw) }
  let H₁ : EdidinGrahamVirtualConeHypotheses F₁ :=
    { stage := fun b => H.stage restr(b, hw)
      common := fun b c => H.common restr(b, hw) restr(c, hw)
      fstCartesian := fun b c => H.fstCartesian restr(b, hw) restr(c, hw)
      sndCartesian := fun b c => H.sndCartesian restr(b, hw) restr(c, hw)
      fstSmooth := fun b c => H.fstSmooth restr(b, hw) restr(c, hw)
      sndSmooth := fun b c => H.sndSmooth restr(b, hw) restr(c, hw) }
  exact exists_restrictedFamily_sameDegree D map' over' D' hD C' F₁ H₁ m hm stageQuotient stageTorsor h
    θ₁ θ₂ cart₁ cart₂

end HodgeAtoms
