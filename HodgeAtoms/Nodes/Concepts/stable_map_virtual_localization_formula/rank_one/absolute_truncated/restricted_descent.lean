module

public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap

import HodgeAtoms.Nodes.Concepts.good_pair_original_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.group_transition
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.torsor_arrow
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The truncated descent of a restricted mixed family
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

attribute [local irreducible] instCategoryDerivedCategory in
/-- Let `Z ⟶ X` be an equivariant open immersion. If a mixed family on `X` descends a truncated
obstruction arrow, and the theories of a mixed family on `Z` are the restrictions of the theories on
`X` along the maps of mixed stages, then the family on `Z` descends the restricted arrow. -/
theorem restrictedFamily_isTruncatedMixedObstructionDescent {k : Type} [Field k] {r : ℕ}
    (Z X : AffineEquivariantDMStack k r) (α : Z.action.action ⟶ X.action.action) :
    let i₀ := coherentActionUnderlyingMap Tor(k, r) Z.stack Z.action X.stack X.action α
    let i : StackInGroupoids.Hom Z.toStackOver.X X.toStackOver.X := i₀.left
    let qX := stackActionQuotientForget Tor(k, r) X.stack X.action
    let qZ := stackActionQuotientForget Tor(k, r) Z.stack Z.action
    let DX := absoluteEdidinGrahamMixedSpaces qX
    let DZ := absoluteEdidinGrahamMixedSpaces qZ
    let hGX := groupSchemeActionProduct_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1
    let hGZ := groupSchemeActionProduct_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1
    representableOpenImmersion X.toStackOver.X.toSchPseudofunctor
      Z.toStackOver.X.toSchPseudofunctor i →
    ∀ (act : DmStackGroupAction (G := Tor(k, r).X) X.toStackOver.X X.toStackOver.toBase)
      (az : DmStackGroupAction (G := Tor(k, r).X) Z.toStackOver.X Z.toStackOver.toBase)
      (_ : DmActionRealizesCoherentAction (X := Z.stack) az Z.action)
      (μi : EquivariantDmStackMorphism Z.toStackOver.X X.toStackOver.X Z.toStackOver.toBase
        X.toStackOver.toBase i az act)
      (CX : RelativeDmCotangentPresentation X.toStackOver.toBase)
      (CZ : RelativeDmCotangentPresentation Z.toStackOver.toBase)
      (cell : (i ≫ X.toStackOver.toBase : Z.toStackOver.X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅ Z.toStackOver.toBase ≫ 𝟙 _)
      {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
      (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CX.cotangentObject X.isDM.1 hPt(k)))
      (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X X.isDM.1 act K hGX
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
        (smallEtaleHasDerivedCategory _))
      (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X Z.isDM.1 az
        ((dmStackDerivedPullback i X.isDM.1 Z.isDM.1).obj K) hGZ (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
        (smallEtaleHasDerivedCategory _))
      (_ : d.descentIso = fixedObstructionDescentIso i μi.onProduct
        (groupSchemeActionProjectionPseudofunctor Tor(k, r).X X.toStackOver) act.smul
        (groupSchemeActionProjectionPseudofunctor Tor(k, r).X Z.toStackOver) az.smul
        (eqToIso μi.onProduct_snd.symm) (eqToIso μi.smul_hom) X.isDM.1 Z.isDM.1 hGX hGZ K
        desc.descentIso)
      {v w : ℤ} {r₁ r₀ : ℕ}
      (F : EdidinGrahamCompatibleObstructionTheories DX (X.comparisons v) 0 r₁ r₀)
      (F' : EdidinGrahamCompatibleObstructionTheories DZ (Z.comparisons w) 0 r₁ r₀)
      (hw : ∀ b : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension,
        X.toStackOver.chowDimension - v < (b.codim : ℤ))
      (_ : IsTruncatedMixedObstructionDescent X act CX φ desc F)
      (_ : ∀ b : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension,
        let a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
          ⟨b.codim, hw b, b.pair, b.classifying, b.classifies⟩
        let m : StackInGroupoids.Hom (b.mixed qZ).X (a.mixed qX).X := (b.mixedMap Z X α).left
        ∃ (l : StackInGroupoids.Hom (b.mixed DZ.baseAction).X (a.mixed DX.baseAction).X)
          (_ : l.IsFiberwiseEquiv)
          (_ : Nonempty (Cell((b.mixed DZ.baseAction).X, schemeStack b.pair.quotient.left;
            l.vcomp (StackOver.twoFibreProductSnd DX.baseAction b.classifying).left,
            (StackOver.twoFibreProductSnd DZ.baseAction b.classifying).left)))
          (e : (m ≫ (F.diagram.stage a).left : (b.mixed qZ).X.toSchPseudofunctor ⟶
              (a.mixed DX.baseAction).X.toSchPseudofunctor) ≅ (F'.diagram.stage b).left ≫ l),
          Nonempty ((F.stage a).Pullback (F'.stage b) m l e)),
      IsTruncatedMixedObstructionDescent Z az CZ
        (dmTruncatedPullback i X.isDM.1 Z.isDM.1 φ ≫
          (DerivedCategory.TStructure.t.truncGE (-1)).map
            (RelativeDmCotangentDescent X.isDM.1 Z.isDM.1 hPt(k) hPt(k) X.toStackOver.toBase
              Z.toStackOver.toBase i (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) cell CX CZ).val)
        d F' := by
  intro i₀ i qX qZ DX DZ hGX hGZ hopen act az haz μi CX CZ cell K φ desc d hd v w r₁ r₀ F F' hw
    hF rel
  have full : ∀ b, (i.app b).toFunctor.Full := fun b =>
    (representableOpenImmersion_fibre_fullyFaithful i hopen b.as.unop).2
  have faithful : ∀ b, (i.app b).toFunctor.Faithful := fun b =>
    (representableOpenImmersion_fibre_fullyFaithful i hopen b.as.unop).1
  refine (truncatedMixedObstructionDescent_iff Z az CZ _ d F').mpr ?_
  intro b Y' P' U z' u' t cover' hY' hU f'
  let a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
    ⟨b.codim, hw b, b.pair, b.classifying, b.classifies⟩
  obtain ⟨p, e, b₀, ⟨hb⟩, c, hP, O, C, cart₁, cart₂, hO, zcot, -, j, mark, harr⟩ :=
    (truncatedMixedObstructionDescent_iff X act CX φ desc F).mp hF a
  obtain ⟨κ, p', ⟨cq⟩, hu, ⟨cp⟩, cartκ, cartZ₁, cartZ₂⟩ :=
    exists_principalCover_restriction Z X α b p cart₁ cart₂
  obtain ⟨l, hl, ⟨sl⟩, el, ⟨pull⟩⟩ := rel b
  obtain ⟨ez, sq, h₁, h₂, h₃, h₄⟩ := exists_cell_of_isTwoCartesian cartZ₂
  obtain ⟨hP', hx⟩ := goodPairOriginalCotangentBaseChange b qZ Z.toStackOver Z.isDM.1 p' ez sq
    h₁ h₂ h₃ h₄
  let C' : RelativeDmCotangentPresentation u' := RelativeDmCotangentPresentation.ofSmoothAtlas hP' hU
    (Classical.choice hU.nonempty_smoothAtlas)
  have hm := isRepresentableWith_fst_of_isTwoCartesian
    (isTwoCartesian_swap (b.mixedMap_isTwoCartesian Z X α))
    (isRepresentableWith_etale_of_representableOpenImmersion
      (representableOpenImmersion_equivariantQuotientMap α hopen))
  have hκ := isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap cartκ) hm
  obtain ⟨κ₂, k₁, k₂, over⟩ := exists_overlap_restrictedMarking μi full faithful
    (a.principalProjection qX).left p cover' p' O
    (by rw [hO]; exact (a.cechActionTransition qX X.toStackOver p e).property.2)
    X.isDM.1 Z.isDM.1 hP ((X.comparisons v).mixedDM a).1 hP' hY' hGX hGZ
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1) j desc mark κ
    (b.mixedMap Z X α).left
    cq cp pull.comparison.symm
  have hG : (b.cechActionTransition qZ Z.toStackOver p' ez).val.vcomp
        (actFst (G := Tor(k, r).X) Z.toStackOver.toBase) =
      κ₂.vcomp (O.transition.vcomp (actFst (G := Tor(k, r).X) X.toStackOver.toBase)) := by
    rw [hO]
    exact (b.cechActionTransition qZ Z.toStackOver p' ez).property.1.trans
      ((cechGroupTransition_restriction b qX qZ κ hu κ₂ k₁ k₂).trans
        (congrArg κ₂.vcomp (a.cechActionTransition qX X.toStackOver p e).property.1.symm))
  obtain ⟨O', hT, mark'⟩ := over (b.cechActionTransition qZ Z.toStackOver p' ez).val
    (b.cechActionTransition qZ Z.toStackOver p' ez).property.2 hG
  obtain ⟨b', ⟨β⟩, c', hiso', harr'⟩ := exists_restrictedTorsorArrow hP hP'
    (schemeStack_isDeligneMumford _).isAlgebraicStack
    _ _ b₀ c _ κ _ hu cq hm hκ hl (F.stage a) (F'.stage b) pull
    C C' X.isDM.1 Z.isDM.1 hPt(k) CX CZ i cell p _ e p' cp ez φ j harr zcot
  refine ⟨p', ez, b', ⟨?_⟩, c', hP', O', C', cartZ₁, cartZ₂, hT, hiso', hx CZ C', _, mark' d hd, harr'⟩
  exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b' sl.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) b' l _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) β _ ≪≫ hb

end HodgeAtoms
