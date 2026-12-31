module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.api
import all HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} {v d : ℤ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))

/-- Descent along a frame does not depend on the chosen map from the torsor to the
mixed space of the base, its square, or the cotangent presentation on the cover:
the same `j` and marking work for any other choices, with the descended
comparisons of the new choices. -/
theorem GoodPairTorsorFrame.descends_with_fixed_base {X : AffineEquivariantDMStack k r}
    {act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase}
    {a : EdidinGrahamStablePair (K := k) r v d}
    (𝔣 : GoodPairTorsorFrame X act a)
    -- the arrow on the mixed space
    (hM : IsDeligneMumford (a.mixed (qMap X)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap X)).X
      (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X}
    (hB : IsAlgebraicStack (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X)
    (CM : RelativeDmCotangentPresentation f)
    {N : DerivedCategory (DifferentialStackModules (a.mixed (qMap X)).X)}
    (ν : N ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB))
    -- the equivariant arrow on the stack
    (C : RelativeDmCotangentPresentation X.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject X.isDM.1
      (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack))
    (desc : EquivariantActionGroupoidDescent Sₖ (Tgrp).X X.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)) :
  𝔣.Descends hM hB CM ν C φ desc →
  let q := qMap X
  let D := absoluteEdidinGrahamMixedSpaces q
  let P := a.principalCover q
  let U := a.pair.torsorObject
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
  let t := schemeStackMap U.E.hom
  let cover := (a.principalProjection q).left
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  let hS := (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack
  let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules P.X)).truncGE (-1)
  ∀ (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (C' : RelativeDmCotangentPresentation u),
    let Mcot := (RelativeDmCotangentDescent hM 𝔣.isDM hB hU f u cover b cell CM C').val
    let Xcot := (RelativeDmCotangentDescent X.isDM.1 𝔣.isDM hS hU X.toStackOver.toBase u 𝔣.p t
      𝔣.overBase C C').val
    ∃ j : (dmStackDerivedPullback cover hM 𝔣.isDM).obj N ≅
        (dmStackDerivedPullback 𝔣.p X.isDM.1 𝔣.isDM).obj K,
      DmEquivariantTorsorObjectMarking cover 𝔣.p act 𝔣.overlap
        X.isDM.1 𝔣.isDM hM (groupSchemeActionProduct_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
        (groupSchemeActionTriple_isDeligneMumford Tgrp X.toStackOver X.isDM.1) j desc ∧
      dmTruncatedPullback cover hM 𝔣.isDM ν ≫ trunc.map Mcot =
        j.hom ≫ dmTruncatedPullback 𝔣.p X.isDM.1 𝔣.isDM φ ≫ trunc.map Xcot := by
  refine fun hdesc b₂ hb₂ c₂ C₂ => ?_
  obtain ⟨b₁, hb₁, c₁, C₁, _, _, j, hj, heq⟩ :=
    (GoodPairTorsorFrame.descends_iff 𝔣 hM hB CM ν C φ desc).mp hdesc
  obtain ⟨hb₁'⟩ := hb₁
  obtain ⟨hb₂'⟩ := hb₂
  have he : ∀ x, (((StackOver.twoFibreProductSnd
      (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction a.classifying).left).app x).toFunctor.IsEquivalence := by
    intro x
    letI : (((absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction.left).app x).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 ((absoluteEdidinGrahamMixedSpaces (qMap X)).base.X.toSchPseudofunctor.obj x)).IsEquivalence
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app _ _ x
  obtain ⟨β, -⟩ := exists_whiskerRightIso_eq_of_fullyFaithful
    (fun x => (he x).full) (fun x => (he x).faithful) (hb₁' ≪≫ hb₂'.symm)
  have hcell : c₁ ≪≫ Bicategory.whiskerLeftIso _ β = c₂ := by
    apply strongTrans_iso_ext
    intro V k
    haveI : (((StackOver.twoFibreProductSnd
        (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction a.classifying).left).app V).toFunctor.Faithful :=
      (he V).faithful
    apply (((StackOver.twoFibreProductSnd
        (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction a.classifying).left).app V).toFunctor.map_injective
    first
      | exact Discrete.hom_eq
      | rfl
  have key := congrArg (· ≫ ((DerivedCategory.TStructure.t
      (C := DifferentialStackModules (a.principalCover (qMap X)).X)).truncGE (-1)).map
        (dmCotangentIdentitySquareIso 𝔣.isDM
          (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack _ C₁ C₂).hom) heq
  simp only [Category.assoc, ← Functor.map_comp] at key
  rw [dmCotangentComparisonChangeTarget] at key
  rw [relativeDmCotangentDescent_val_congr_bottom (hcompat := hcell)] at key
  rw [dmCotangentComparisonChangeTarget] at key
  refine ⟨j, hj, ?_⟩
  exact key

end HodgeAtoms
