module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.quotient_complex
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.labelled.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_carrier_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_uniqueness
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action

attribute [local irreducible] StackOver.ofSlice
  stackActionQuotientAtlasMap stackActionQuotientForget stackActionQuotient
set_option pp.maxSteps 450
local notation "cov(" a ", " Y ")" => ((a).principalProjection (qMap Y)).left
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))
local notation "étale[" N "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj (stackFiniteLocallyFree_toEtale N)

/-- The duals of the two descended coefficients support a complex on the fixed mixed
space marked by the moving resolution on the principal cover. -/
theorem fixedMovingMarking
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp D.fixed.stack D.fixed.action).X)
    (hN₀ : IsDescendedMovingCoefficient R 0 N₀) (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) 1 v d)
    (hMF : IsDeligneMumford (a.mixed (qMap D.fixed)).X) :
    ∃ (hP : IsDeligneMumford (a.principalCover (qMap D.fixed)).X)
    (p : StackInGroupoids.Hom (a.principalCover (qMap D.fixed)).X (Fₛ).X)
    (O : DmTorsorActionOverlap (X := Fₛ) (G := (Tₛ).X) cov(a, D.fixed) p aₛ)
    (_atlas : IsTwoCartesian cov(a, D.fixed) p (a.toQuotient (qMap D.fixed)).left
      (stackActionQuotientAtlasMap Tgrp D.fixed.stack D.fixed.action).left)
    (_prod : IsTwoCartesian p uMap(a, qMap D.fixed) (Fₛ).toBase (schemeStackMap a.pair.torsorObject.E.hom))
    (_coord : O.transition.vcomp (actFst (G := (Tₛ).X) (Fₛ).toBase) =
      (a.cechGroupTransition (qMap D.fixed)).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left))
    (dF : étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap D.fixed)).left
          (stackFiniteLocallyFree_dual N₁)] ⟶
        étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap D.fixed)).left
          (stackFiniteLocallyFree_dual N₀)])
    (j : (dmStackDerivedPullback cov(a, D.fixed) hMF hP).obj
          (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
            (i₀ := -1) (i₁ := 0) dF (by decide))) ≅
          (dmStackDerivedPullback p hFₛ hP).obj (Wₛ).movingCoproduct.cocone.pt),
      DmEquivariantTorsorObjectMarking cov(a, D.fixed) p aₛ O hFₛ hP hMF
        (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
        (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) j R.moving.movingDescent := by
  refine Exists.elim ((isDescendedMovingCoefficient_iff_labelled R (-1) N₁).mp hN₁) ?_
  intro ε hn
  refine Exists.elim ((isDescendedMovingCoefficient_iff_labelled R 0 N₀).mp hN₀) ?_
  intro ε₀ hm
  refine Exists.elim ((isLabelledQuotientModuleLinearization_iff ..).mp hn) ?_
  intro w hn
  refine Exists.elim ((isLabelledQuotientModuleLinearization_iff ..).mp hm) ?_
  intro w' hm
  have hc := splitTorus_labelled_cell_unique D.inclusion.stack Tₛ
    (splitTorusOverSpecIso k (ULift (Fin 1))) w' w
  have hm' := isQuotientModuleLinearization_of_cell_eq _ _ _ _ _ _ _ _ _ hc hm
  have hall := fixedMarkedAtlas (D := D) Tₛ (splitTorusOverSpecIso k (ULift (Fin 1))) w a
  have hP := hall.1
  have hp := hall.2
  refine Exists.elim hp ?_
  intro p he
  refine Exists.elim he ?_
  intro e hs
  refine Exists.elim hs ?_
  intro sq ho
  refine Exists.elim ho ?_
  intro O h
  have ha := h.1
  have hp := h.2.1
  have coord := h.2.2.1
  have route := h.2.2.2.2
  refine ⟨hP, p, O, isTwoCartesian_of_withCell ha, isTwoCartesian_of_withCell hp, coord, ?_⟩
  have hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (aₛ).smul := by
    rw [trivialDmStackGroupAction_smul_eq_proj]
    exact twoFibreProductSnd_isRepresentableWith (schemeOverStack (Tₛ).X).toBase (Fₛ).toBase
      (schemeStackMap_representableFlat (Tₛ).X.hom)
  exact goodPairMarking_of_quotient (X := Fₛ) (G := (Tₛ).X) (qMap D.fixed) a p hP hMF hFₛ aₛ
    (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) _ R.moving.movingDescent
    R.moving.bundles R.moving.twoTerm hf O
    (stackActionQuotientAtlasMap Tgrp D.fixed.stack D.fixed.action).left sq w.cell
    (stackFiniteLocallyFree_dual N₁) (stackFiniteLocallyFree_dual N₀) ε ε₀ hn hm' route

end HodgeAtoms
