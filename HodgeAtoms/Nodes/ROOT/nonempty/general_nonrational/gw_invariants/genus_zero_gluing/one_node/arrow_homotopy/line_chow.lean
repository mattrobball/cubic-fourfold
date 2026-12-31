module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_two_iso
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- The Gysin map on the class of a closed substack which is flat over a stack of pure dimension `n`, in
an equal degree. -/
theorem refinedGysin_closedSubstack_of_flat_degree {Y' Y Z : StackOver S}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (c : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint Y.X, HasDimensionAt Y x n)
    (V : ClosedSubstack Z.X) (r : ℕ)
    (hflat : IsFlatMorphismDMStacks ((V.inclusionOver Z).left.vcomp g.left))
    (hpure : IsPureRelativeDimensionDMStacks ((V.inclusionOver Z).left.vcomp g.left) r)
    (a : ℤ) (ha : a = n + (r : ℤ)) :
    refinedGysin hY' hY hZ i g c hi a (closedSubstackFundamentalChowClass Z hZ V a) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
        (twoFibreProduct_dmFiniteType hY' hY hZ i g)
        (V.inverseImage (StackOver.twoFibreProductFst g i).left) (a - (c : ℤ)) := by
  subst ha
  exact refinedGysin_closedSubstack_of_flat hY' hY hZ i g c hi n hn hdim V r hflat hpure

/-- The inverse image of a closed substack along a composite is the iterated inverse image. -/
theorem closedSubstack_inverseImage_comp {A B C : StackInGroupoids.{0}} (Z : ClosedSubstack C)
    (f : StackInGroupoids.Hom B C) (g : StackInGroupoids.Hom A B) :
    (Z.inverseImage f).inverseImage g = Z.inverseImage (g.vcomp f) := by
  refine le_antisymm (ClosedSubstack.le_iff.mpr fun T x hx => ?_)
    (ClosedSubstack.le_iff.mpr fun T x hx => ?_)
  · rw [ClosedSubstack.mem_inverseImage_iff] at hx ⊢
    exact (ClosedSubstack.mem_inverseImage_iff Z f T _).mp hx
  · rw [ClosedSubstack.mem_inverseImage_iff] at hx ⊢
    exact (ClosedSubstack.mem_inverseImage_iff Z f T _).mpr hx

/-- Every rational Chow class on an open substack of `Y × A¹` is the flat pullback of a class of `Y`. -/
theorem lineProduct_open_chow_surjective {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y)
    (T : ClosedSubstack (arrowHomotopyProdA1 (K := K) Y).X)
    (hU : IsSeparatedDMFiniteType (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1)
    (r : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1 Y)
    (hr : r = @CategoryStruct.comp _ _ (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver
      (arrowHomotopyProdA1 (K := K) Y).toOver Y.toOver
      (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 (arrowHomotopyProdFst (K := K) Y))
    (flat : IsFlatMorphismDMStacks r.left) (pure : IsPureRelativeDimensionDMStacks r.left 1)
    (k : ℤ) : Function.Surjective (rationalChowFlatPullback hU hY r flat 1 pure k) := by
  intro z
  have hProd : IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) Y) :=
    arrowHomotopyProdA1_isSeparatedDMFiniteType Y hY
  obtain ⟨_, _, _, hjflat, hjdim, _, _⟩ :=
    chowLocalizationSequence (arrowHomotopyProdA1 (K := K) Y) T hProd
  obtain ⟨hfP, hpP⟩ := lineProduct_fst_flat_pure hY
  have hProdSurj : Function.Surjective (rationalChowFlatPullback hProd hY
      (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k) :=
    lineProduct_chow_surjective hY hProd hfP hpP k
  obtain ⟨y0, hy0⟩ := rationalChow_openComplement_restriction_surjective
    (arrowHomotopyProdA1 (K := K) Y) T hProd hU hjflat hjdim (k + ((1 : ℕ) : ℤ)) z
  obtain ⟨α, hα⟩ := hProdSurj y0
  refine ⟨α, ?_⟩
  obtain ⟨hfg, hfgd, hcomp⟩ := rationalChowFlatPullback_comp hU hProd hY
    (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 (arrowHomotopyProdFst (K := K) Y)
    hjflat hfP 0 1 hjdim hpP k
  have h1 := hcomp α
  rw [hα] at h1
  subst hr
  have h2 : rationalChowReindex (Int.add_zero (k + ((1 : ℕ) : ℤ)))
        (rationalChowFlatPullback hU hProd
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 hjflat 0 hjdim (k + ((1 : ℕ) : ℤ)) y0)
      = rationalChowFlatPullback hU hY
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
            arrowHomotopyProdFst (K := K) Y)
          flat 1 pure k α := by
    rw [← h1]
    exact (rationalChowReindex_trans_apply _ _ _).trans
      ((rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _))
  rw [hy0] at h2
  exact h2.symm

set_option backward.isDefEq.respectTransparency true in
/-- Let `q` followed by `w` be isomorphic to `u1` followed by `j`, and let `q₂` followed by `wt` be isomorphic to `u1`
followed by the identity. Then for every `p` the composite of `q`, `w`, `p` is isomorphic to the composite of `q₂`,
`wt`, `j`, `p`. -/
theorem nonempty_iso_comp_of_two_cells {A B C D E F : StackInGroupoids.{0}}
    {q : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {q₂ : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {w : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {u1 : A.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    {wt : C.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    {j : E.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {p : D.toSchPseudofunctor ⟶ F.toSchPseudofunctor}
    (c1 : @Iso _ (Bicategory.homCategory A.toSchPseudofunctor D.toSchPseudofunctor) (q ≫ w) (u1 ≫ j))
    (c2 : @Iso _ (Bicategory.homCategory A.toSchPseudofunctor E.toSchPseudofunctor) (q₂ ≫ wt)
      (u1 ≫ 𝟙 E.toSchPseudofunctor)) :
    Nonempty (@Iso _ (Bicategory.homCategory A.toSchPseudofunctor F.toSchPseudofunctor)
      (q ≫ (w ≫ p)) (q₂ ≫ (wt ≫ (j ≫ p)))) := by
  constructor
  refine (Bicategory.associator q w p).symm.trans ?_
  refine (Bicategory.whiskerRightIso c1 p).trans ?_
  refine (Bicategory.associator u1 j p).trans ?_
  refine ((Bicategory.whiskerLeftIso _ (Bicategory.leftUnitor _).symm).trans
    (Bicategory.associator _ _ _).symm).trans ?_
  refine (Bicategory.whiskerRightIso c2.symm _).trans ?_
  exact Bicategory.associator _ _ _

/-- Let `U` be an open substack of `Y × A¹` and let `i` be a `K`-point of `A¹` whose fibre in `U` is flat
of relative dimension zero over `Y`. The Gysin map of `i` sends the pullback to `U` of a class of `Y` to the
pullback of this class to the fibre of `U` over `i`. -/
theorem lineProduct_open_gysin {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y)
    (T : ClosedSubstack (arrowHomotopyProdA1 (K := K) Y).X)
    (hU : IsSeparatedDMFiniteType (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1)
    (r : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1 Y)
    (hr : r = @CategoryStruct.comp _ _ (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver
      (arrowHomotopyProdA1 (K := K) Y).toOver Y.toOver
      (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 (arrowHomotopyProdFst (K := K) Y))
    (flat : IsFlatMorphismDMStacks r.left) (pure : IsPureRelativeDimensionDMStacks r.left 1)
    (i : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)))
    (hi : IsStackRegularClosedImmersionOfCodimension 1 i.left)
    (t : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1
      (arrowHomotopyA1Stack (K := K)))
    (ht : Nonempty (((T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left ≫
      (arrowHomotopyProdSnd (K := K) Y).left :
        (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor ⟶ _) ≅ t.left))
    (s : StackOver.Hom (StackOver.twoFibreProduct t i) Y)
    (hs : s = @CategoryStruct.comp _ _ (StackOver.twoFibreProduct t i).toOver
      (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver Y.toOver
      (StackOver.twoFibreProductFst t i) r)
    (sflat : IsFlatMorphismDMStacks s.left) (spure : IsPureRelativeDimensionDMStacks s.left 0)
    (k : ℤ) (α : rationalChowGroup Y.X k) :
    rationalChowReindex (show k + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
      (refinedGysin (arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K))
        (arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)) hU i t 1 hi _
        (rationalChowFlatPullback hU hY r flat 1 pure k α)) =
      rationalChowFlatPullback
        (twoFibreProduct_dmFiniteType (arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K))
          (arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)) hU i t) hY s sflat 0 spure k α := by
  have hPt : IsSeparatedDMFiniteType (arrowHomotopyPtStack (K := K)) :=
    arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K)
  have hA1 : IsSeparatedDMFiniteType (arrowHomotopyA1Stack (K := K)) :=
    arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)
  have hProd : IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) Y) :=
    arrowHomotopyProdA1_isSeparatedDMFiniteType Y hY
  obtain ⟨_, _, _, hjflat, hjdim, _, _⟩ :=
    chowLocalizationSequence (arrowHomotopyProdA1 (K := K) Y) T hProd
  obtain ⟨hfP, hpP⟩ := lineProduct_fst_flat_pure hY
  have hW : IsSeparatedDMFiniteType
      (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i) :=
    twoFibreProduct_dmFiniteType hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y)
  have hφequiv : StackInGroupoids.Hom.IsFiberwiseEquiv
      ((StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left.vcomp
        (arrowHomotopyProdFst (K := K) Y).left) :=
    lineProduct_fibre Y i
  obtain ⟨_, hφflat, hφpure⟩ := equiv_isProper_flat_pureDimensionZero hW hY
    (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
      StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
        arrowHomotopyProdFst (K := K) Y) hφequiv
  -- The product case: Gysin along `snd` of the pullback from `Y` is the pullback from `Y`.
  have hprod : ∀ β : rationalChowGroup Y.X k,
      rationalChowReindex (show k + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
        (refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k β)) =
      rationalChowFlatPullback hW hY
        (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
            arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k β := by
    intro β
    have hmap : (rationalChowReindex
          (show k + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)).comp
          ((refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi
            (k + ((1 : ℕ) : ℤ))).comp
            (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k)) =
        rationalChowFlatPullback hW hY
          (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver
            from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
              arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k := by
      apply rationalChowGroup_linearMap_ext hY k
      intro ⟨T₁, hTdim, hk0⟩
      rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY T₁ k ⟨hTdim, hk0⟩]
      simp only [LinearMap.comp_apply]
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hProd hY
        (arrowHomotopyProdFst (K := K) Y) hfP hpP T₁.W]
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hW hY
        (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver
          from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
            arrowHomotopyProdFst (K := K) Y) hφflat hφpure T₁.W]
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d := ⟨k.toNat, (Int.toNat_of_nonneg hk0).symm⟩
      obtain ⟨hVf, hVp⟩ := lineProduct_integral_flat (K := K) T₁ d (by simpa using hTdim)
      have hmain' := (refinedGysin_closedSubstack_of_flat_degree hPt hA1 hProd i
        (arrowHomotopyProdSnd (K := K) Y) 1 hi 1 zero_le_one
        (arrowHomotopyA1Stack_smoothAlgebraicStackOfDimension (K := K)).2.2
        (T₁.W.inverseImage (arrowHomotopyProdFst (K := K) Y).left) d hVf hVp
        ((d : ℤ) + ((1 : ℕ) : ℤ)) (by push_cast; ring)).trans
        (congrArg (fun R => closedSubstackFundamentalChowClass _ hW R
          (((d : ℤ) + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)))
          (closedSubstack_inverseImage_comp T₁.W (arrowHomotopyProdFst (K := K) Y).left
            (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left))
      rw [hmain']
      exact closedSubstackFundamentalChowClass_reindex hW _ _
    exact LinearMap.congr_fun hmap β
  obtain ⟨q, hqflat, hqpure, hcart, hflatEq⟩ := refinedGysin_flat hPt hA1 hProd hU i
    (arrowHomotopyProdSnd (K := K) Y) 1 hi
    (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 hjflat 0 hjdim (k + ((1 : ℕ) : ℤ))
  obtain ⟨htiso⟩ := ht
  obtain ⟨q₂, hq₂proper, _, hsqZ, _, htwo⟩ := refinedGysin_twoIso hPt hA1 hU i i
    (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
      (arrowHomotopyA1Stack (K := K)).toOver from
      (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
        arrowHomotopyProdSnd (K := K) Y)
    t 1 hi hi (Iso.refl _) htiso
  have hq₂equiv : q₂.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsqZ
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
  obtain ⟨_, hq₂flat, hq₂pure⟩ := equiv_isProper_flat_pureDimensionZero
    (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t)
    q₂ hq₂equiv
  obtain ⟨hfg, hfgd, hcomp⟩ := rationalChowFlatPullback_comp hU hProd hY
    (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 (arrowHomotopyProdFst (K := K) Y)
    hjflat hfP 0 1 hjdim hpP k
  subst hr
  subst hs
  have hcompα : rationalChowReindex
        (show k + ((1 + 0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback hU hY
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdFst (K := K) Y) flat 1 pure k α) =
      rationalChowFlatPullback hU hProd (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2
        hjflat 0 hjdim (k + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α) :=
    hcomp α
  have hg1 : refinedGysin hPt hA1 hU i
        (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
          (arrowHomotopyA1Stack (K := K)).toOver from
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
            arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hY
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdFst (K := K) Y) flat 1 pure k α) =
      rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) =
          (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)
        (refinedGysin hPt hA1 hU i
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) 1 hi ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hU hProd (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2
            hjflat 0 hjdim (k + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α))) := by
    have h := refinedGysin_reindex hPt hA1 hU i
      (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
        (arrowHomotopyA1Stack (K := K)).toOver from
        (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
          arrowHomotopyProdSnd (K := K) Y) 1 hi
      (show k + ((1 + 0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega)
      (show (k + ((1 + 0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) =
        ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)
      (rationalChowFlatPullback hU hY
        (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
            arrowHomotopyProdFst (K := K) Y) flat 1 pure k α)
    rw [hcompα] at h
    rw [h]
    exact ((rationalChowReindex_trans_apply _ _ _).trans
      ((rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _))).symm
  have hflatα : refinedGysin hPt hA1 hU i
        (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
          (arrowHomotopyA1Stack (K := K)).toOver from
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
            arrowHomotopyProdSnd (K := K) Y) 1 hi ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hProd (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2
          hjflat 0 hjdim (k + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α)) =
      rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
          ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure
          ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ))
          (refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi
            (k + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α))) :=
    LinearMap.congr_fun hflatEq _
  have htwoα : refinedGysin hPt hA1 hU i t 1 hi (k + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hY
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdFst (K := K) Y) flat 1 pure k α) =
      chowProperPushforward K ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ))
        (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t)
        q₂ hq₂proper
        (refinedGysin hPt hA1 hU i
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback hU hY
            (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
              (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                arrowHomotopyProdFst (K := K) Y) flat 1 pure k α)) :=
    (LinearMap.congr_fun (htwo (k + ((1 : ℕ) : ℤ))) _).symm
  have hprodα' : refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi
        (k + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α) =
      rationalChowReindex (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback hW hY
          (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver
            from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
              arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k α) := by
    have h := hprod α
    rw [← h]
    exact ((rationalChowReindex_trans_apply _ _ _).trans
      ((rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _))).symm
  obtain ⟨hfgqφ, hfgdqφ⟩ : IsFlatMorphismDMStacks
        ((show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶
            Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
              arrowHomotopyProdFst (K := K) Y)).left) ∧
      IsPureRelativeDimensionDMStacks
        ((show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶
            Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
              arrowHomotopyProdFst (K := K) Y)).left) (0 + 0) :=
    flat_and_pure_rel_dim_comp (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW hY q
      (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver
        from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
          arrowHomotopyProdFst (K := K) Y) hqflat hφflat 0 0 hqpure hφpure
  obtain ⟨hfgs, hfgds⟩ : IsFlatMorphismDMStacks
        ((show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from
            StackOver.twoFibreProductFst t i ≫
              (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
                (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                  arrowHomotopyProdFst (K := K) Y))).left) ∧
      IsPureRelativeDimensionDMStacks
        ((show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from
            StackOver.twoFibreProductFst t i ≫
              (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
                (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                  arrowHomotopyProdFst (K := K) Y))).left) (0 + 0) :=
    flat_and_pure_rel_dim_comp (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY q₂
      (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from
        StackOver.twoFibreProductFst t i ≫
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdFst (K := K) Y)) hq₂flat sflat 0 0 hq₂pure spure
  have hcell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
      (show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
        q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶
          Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
            arrowHomotopyProdFst (K := K) Y)).left
      (show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
        q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from
          StackOver.twoFibreProductFst t i ≫
            (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
              (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                arrowHomotopyProdFst (K := K) Y))).left := by
    letI : Category (Pseudofunctor.StrongTrans
        ((StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver.left).toSchPseudofunctor
        (Y.toOver.left).toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    have c1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct
            (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
              (arrowHomotopyA1Stack (K := K)).toOver from
              (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor)
          (G := (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor))
        (q.left.vcomp (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left)
        ((StackOver.twoFibreProductFst
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).left.vcomp
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left) :=
      Classical.choice hcart.twoCell
    have c2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct
            (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
              (arrowHomotopyA1Stack (K := K)).toOver from
              (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor)
          (G := (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor))
        (q₂.left.vcomp (StackOver.twoFibreProductFst t i).left)
        ((StackOver.twoFibreProductFst
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).left.vcomp (Pseudofunctor.StrongTrans.id ((T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor))) :=
      Classical.choice hsqZ.twoCell
    have c1' : @Iso _ (Bicategory.homCategory
          (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor
          (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor)
        (q.left ≫ (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left) ((StackOver.twoFibreProductFst (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left) := c1
    have c2' : @Iso _ (Bicategory.homCategory
          (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor
          (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor)
        (q₂.left ≫ (StackOver.twoFibreProductFst t i).left) ((StackOver.twoFibreProductFst (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).left ≫ 𝟙 ((T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor)) := c2
    exact Classical.choice (nonempty_iso_comp_of_two_cells (p := (arrowHomotopyProdFst (K := K) Y).left) c1' c2')
  have hisoα : rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY
        (show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶
            Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫
              arrowHomotopyProdFst (K := K) Y)) hfgqφ (0 + 0) hfgdqφ k α =
      rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY
        (show (StackOver.twoFibreProduct
          (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶
            (arrowHomotopyA1Stack (K := K)).toOver from
            (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
              arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from
          q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from
            StackOver.twoFibreProductFst t i ≫
              (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from
                (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫
                  arrowHomotopyProdFst (K := K) Y))) hfgs (0 + 0) hfgds k α :=
    LinearMap.congr_fun (dmFlatPullbackIsoInvariance _ hY _ _ hcell hfgqφ hfgs (0 + 0)
      hfgdqφ hfgds k) α
  obtain ⟨_, _, hcompqφ0⟩ := rationalChowFlatPullback_comp (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW hY q (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y)
    hqflat hφflat 0 0 hqpure hφpure k
  have hcompqφα : rationalChowReindex
        (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY (show (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y)) hfgqφ (0 + 0) hfgdqφ k α) =
      rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure (k + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hW hY (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k α) :=
    hcompqφ0 α
  obtain ⟨_, _, hcompq₂s0⟩ := rationalChowFlatPullback_comp (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY q₂ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y))
    hq₂flat sflat 0 0 hq₂pure spure k
  have hcompq₂sα : rationalChowReindex
        (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY (show (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y))) hfgs (0 + 0) hfgds k α) =
      rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂flat 0 hq₂pure (k + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α) :=
    hcompq₂s0 α
  have hcompq₂sα' : rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY (show (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y))) hfgs (0 + 0) hfgds k α =
      rationalChowReindex (show (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂flat 0 hq₂pure (k + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α)) := by
    rw [← hcompq₂sα]
    exact ((rationalChowReindex_trans_apply _ _ _).trans
      ((rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _))).symm
  have hfin : chowProperPushforward K (k + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper
        (rationalChowReindex (show (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂flat 0 hq₂pure (k + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α))) =
      rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α :=
    chowProperPushforward_flatPullback_of_equiv (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂equiv hq₂proper hq₂flat
      hq₂pure (k + ((0 : ℕ) : ℤ)) _
  have key : refinedGysin hPt hA1 hU i t 1 hi (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hU hY (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y) flat 1 pure k α) =
      rationalChowReindex (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α) := by
    calc refinedGysin hPt hA1 hU i t 1 hi (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hU hY (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y) flat 1 pure k α)
        = (chowProperPushforward K ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (refinedGysin hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hU hY (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y) flat 1 pure k α))) := htwoα
      _ = (chowProperPushforward K ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (refinedGysin hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) 1 hi ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback hU hProd (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 hjflat 0 hjdim (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α))))) := by rw [hg1]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (refinedGysin hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) 1 hi ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback hU hProd (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 hjflat 0 hjdim (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α)))) := by
          rw [chowProperPushforward_reindex]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α))))) := by
          rw [hflatα]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (refinedGysin hPt hA1 hProd i (arrowHomotopyProdSnd (K := K) Y) 1 hi (k + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback hProd hY (arrowHomotopyProdFst (K := K) Y) hfP 1 hpP k α))))) := by
          rw [chowProperPushforward_reindex]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure ((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) (rationalChowReindex (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowFlatPullback hW hY (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k α))))) := by
          rw [hprodα']
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hW q hqflat 0 hqpure (k + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback hW hY (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y) hφflat 0 hφpure k α))))) := by
          rw [rationalChowFlatPullback_reindex]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowReindex (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY (show (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from q ≫ (show (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i ≫ arrowHomotopyProdFst (K := K) Y)) hfgqφ (0 + 0) hfgdqφ k α))))) := by
          rw [← hcompqφα]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowReindex (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) hY (show (StackOver.twoFibreProduct (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y) i).toOver ⟶ Y.toOver from q₂ ≫ (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y))) hfgs (0 + 0) hfgds k α))))) := by
          rw [hisoα]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (chowProperPushforward K (((k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowReindex (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂flat 0 hq₂pure (k + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α))))))) := by
          rw [hcompq₂sα']
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowReindex (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega) (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂proper (rationalChowReindex (show (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ (arrowHomotopyA1Stack (K := K)).toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdSnd (K := K) Y)) (twoFibreProduct_dmFiniteType hPt hA1 hU i t) q₂ hq₂flat 0 hq₂pure (k + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α))))))) := by
          rw [chowProperPushforward_reindex, chowProperPushforward_reindex]
      _ = rationalChowReindex (show ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (show (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((k + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowReindex (congrArg (· + ((0 : ℕ) : ℤ)) (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega)) (rationalChowReindex (show k + ((0 + 0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α)))) := by
          rw [hfin]
      _ = rationalChowReindex (show k + ((0 : ℕ) : ℤ) = (k + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) by omega) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hU i t) hY (show (StackOver.twoFibreProduct t i).toOver ⟶ Y.toOver from StackOver.twoFibreProductFst t i ≫ (show (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.toOver ⟶ Y.toOver from (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2 ≫ arrowHomotopyProdFst (K := K) Y)) sflat 0 spure k α) := by
          simp only [rationalChowReindex_trans_apply]
  rw [key]
  exact (rationalChowReindex_trans_apply _ _ _).trans
    ((rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _))



end HodgeAtoms.Stack
