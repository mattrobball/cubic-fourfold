module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_square.api
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The projections of a sum of pulled-back bundles form the product over the
field, and take its universal section to the two component sections. -/
theorem bigJFixed_product_bundle_squares {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))} {r s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (E : StackFiniteLocallyFreeModule X.X) (F : StackFiniteLocallyFreeModule Y.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 s F)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection P.X hP.1 (r+s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback x.left E)
        (stackFiniteLocallyFree_pullback y.left F))) :
    let A := stackFiniteLocallyFree_pullback x.left E
    let B := stackFiniteLocallyFree_pullback y.left F
    ∃ (v : StackOver.Hom (bundleTotalSpace hP.1 U) (bundleTotalSpace hX.1 V))
      (w : StackOver.Hom (bundleTotalSpace hP.1 U) (bundleTotalSpace hY.1 W)),
      IsTwoCartesian v.left w.left (bundleTotalSpace hX.1 V).toBase (bundleTotalSpace hY.1 W).toBase ∧
      v.left.vcomp V.proj = U.proj.vcomp x.left ∧ w.left.vcomp W.proj = U.proj.vcomp y.left ∧
      ∀ z : U.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (op ((map v.left).obj z)))
          ((stackFiniteLocallyFree_biprod_fst A B).val.app (op ((map U.proj).obj z))
            (U.universal.1 (op z))) ∧
        HEq (W.universal.1 (op ((map w.left).obj z)))
          ((stackFiniteLocallyFree_biprod_snd A B).val.app (op ((map U.proj).obj z))
            (U.universal.1 (op z))) := by
  intro A B
  obtain ⟨L, hL⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec P.X hP.1 r A
    (stackFiniteLocallyFree_pullback_rank x.left E r V.rank_eq)
  obtain ⟨R, hR⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec P.X hP.1 s B
    (stackFiniteLocallyFree_pullback_rank y.left F s W.rank_eq)
  obtain ⟨a, ha, ca, sa⟩ := exists_bundleTotalMap_of_pullback hX.1 hP.1 x.left E V L
  obtain ⟨b, hb, cb, sb⟩ := exists_bundleTotalMap_of_pullback hY.1 hP.1 y.left F W R
  let l := sectionProductFst (V₁ := L) (V₁₂ := U) hP
  let k := sectionProductSnd (V₂ := R) (V₁₂ := U) hP
  have hl : l.left.vcomp L.proj = U.proj := sectionProductFst_proj (V₁ := L) (V₁₂ := U) hP
  have hk : k.left.vcomp R.proj = U.proj := sectionProductSnd_proj (V₂ := R) (V₁₂ := U) hP
  have hv : (l.left.vcomp a).vcomp V.proj = U.proj.vcomp x.left := by
    rw [strongTrans_vcomp_assoc, ha, ← strongTrans_vcomp_assoc, hl]
  have hw : (k.left.vcomp b).vcomp W.proj = U.proj.vcomp y.left := by
    rw [strongTrans_vcomp_assoc, hb, ← strongTrans_vcomp_assoc, hk]
  let v : StackOver.Hom (bundleTotalSpace hP.1 U) (bundleTotalSpace hX.1 V) :=
    Over.homMk (l.left.vcomp a) (by
      change (l.left.vcomp a).vcomp (V.proj.vcomp X.toBase) = U.proj.vcomp P.toBase
      rw [← strongTrans_vcomp_assoc, hv, strongTrans_vcomp_assoc]
      exact congrArg (U.proj.vcomp ·) x.w)
  let w : StackOver.Hom (bundleTotalSpace hP.1 U) (bundleTotalSpace hY.1 W) :=
    Over.homMk (k.left.vcomp b) (by
      change (k.left.vcomp b).vcomp (W.proj.vcomp Y.toBase) = U.proj.vcomp P.toBase
      rw [← strongTrans_vcomp_assoc, hw, strongTrans_vcomp_assoc]
      exact congrArg (U.proj.vcomp ·) y.w)
  refine ⟨v, w, ?_, hv, hw, ?_⟩
  · have lk : IsTwoCartesian l.left k.left L.proj R.proj :=
      sectionProductFirstSquare (V₁ := L) (V₂ := R) (V₁₂ := U) hP
    have vb : IsTwoCartesian a (L.proj.vcomp y.left) (V.proj.vcomp X.toBase) Y.toBase :=
      isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap xy)
        (isTwoCartesian_swap ca) rfl rfl)
    have wl : IsTwoCartesian w.left l.left W.proj (L.proj.vcomp y.left) :=
      isTwoCartesian_paste_left cb (isTwoCartesian_swap lk) rfl rfl
    exact isTwoCartesian_paste_left vb (isTwoCartesian_swap wl) rfl rfl
  intro z
  have aux {C : Type 1} [Category.{0} C] (D : Cᵒᵖ ⥤ Type) {a b : C} (h : a = b)
      (d : D.obj (op b)) : HEq (D.map (eqToHom h).op d) d := by
    subst a
    simp
  constructor
  · refine (sa ((map l.left).obj z)).trans ?_
    let j := sectionProductFstLift (V₁ := L) (V₁₂ := U) hP
    have hj : l.left = j := sectionProductFst_left_eq_lift_pub (V₁ := L) (V₁₂ := U) hP
    rw [hj] at hl ⊢
    have e : (map U.proj).obj z = cartesianBundleSectionStack_base (bundleSectionSheaf P.X A) j z :=
      (congrArg (fun f => (map f).obj z) hl.symm).trans
        (cartesianBundleSectionStack_base_eq (bundleSectionSheaf P.X A) j z).symm
    have u := hL (Y := U.total) j z
    have d := sectionProductFstLift_sec_formula (V₁ := L) (V₁₂ := U) hP z e
    refine (heq_of_eq u).trans (HEq.trans ?_ (heq_of_eq d))
    let D := A.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    exact (aux D _ _).trans (aux D e _).symm
  · refine (sb ((map k.left).obj z)).trans ?_
    let j := sectionProductSndLift (V₂ := R) (V₁₂ := U) hP
    have hj : k.left = j := sectionProductSnd_left_eq_lift_pub (V₂ := R) (V₁₂ := U) hP
    rw [hj] at hk ⊢
    have e : (map U.proj).obj z = cartesianBundleSectionStack_base (bundleSectionSheaf P.X B) j z :=
      (congrArg (fun f => (map f).obj z) hk.symm).trans
        (cartesianBundleSectionStack_base_eq (bundleSectionSheaf P.X B) j z).symm
    have u := hR (Y := U.total) j z
    have d := sectionProductSndLift_sec_formula (V₂ := R) (V₁₂ := U) hP z e
    refine (heq_of_eq u).trans (HEq.trans ?_ (heq_of_eq d))
    let D := B.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    exact (aux D _ _).trans (aux D e _).symm

end HodgeAtoms
