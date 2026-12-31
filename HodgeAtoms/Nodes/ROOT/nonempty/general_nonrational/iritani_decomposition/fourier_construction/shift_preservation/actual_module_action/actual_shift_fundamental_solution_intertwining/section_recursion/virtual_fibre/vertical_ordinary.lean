module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.ordinary_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.ordinary_finish
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.fundamental
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

public section

open Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- The whole stack is a closed substack of itself: the identity lifts to an equivalence onto it, and the
inclusion is a proper open immersion. A class whose image under the lift is the restriction of `v` is `v`. -/
theorem exists_equiv_closedSubstack_top {M : StackOver SC} (hM : IsSeparatedDMFiniteType M) :
    ∃ (L : ClosedSubstack M.X) (g : StackOver.Hom M (L.toStackOver M)),
      g.left.IsFiberwiseEquiv ∧
      (g ≫ L.inclusionOver M : M.toOver ⟶ M.toOver) = 𝟙 M.toOver ∧
      ∃ (hp : IsSeparatedDMFiniteType (L.toStackOver M))
        (_ : IsProperMorphismDMStacks hp hM (L.inclusionOver M))
        (ho : representableOpenImmersion M.X.toSchPseudofunctor
          (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left),
        ∀ (hg : IsProperMorphismDMStacks hM hp g) (d : ℤ) (z v : rationalChowGroup M.X d),
          chowProperPushforward ℂ d hM hp g hg z =
            openChowRestriction hp hM (L.inclusionOver M) ho d v → z = v := by
  let L := ClosedSubstack.top M.X
  have hL : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : M.X.toSchPseudofunctor.obj T),
      L.objects.prop T (((𝟙 M.toOver : StackOver.Hom M M).left.app T).toFunctor.obj w) := by
    intro T w
    rw [ClosedSubstack.top_objects_prop]
    trivial
  let g : StackOver.Hom M (L.toStackOver M) := L.liftOverStack (𝟙 M.toOver) hL
  have hgi : (g ≫ L.inclusionOver M : M.toOver ⟶ M.toOver) = 𝟙 M.toOver :=
    Over.OverMorphism.ext (L.liftOverStack_comp (𝟙 M.toOver) hL)
  have hge : g.left.IsFiberwiseEquiv := by
    refine L.liftOverStack_isFiberwiseEquiv (𝟙 M.toOver) hL (fun T => ?_) (fun T => ?_)
      (fun T x _ => ⟨x, ⟨Iso.refl _⟩⟩)
    · exact inferInstanceAs (𝟭 (M.X.toSchPseudofunctor.obj T)).Full
    · exact inferInstanceAs (𝟭 (M.X.toSchPseudofunctor.obj T)).Faithful
  have hie : (L.inclusionOver M).left.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    exact closedSubstack_top_ι_isEquivalence M.X ⟨op T⟩
  have hp := isSeparatedDMFiniteType_closedSubstack M hM L
  have hi := (equiv_isProper_flat_pureDimensionZero hp hM (L.inclusionOver M) hie).1
  have hid : representableOpenImmersion M.X.toSchPseudofunctor M.X.toSchPseudofunctor
      (𝟙 M.X.toSchPseudofunctor) := by
    rw [representableOpenImmersion_iff]
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 M.X.toSchPseudofunctor)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro W
    refine ⟨W, Iso.refl _, ?_⟩
    have h : yoneda.preimage ((Iso.refl (yoneda.obj W)).inv ≫ 𝟙 (yoneda.obj W)) = 𝟙 W := by simp
    rw [h]
    infer_instance
  have ho : representableOpenImmersion M.X.toSchPseudofunctor
      (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left := by
    have h := representableOpenImmersion_vcomp_of_isFiberwiseEquiv (L.inclusionOver M).left hie
      (𝟙 M.X.toSchPseudofunctor) hid
    have e : (L.inclusionOver M).left.vcomp (𝟙 M.X.toSchPseudofunctor) = (L.inclusionOver M).left :=
      congrArg CommaMorphism.left
        (Category.comp_id (show (L.toStackOver M).toOver ⟶ M.toOver from L.inclusionOver M))
    rwa [e] at h
  refine ⟨L, g, hge, hgi, hp, hi, ho, fun hg d z v h => ?_⟩
  have key : ∀ x : rationalChowGroup M.X d,
      chowProperPushforward ℂ d hp hM (L.inclusionOver M) hi
        (chowProperPushforward ℂ d hM hp g hg x) = x := by
    intro x
    rw [← chowProperPushforward_of_comp_eq hM hp hM d g (L.inclusionOver M) (𝟙 M.toOver) hgi hg hi
      (dmStackProperIdentity M hM) x, (chowProperPushforward_id ℂ d hM).2]
    rfl
  rw [← key z, h, ← key v, openChowRestriction_push_self hM L hp ho hi]

attribute [local irreducible] markedMapPull markedMapPullComp in
attribute [local instance_reducible] StackOver.toOver StackOver.ofSlice stableMapDMRealization in
/-- On the stable maps to the fibres of `Yb` over `B` the ordinary obstruction theory can be taken on the
universal curve over the curves of `B`, relative to a smooth stack `D'` of curves whose base change to
`B` are the curves of `B`. It gives the virtual class. -/
theorem verticalOrdinaryFamily
    {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] (d : ℕ)
    (Yb : Over B) [IsIntegral Yb.left] [IsProjective (Yb.hom ≫ b₀)]
    [SmoothOfRelativeDimension d (Yb.hom ≫ b₀)] :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yb.left
        structureMap := Yb.hom ≫ b₀
        smooth := SmoothOfRelativeDimension.smooth d _ }
    letI hs : Smooth V.structureMap := V.smooth
    ∀ (n : ℕ) (m : Fin n) (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
      let M := stableMapDMRealization V n β
      let D := degreeStableMapProperty V n β
      letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
      let Q := stableMapObjectProperty V.structureMap n
      ∀ (hM : IsSeparatedDMFiniteType M) (bm : StackInGroupoids.Hom M.X (schemeStack B))
        (_ : bm.vcomp (schemeStackMap b₀) = M.toBase)
        (Φ : M.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm))
        (_ : Nonempty ((show M.X.toSchPseudofunctor ⟶ _ from sliceExtensionMap D.ι) ≅
          (Φ ≫ (verticalStableMapComparison Yb.hom b₀ n m).choose) ≫ sliceExtensionMap Q.ι))
        (pcur : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
        (mp : liftStrongTrans.{1} pcur ≫ markedCurveStackLiftToFamilies n B ≅
          forgetfulMorphism Yb.hom n)
        (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
        (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
        (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let pp : St[M.X] ⟶ St[BB.X] := Φ ≫ sliceExtensionMap pcur
      let qq : St[CC.X] ⟶ St[BB.X] :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let U := twoFibreProductStack pp qq
      let r : St[U] ⟶ St[M.X] := TauCeti.Stack.twoFiberProduct.fst pp qq
      let ρ₂ : St[U] ⟶ St[CC.X] := TauCeti.Stack.twoFiberProduct.snd pp qq
      let ec₂ := twoFibreProductComm pp qq
      ∀ (_ : IsDeligneMumford U) (_ : hasAffineNodalSchemeCharts r)
        (F : St[U] ⟶ St[schemeStack V.scheme]) (_ : IsMixedStableMapTargetMap Yb n Φ pcur mp F),
      let C := StackOver.mk BB.X (BB.toBase.vcomp (schemeStackMap b₀))
      ∃ (D' : StackOver SC) (hD : SmoothAlgebraicStackOfDimension D' ((n : ℤ) - 3))
        (q : StackOver.Hom M D') (π : StackOver.Hom C D')
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
        (_ : IsTwoCartesian π.left BB.toBase D'.toBase (schemeStackMap b₀))
        (e : (𝟙 St[M.X] ≫ q.left : St[M.X] ⟶ St[D'.X]) ≅ pp ≫ π.left)
        (C₁ : StackInGroupoids.{0}) (q₁ : St[C₁] ⟶ St[D'.X]) (ρ₁ : St[U] ⟶ St[C₁])
        (ec₁ : (r ≫ q.left : St[U] ⟶ St[D'.X]) ≅ ρ₁ ≫ q₁)
        (is₁ : StackInGroupoids.Hom C₁ (schemeStack SC) →
          StackInGroupoids.Hom U (schemeStack Yb.left) → Prop)
        (D₁ : StableMapRelativePOTData (U := U) V.structureMap ((n : ℤ) - 3) M
          q.left q₁ r ρ₁ ec₁ is₁)
        (_ : F = D₁.F)
        (j : St[CC.X] ⟶ St[C₁]) (dc : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
        (βc : (qq ≫ π.left : St[CC.X] ⟶ St[D'.X]) ≅ j ≫ q₁)
        (_ : (CC.toBase ≫ schemeStackMap b₀ : St[CC.X] ⟶ St[schemeStack SC]) ≅ j ≫ D₁.h)
        (_ : Bicategory.whiskerRightIso (Bicategory.rightUnitor r ≪≫ (Bicategory.leftUnitor r).symm) q.left ≪≫
            ((Bicategory.associator (𝟙 St[U]) r q.left) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) ec₁ ≪≫
              (Bicategory.associator (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso dc q₁ ≪≫ Bicategory.associator ρ₂ j q₁) =
          ((Bicategory.associator r (𝟙 St[M.X]) q.left) ≪≫ Bicategory.whiskerLeftIso r e ≪≫
            (Bicategory.associator r pp π.left).symm ≪≫ Bicategory.whiskerRightIso ec₂ π.left ≪≫ Bicategory.associator ρ₂ qq π.left) ≪≫
            Bicategory.whiskerLeftIso ρ₂ βc)
        (t₁ t₀ : ℕ) (J : BehrendFantechiConeWitness hM hD q D₁.pot t₁ t₀),
        let d := (n : ℤ) - 3 + t₀ - t₁
        d = gwVirtualDimension V n β ∧
        behrendFantechiVirtualClass hM hD q D₁.pot J = virtualFundamentalClass V n β d := by
  intro V n m β M D Q hM bm wb Φ hb hv pc mp bg bs cg cs BB CC pp qq U r ρ₂ ec₂ hU hnc F hF C
  have hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
  have hs : Smooth V.structureMap := V.smooth
  refine Exists.elim (exists_equiv_closedSubstack_top hM) fun L h => h.elim fun g h =>
    h.elim fun hge h => h.elim fun hgi h => h.elim fun hp h => h.elim fun hi h => h.elim fun ho hcl => ?_
  let k : StackOver.Hom M M := (g ≫ L.inclusionOver M : M.toOver ⟶ M.toOver)
  have hkl : k.left = 𝟙 St[M.X] := congrArg CommaMorphism.left hgi
  have hf : bm = pp.vcomp BB.toBase := (vcomp_sliceExtensionMap_vcomp_sliceToBase Φ pc bm hb).symm
  have hc : Nonempty ((show St[M.X] ⟶ sliceExtension D.fullsubcategory from k.left) ≫
      sliceExtensionMap D.ι ≅ (Φ ≫ (verticalStableMapComparison Yb.hom b₀ n m).choose) ≫
        sliceExtensionMap Q.ι) := by
    refine hv.map fun e => ?_
    rw [hkl]
    exact Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _ ≪≫ e
  have ht := verticalOrdinaryPullback b₀ d Yb M bm wb n m Φ pc mp bg bs cg cs β k F hc hF hf
  refine ht.elim fun D' h => h.elim fun hD h => h.elim fun C₁ h => h.elim fun p h =>
    h.elim fun q₁ h => h.elim fun A h => ?_
  obtain ⟨ab, H, hw, heval⟩ := h
  have hk : IsRepresentableWith (HoldsViaSome @Etale) k.left :=
    compositionRepresentableEtale _ _ (isRepresentableEtale_of_isFiberwiseEquiv _ hge)
      (isRepresentableWith_etale_of_representableOpenImmersion ho)
  have hqqb : qq ≫ BB.toBase = CC.toBase := sliceExtensionMap_comp_sliceToBase _
  have geom := verticalOrdinaryFinish b₀ BB CC C₁ k p q₁ hw pp qq BB.toBase CC.toBase rfl
    hqqb ⟨eqToIso hqqb⟩ A.h A.F F heval
  refine geom.elim fun π h => h.elim fun hπ h => h.elim fun hcart h => h.elim fun e h =>
    h.elim fun ρ₁ h => h.elim fun ec₁ h => h.elim fun θ h => h.elim fun sq h =>
    h.elim fun eρ h => h.elim fun comm h => h.elim fun eF h =>
    h.elim fun j h => h.elim fun dc h => h.elim fun βc h => h.elim fun δ coh => ?_
  have res := verticalRestrictedClass V n β M hM d D' hD p C₁ q₁ A ab H hM L g hge hp hi ho hw
  refine res.elim fun E h => h.elim fun a h => h.elim fun he h => h.elim fun he' h =>
    h.elim fun t₁ h => h.elim fun t₀ h => h.elim fun J h => h.elim fun hgp hj => ?_
  have nod := twoFibreProductFst_nodal_inputs_of_slice Yb n hM Φ pc mp bg bs cg cs
  have lift := verticalEtaleTheory V n β M hM D' hD p C₁ q₁ A ab H k hw hk U hU r hnc nod F
    ρ₁ ec₁ θ sq eρ comm eF E a he he'
  refine lift.elim fun D₁ h => ?_
  have ep := h.2.2
  subst E
  refine ⟨D', hD, (show StackOver.Hom M D' from Over.homMk (k.left.vcomp p.left) hw), π, hπ, hcart, e,
    C₁, q₁, ρ₁, ec₁, _, D₁, h.1, j, dc, βc, ?_, coh, t₁, t₀, J, hj.1, hcl hgp _ _ _ hj.2⟩
  rw [← h.2.1]
  exact δ

end HodgeAtoms
