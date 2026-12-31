module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_agreement
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists
import HodgeAtoms.Nodes.«def».chow.branch_order_eq_length
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_heights
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.OrderOfVanishingChartComparison
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaChart.SpecLocalStalk
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # The identity-chart order on a scheme stack is the scheme principal coefficient

Step of `def.chow.stack_chow_scheme.div_forward.coeff_eq`: the chart order along the
identity chart of `h_U` equals the pushforward of the principal cycle on the reduced
closure `W`, under the function-field identification `e`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a locally Noetherian scheme `U`, a point `ξ` of `|h_U|`, an integral locally
Noetherian closed subscheme `i : W ⟶ U` presenting its closure, and
`e : K(W) ≃+* R(ξ)` inverse to generic-point evaluation, the identity-chart order of a
unit `f` at `y` equals the coefficient at `y` of the pushforward of the scheme principal
cycle of `e.symm f`. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.ord_atlas_eq"]
theorem div_forward_coeff_eq_ordAtlas_eq (U : Scheme.{u}) [IsLocallyNoetherian U]
    (ξ : StackPoints (schemeStack U)) (f : (functionField (schemeStack U) ξ)ˣ)
    (W : Scheme.{u}) (i : W ⟶ U) [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    [AlgebraicGeometry.IsClosedImmersion i]
    (hξi : StackPoints.ofScheme (schemeStackMap i) (genericPoint W) = ξ)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme (schemeStackMap i)))
    (hξW : ∀ t : Spec W.functionField,
      StackPoints.ofObj
        (((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
            ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ)
    (e : W.functionField ≃+* (functionField (schemeStack U) ξ))
    (he : e.symm.toRingHom =
      genericPointEvaluation (schemeStack U) ξ W (schemeStackMap i) hξW) (y : U) :
    ordAtlas (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y
        (f : functionField (schemeStack U) ξ) =
      AlgebraicCycle.map i height height
        (AlgebraicCycle.div (Units.map e.symm.toMonoidHom f)) y := by
  classical
  -- chart for identity
  set p : StackInGroupoids.Hom (schemeStack U) (schemeStack U) :=
    Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor with hp_def
  set S := ordAtlasSupport ξ p with hS_def
  set V := reducedClosedSubscheme S with hV_def
  set iV : V ⟶ U := reducedClosedSubschemeι S with hiV_def
  have hmemS : ∀ y : U, y ∈ (S : Set U) ↔ StackPoints.ofScheme p y ∈ closure {ξ} := by
    intro y
    simp [S, ordAtlasSupport]
  have hofW : ∀ w : W, StackPoints.ofScheme (schemeStackMap i) w =
      StackPoints.ofScheme p (i w) := by
    intro w
    have h1 : schemeStackMap i =
        (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map i)).vcomp p := by
      rw [schemeStackMap_def, hp_def]
      exact (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
        (CategoryTheory.Bicategory.rightUnitor
          (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map i)))).symm
    rw [h1]
    exact StackPoints.ofScheme_precomp p i w
  have hinjφ : Function.Injective (StackPoints.ofScheme p) := by
    rw [hp_def]
    exact (isHomeomorph_stackPointsOfScheme_id U).injective
  have hSrange : (S : Set U) = Set.range i := by
    ext y
    rw [hmemS, hclosure]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, hinjφ ?_⟩
      rw [← hw, hofW]
    · rintro ⟨w, rfl⟩
      exact ⟨w, hofW w⟩
  have hker_i : i.ker = Scheme.IdealSheafData.vanishingIdeal S := by
    have h := Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : TopologicalSpace.Closeds W)
    rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
      Scheme.IdealSheafData.map_bot] at h
    have himg : i '' ((⊤ : TopologicalSpace.Closeds W) : Set W) = (S : Set U) := by
      simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using hSrange.symm
    have hcl : TopologicalSpace.Closeds.closure (S : Set U) = S :=
      TopologicalSpace.Closeds.ext S.2.closure_eq
    rw [himg, hcl] at h
    exact h
  have hker_iV : iV.ker = Scheme.IdealSheafData.vanishingIdeal S :=
    Scheme.IdealSheafData.ker_subschemeι _
  let α : W ⟶ V := IsClosedImmersion.lift iV i (hker_iV.trans hker_i.symm).le
  let β : V ⟶ W := IsClosedImmersion.lift i iV (hker_i.trans hker_iV.symm).le
  have hαfac : α ≫ iV = i := IsClosedImmersion.lift_fac iV i _
  have hβfac : β ≫ i = iV := IsClosedImmersion.lift_fac i iV _
  haveI : AlgebraicGeometry.IsClosedImmersion iV := by
    rw [hiV_def]; exact reducedClosedSubschemeι_isClosedImmersion S
  let eVW : W ≅ V :=
    { hom := α
      inv := β
      hom_inv_id := by
        rw [← cancel_mono i, Category.assoc, hβfac, hαfac, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono iV, Category.assoc, hαfac, hβfac, Category.id_comp] }
  have heVW_hom : eVW.hom = α := rfl
  have heVW_inv : eVW.inv = β := rfl
  by_cases hy : y ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hy
    have hzmem : i w ∈ (S : Set U) := hSrange ▸ ⟨w, rfl⟩
    -- the lift of `i w` to `V` through the iso
    set z : V := α w with hz_def
    have hzx : iV z = i w := by
      have h := congrArg (fun g : W ⟶ U => g w) hαfac
      simpa [hz_def] using h
    have hcoz : Order.coheight z = Order.coheight w := by
      have h := coheight_iso eVW w
      simpa [hz_def, heVW_hom] using h
    have hRHS : AlgebraicCycle.map i height height
        (AlgebraicCycle.div (Units.map e.symm.toMonoidHom f)) (i w) =
        W.ord ((Units.map e.symm.toMonoidHom f : W.functionFieldˣ) : W.functionField) w := by
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion i
        (AlgebraicCycle.div (Units.map e.symm.toMonoidHom f)) w,
        AlgebraicCycle.div_apply]
    by_cases hw1 : Order.coheight w = 1
    · have hz1 : Order.coheight z = 1 := hcoz.trans hw1
      have hmain : ordAtlas p (i w) ((f : functionField (schemeStack U) ξ)) =
          W.ord ((Units.map e.symm.toMonoidHom f : W.functionFieldˣ) :
            W.functionField) w := by
        haveI : AlgebraicGeometry.IsReduced V := by rw [hV_def]; infer_instance
        haveI : IsLocallyNoetherian V := by
          rw [hV_def]
          exact LocallyOfFiniteType.isLocallyNoetherian (reducedClosedSubschemeι S)
        obtain ⟨c, d, hrep⟩ := ordAtlas_fraction_exists ξ f p z
        have hL : ordAtlas p (i w) ((f : functionField (schemeStack U) ξ)) =
            branchOrder (V.presheaf.stalk z) c d :=
          ordAtlas_eq_branchOrder p (i w) _ z hzx hz1 (c, d) hrep
        have hdim : Ring.KrullDimLE 1 (V.presheaf.stalk z) := by
          rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz1]; rfl
        have hbranch : branchOrder (V.presheaf.stalk z) c d =
            ((Ring.ord (V.presheaf.stalk z) c.val).toNat : ℤ) -
              ((Ring.ord (V.presheaf.stalk z) d.val).toNat : ℤ) :=
          branchOrder_eq_length _ c d
        have hval : ((Units.map e.symm.toMonoidHom f : W.functionFieldˣ) :
            W.functionField) = e.symm ((f : functionField (schemeStack U) ξ)) := by
          simp
        haveI : IsIso α := by rw [← heVW_hom]; exact Iso.isIso_hom eVW
        haveI : AlgebraicGeometry.IsIntegral V := IsIntegral.of_isIso α
        set y0 : V := genericPoint V with hy0_def
        set C : Scheme.{u} := cycleComponent V y0 with hC_def
        have hCiso : IsIso (cycleComponentι V y0) := by
          change IsIso (Scheme.IdealSheafData.vanishingIdeal
            (X := V) ⟨closure {y0}, isClosed_closure⟩).subschemeι
          rw [Scheme.isIso_subschemeι_iff_eq_bot,
            show (⟨closure {y0}, isClosed_closure⟩ : TopologicalSpace.Closeds V) = ⊤ from
              SetLike.ext' (genericPoint_spec V),
            Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
        let θs : W ≅ C := eVW.trans (asIso (cycleComponentι V y0)).symm
        have hθfac : θs.hom ≫ cycleComponentι V y0 = α := by
          simp [θs, heVW_hom, Category.assoc]
        have hθinvfac : θs.inv ≫ i = cycleComponentι V y0 ≫ iV := by
          have h1 : θs.inv = cycleComponentι V y0 ≫ β := by simp [θs, heVW_inv]
          rw [h1, Category.assoc, hβfac]
        have hθsurj : Function.Surjective θs.hom := by
          intro c
          refine ⟨θs.inv c, ?_⟩
          have h := congrArg (fun g : C ⟶ C => g c) θs.inv_hom_id
          simpa using h.symm
        haveI : IsDominant θs.hom :=
          ⟨by rw [denseRange_iff_closure_range, hθsurj.range_eq, closure_univ]⟩
        set wC : C := θs.hom w with hwC_def
        have hwC : cycleComponentι V y0 wC = z := by
          have h := congrArg (fun g : W ⟶ V => g w) hθfac
          rw [Scheme.Hom.comp_apply] at h
          exact h
        have hcomp : closure {y0} ∈ irreducibleComponents V := by
          refine ⟨isIrreducible_singleton.closure, ?_⟩
          intro K _ _
          rw [show closure {y0} = (Set.univ : Set V) from genericPoint_spec V]
          exact Set.subset_univ _
        have hξA : StackPoints.ofScheme p (iV y0) = ξ := by
          have hgen : θs.hom (genericPoint W) = genericPoint C :=
            θs.hom.genericPoint_eq_of_isDominant
          have hαgen : α (genericPoint W) = y0 := by
            have h := congrArg (fun g : W ⟶ V => g (genericPoint W)) hθfac
            rw [Scheme.Hom.comp_apply, hgen] at h
            rw [← h]
            exact HodgeAtoms.Chow.cycleComponentι_genericPoint (Y := V) y0
          have h2 : iV y0 = i (genericPoint W) := by
            have h3 := congrArg (fun g : W ⟶ U => g (genericPoint W)) hαfac
            rw [Scheme.Hom.comp_apply, hαgen] at h3
            exact h3
          rw [h2, ← hofW (genericPoint W)]
          exact hξi
        have hgood : AlgebraicGeometry.IsReduced (Spec C.functionField) ∧
            ∀ a : Spec C.functionField,
              StackPoints.ofObj ((p.app (.mk (op (Spec C.functionField)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec C.functionField ⟶ U)) from
                  ⟨⟨C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y0 ≫ iV⟩⟩)) a = ξ := by
          constructor
          · rw [affine_isReduced_iff]; infer_instance
          · intro a
            have hfield : IsField C.functionField := Field.toIsField _
            haveI : Subsingleton (Spec C.functionField) := by
              change Subsingleton (PrimeSpectrum (C.functionField : Type u))
              exact (PrimeSpectrum.subsingleton_iff_isField_of_isReduced).2 hfield
            have ha : a = ⊤ := Subsingleton.elim _ _
            subst ha
            let cK : Spec C.functionField ⟶ U :=
              C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y0 ≫ iV
            let q' : StackInGroupoids.Hom (schemeStack (Spec C.functionField))
                (schemeStack U) :=
              (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map cK)).vcomp p
            have hpre := StackPoints.ofScheme_precomp p cK (⊤ : Spec C.functionField)
            have hobj : StackPoints.ofScheme q' (⊤ : Spec C.functionField) =
                StackPoints.ofObj ((p.app (.mk (op (Spec C.functionField)))).toFunctor.obj
                  ⟨⟨cK⟩⟩) ⊤ :=
              StackPoints.ofScheme_eq_ofObj q' ⊤
            have hfrom : cK (⊤ : Spec C.functionField) = iV y0 := by
              have hclosed : (⊤ : Spec C.functionField) =
                  IsLocalRing.closedPoint (C.presheaf.stalk (genericPoint C)) :=
                Subsingleton.elim _ _
              have h1 : C.fromSpecStalk (genericPoint C) (⊤ : Spec C.functionField) =
                  genericPoint C := by
                rw [hclosed]; exact Scheme.fromSpecStalk_closedPoint
              change iV (cycleComponentι V y0
                (C.fromSpecStalk (genericPoint C) ⊤)) = iV y0
              rw [h1, HodgeAtoms.Chow.cycleComponentι_genericPoint]
            rw [hfrom] at hpre
            exact hobj.symm.trans (hpre.trans hξA)
        have heqC := hrep y0 wC hcomp hwC
        dsimp only [RingHom.coe_comp, Function.comp_apply] at heqC
        rw [if_pos hξA, dite_eq_left hgood] at heqC
        let ffC : C.functionField ⟶ W.functionField :=
          AlgebraicGeometry.Scheme.Hom.functionFieldMap θs.hom
        have hstalk_eq : ∀ x : V.presheaf.stalk z,
            ffC.hom (algebraMap (C.presheaf.stalk wC) C.functionField
              (((cycleComponentι V y0).stalkMap wC).hom (hwC.symm ▸ x))) =
            algebraMap (W.presheaf.stalk w) W.functionField ((α.stalkMap w).hom x) := by
          intro x
          rw [θs.hom.functionFieldMap_algebraMap_stalk]
          congr 1
          have hcomp1 : (θs.hom.stalkMap w).hom
              (((cycleComponentι V y0).stalkMap wC).hom (hwC.symm ▸ x)) =
              ((θs.hom ≫ cycleComponentι V y0).stalkMap w).hom (hwC.symm ▸ x) := by
            rw [Scheme.Hom.stalkMap_comp]
            rfl
          rw [hcomp1]
          have hEq : ∀ {f₁ f₂ : W ⟶ V} (hf : f₁ = f₂) {z' : V}
              (h1 : f₁ w = z') (h2 : f₂ w = z') (s : V.presheaf.stalk z'),
              (f₁.stalkMap w).hom (h1.symm ▸ s) = (f₂.stalkMap w).hom (h2.symm ▸ s) := by
            rintro f _ rfl _ rfl _ s
            rfl
          exact hEq hθfac (by rw [Scheme.Hom.comp_apply]; exact hwC) hz_def.symm x
        let g_spec : Spec W.functionField ⟶ Spec C.functionField := Spec.map ffC
        let cA : Spec C.functionField ⟶ U :=
          C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y0 ≫ iV
        let cB : Spec W.functionField ⟶ U := W.fromSpecStalk (genericPoint W) ≫ i
        have hg_fac : g_spec ≫ cA = cB := by
          dsimp only [g_spec, cA, cB]
          rw [θs.hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
            ← Category.assoc θs.hom (cycleComponentι V y0) iV, hθfac, hαfac]
        have e2 : (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj
              ⟨⟨g_spec ≫ cA⟩⟩ ≅
            ((schemeStack U).toSchPseudofunctor.map g_spec.op.toLoc).toFunctor.obj
              ((p.app (.mk (op (Spec C.functionField)))).toFunctor.obj ⟨⟨cA⟩⟩) :=
          (Cat.Hom.toNatIso (p.naturality g_spec.op.toLoc)).app ⟨⟨cA⟩⟩
        have e12 : (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj ⟨⟨cB⟩⟩ ≅
            (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj ⟨⟨g_spec ≫ cA⟩⟩ :=
          eqToIso (by rw [hg_fac])
        have e0 : ((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
              (show (schemeStack W).toSchPseudofunctor.obj
                (.mk (op (Spec W.functionField))) from
                ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩) ≅
            (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj ⟨⟨cB⟩⟩ :=
          Iso.refl _
        have hf_pull := (f : functionField (schemeStack U) ξ).2
          ⟨⟨Spec C.functionField, _⟩, hgood⟩
          ⟨⟨Spec W.functionField, _⟩, inferInstance, hξW⟩
          g_spec ⟨e0 ≪≫ e12 ≪≫ e2⟩
        have happ := congrArg ffC.hom heqC
        rw [map_mul, hstalk_eq c.val, hstalk_eq d.val] at happ
        have hnat := congrArg (fun k : Γ(Spec C.functionField, ⊤) ⟶ W.functionField =>
            k.hom ((f : functionField (schemeStack U) ξ).1
              ⟨⟨Spec C.functionField, _⟩, hgood⟩))
          (Scheme.ΓSpecIso_naturality ffC)
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
        rw [← hnat, ← hf_pull] at happ
        have heval : e.symm ((f : functionField (schemeStack U) ξ)) =
            (Scheme.ΓSpecIso W.functionField).hom
              ((f : functionField (schemeStack U) ξ).1
                ⟨⟨Spec W.functionField, _⟩, inferInstance, hξW⟩) := by
          have h1 := genericPointEvaluation_apply ξ W (schemeStackMap i) hξW
            ((f : functionField (schemeStack U) ξ))
          rw [← he] at h1
          exact h1
        have hφbij : Function.Bijective ((α.stalkMap w).hom) :=
          ConcreteCategory.bijective_of_isIso (α.stalkMap w)
        have hφnz : ∀ x ∈ nonZeroDivisors (V.presheaf.stalk z),
            (α.stalkMap w).hom x ∈ nonZeroDivisors (W.presheaf.stalk w) := by
          intro x hx
          rw [mem_nonZeroDivisors_iff_right] at hx ⊢
          intro y hy
          obtain ⟨y0, hy0⟩ := hφbij.2 y
          rw [← hy0, ← map_mul] at hy
          have h0 : y0 * x = 0 := hφbij.1 (by simpa using hy)
          rw [hx y0 h0, map_zero] at hy0
          exact hy0.symm
        let c' : nonZeroDivisors (W.presheaf.stalk w) :=
          ⟨(α.stalkMap w).hom c.val, hφnz c.val c.property⟩
        let d' : nonZeroDivisors (W.presheaf.stalk w) :=
          ⟨(α.stalkMap w).hom d.val, hφnz d.val d.property⟩
        have heqW : algebraMap (W.presheaf.stalk w) W.functionField
              ((α.stalkMap w).hom c.val) =
            e.symm ((f : functionField (schemeStack U) ξ)) *
              algebraMap (W.presheaf.stalk w) W.functionField
                ((α.stalkMap w).hom d.val) := by
          rw [heval]
          exact happ
        have hmk : IsLocalization.mk' W.functionField ((α.stalkMap w).hom c.val) d' =
            e.symm ((f : functionField (schemeStack U) ξ)) := by
          have hdne : (α.stalkMap w).hom d.val ≠ 0 := by
            have h1 : d.val ≠ 0 :=
              (mem_nonZeroDivisors_iff_ne_zero).mp d.property
            exact fun h => h1 (hφbij.1 (by simpa using h))
          have hinj : Function.Injective
              (algebraMap (W.presheaf.stalk w) W.functionField) :=
            IsLocalization.injective W.functionField le_rfl
          have hne : algebraMap (W.presheaf.stalk w) W.functionField
              ((α.stalkMap w).hom d.val) ≠ 0 :=
            (map_ne_zero_iff _ hinj).mpr hdne
          apply mul_left_cancel₀ hne
          calc algebraMap (W.presheaf.stalk w) W.functionField
                ((α.stalkMap w).hom d.val) *
                IsLocalization.mk' W.functionField ((α.stalkMap w).hom c.val) d'
              = algebraMap (W.presheaf.stalk w) W.functionField
                  ((α.stalkMap w).hom c.val) := by
                rw [mul_comm]
                exact IsLocalization.mk'_spec W.functionField
                  ((α.stalkMap w).hom c.val) d'
            _ = algebraMap (W.presheaf.stalk w) W.functionField
                  ((α.stalkMap w).hom d.val) *
                e.symm ((f : functionField (schemeStack U) ξ)) := by
                rw [heqW, mul_comm]
        have hord : W.ord (e.symm ((f : functionField (schemeStack U) ξ))) w =
            ((Ring.ord (W.presheaf.stalk w) ((α.stalkMap w).hom c.val)).toNat : ℤ) -
              ((Ring.ord (W.presheaf.stalk w) ((α.stalkMap w).hom d.val)).toNat : ℤ) := by
          rw [← hmk]
          exact Stacks.AlgebraicGeometry.Scheme.ord_mk' hw1 c' d'
        rw [hL, hbranch, hval, hord,
          Stacks.Ring.ord_map_of_bijective hφbij c.val,
          Stacks.Ring.ord_map_of_bijective hφbij d.val]
      rw [hmain, hRHS]
    · have hLHS0 : ordAtlas p (i w) ((f : functionField (schemeStack U) ξ)) = 0 := by
        apply ordAtlas_eq_zero_of_not_exists_lift
        rintro ⟨z', hz'x, hz'co⟩
        apply hw1
        have hβz : β z' = w := by
          apply i.isClosedEmbedding.injective
          have h1 : i (β z') = iV z' := by
            have h := congrArg (fun g : V ⟶ U => g z') hβfac
            simpa using h
          rw [h1, hz'x]
        have hz'z : z' = z := by
          have h : α (β z') = z' :=
            congrArg (fun g : V ⟶ V => g z') eVW.inv_hom_id
          rw [hβz] at h
          exact h.symm
        rw [← hz'z, hz'co] at hcoz
        exact hcoz.symm
      rw [hLHS0, hRHS, Scheme.ord_eq_zero_of_coheight_neq_one hw1]
  · have hRHS0 : AlgebraicCycle.map i height height
        (AlgebraicCycle.div (Units.map e.symm.toMonoidHom f)) y = 0 :=
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range i height height _ hy
    have hLHS0 : ordAtlas p y ((f : functionField (schemeStack U) ξ)) = 0 := by
      apply ordAtlas_eq_zero_of_not_exists_lift
      rintro ⟨z', hz'y, -⟩
      apply hy
      rw [← hz'y, ← hSrange, hS_def, ← range_reducedClosedSubschemeι]
      exact ⟨z', rfl⟩
    rw [hLHS0, hRHS0]

end HodgeAtoms.Stack
