module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.comparison_local_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll
  instLocallyBijectiveCmpAll

/-- The comparison of cone quotient stacks is full on every fibre. -/
theorem F_full (T : Over X) : ((D.F.app ⟨op T⟩).toFunctor).Full := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀T
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT :=
    D.push_app_eq_of_comm T hcommT
  refine ⟨fun {x y} g => ?_⟩
  suffices ∀ gPush : pushT.obj x.obj ⟶ pushT.obj y.obj,
      ∃ f : x.obj ⟶ y.obj, pushT.map f = gPush by
    rw [← happ] at this
    obtain ⟨f, hf⟩ := this g.hom
    refine ⟨ObjectProperty.homMk f, ?_⟩
    apply ObjectProperty.hom_ext
      ((normalConeObjectProperty J S.A S.B S.δ (yoneda.obj S.H) S.jB).prop ⟨op T⟩)
    exact hf
  intro gPush
  have hlocal := D.exists_local_matched_section T x y gPush
  have hyFac : NormalConeFactors J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB T y.obj :=
    (normalConeObjectProperty_prop J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB ⟨op T⟩ y.obj).mp y.property
  rcases hyFac with ⟨lift_y, hfac_y, _⟩

  let P := x.obj.torsor.sheaf.obj
  let Q := y.obj.torsor.sheaf.obj
  let a : Q ⟶ (y.obj.torsor.map φGrp).sheaf.obj := (y.obj.torsor.toMap φGrp).hom
  let b : P ⟶ (y.obj.torsor.map φGrp).sheaf.obj :=
    (x.obj.torsor.toMap φGrp).hom ≫ gPush.toIso.hom.hom.hom
  let M (W : Over T) (p : P.obj (op W)) (q : Q.obj (op W)) :=
    y.obj.toB W q = x.obj.toB W p ∧ a.app (op W) q = b.app (op W) p
  have restrict {V W : Over T} (u : V ⟶ W) {p q} (h : M W p q) :
      M V (P.map u.op p) (Q.map u.op q) := by
    constructor
    · exact (y.obj.toB_natural u q).symm.trans
        ((congrArg ((S'.B.over T).obj.map u.op) h.1).trans (x.obj.toB_natural u p))
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h.2]
  -- The difference between two matches is in the kernel and fixes a cone point.
  have unique (W : Over T) (p : P.obj (op W)) (q₁ q₂ : Q.obj (op W))
      (h₁ : M W p q₁) (h₂ : M W p q₂) : q₁ = q₂ := by
    have ht : (y.obj.torsor.toMap φGrp).hom.app (op W) q₁ =
        (y.obj.torsor.toMap φGrp).hom.app (op W) q₂ := h₁.2.trans h₂.2.symm
    obtain ⟨grpEl, hgrp⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over T)).obj (S'.A.over T)).obj.obj (op W)) q₁ q₂
    obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W)).surjective grpEl
    have hφ0_grp : φGrp.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W) m) = 1 := by
      apply (y.obj.torsor.map φGrp).smul_left_injective
        ((y.obj.torsor.toMap φGrp).hom.app (op W) q₁)
      exact (Sheaf.Torsor.toMap_smul _ _ _ _).symm.trans
        ((congrArg ((y.obj.torsor.toMap φGrp).hom.app (op W)) hgrp).trans
          (ht.symm.trans (one_smul _ _).symm))
    have hφ0 : D.φ₀.hom.app (op W.left) m.toAdd = 0 := by
      rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv] at hφ0_grp
      exact congrArg Multiplicative.toAdd ((abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).injective
        (hφ0_grp.trans (map_one _).symm))
    obtain ⟨k, hk⟩ := D.exists_ker_lift W.left m.toAdd hφ0
    let c₁ : W.left ⟶ S'.H := lift_y W q₁
    have hact_fix : Act S'.act (k ≫ D.κ) c₁ = c₁ := by
      apply S'.jB_injective W.left
      have hc : S'.jB W.left c₁ = y.obj.toB W q₁ := hfac_y W q₁
      rw [S'.jB_act, hk, hc]
      change (ConcreteCategory.hom (((J.overPullback AddCommGrpCat T).map S'.δ).hom.app
          (op W))) (Multiplicative.toAdd m) + y.obj.toB W q₁ = y.obj.toB W q₁
      rw [← y.obj.equivariant W (Multiplicative.toAdd m) q₁]
      change y.obj.toB W ((abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W)) m • q₁) =
        y.obj.toB W q₁
      rw [hgrp]
      exact h₂.1.trans h₁.1.symm
    have hact_zero : Act S'.act (((Over.mkIdTerminal (X := X)).from W.left ≫ D.zeroK) ≫ D.κ) c₁ = c₁ := by
      apply S'.jB_injective W.left
      rw [S'.jB_act, D.aOfVec_zeroK_κ, map_zero, zero_add]
    have hlift_eq : Limits.prod.lift k c₁ =
        Limits.prod.lift ((Over.mkIdTerminal (X := X)).from W.left ≫ D.zeroK) c₁ := by
      apply D.pb_act_α.hom_ext
      · simp only [Limits.prod.comp_lift_assoc, Limits.prod.lift_fst_assoc, Limits.prod.lift_snd]
        exact hact_fix.trans hact_zero.symm
      · simp
    have hk_zero : k = (Over.mkIdTerminal (X := X)).from W.left ≫ D.zeroK := by
      have := congrArg (· ≫ Limits.prod.fst (X := D.K) (Y := S'.H)) hlift_eq
      simpa using this
    have hm0 : m.toAdd = 0 := by
      rw [← hk, hk_zero, D.aOfVec_zeroK_κ]
      rfl
    have hm1 : m = 1 := congrArg Multiplicative.ofAdd hm0
    rw [hm1, map_one, one_smul] at hgrp
    exact hgrp

  have globalMatch (W : Over T) (p : P.obj (op W)) : ∃ q, M W p q := by
    let R : Sieve W :=
      { arrows := fun V f => ∃ q, M V (P.map f.op p) q
        downward_closed := by
          rintro V Z f ⟨q, hq⟩ u
          rw [op_comp, CategoryTheory.Functor.map_comp_apply]
          exact ⟨_, restrict u hq⟩ }
    have hR : R ∈ (J.over T) W := by
      refine (J.over T).transitive (y.obj.torsor.coversTop W) R ?_
      rintro V f ⟨⟨U, hU⟩, ⟨u⟩⟩
      obtain ⟨V', v, q, hflat, hsurj, hlfp, hb, ht⟩ :=
        hlocal V (P.map f.op p) (Q.map u.op (Classical.choice hU))
      have hv : R.pullback f v := by
        change ∃ q, M V' (P.map (v ≫ f).op p) q
        rw [op_comp, CategoryTheory.Functor.map_comp_apply]
        exact ⟨q, hb, ht⟩
      rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff]
      refine Scheme.fppfTopology.superset_covering ?_
        (Precoverage.generate_mem_toGrothendieck v.left.left.singleton_mem_fppfPrecoverage)
      rw [Sieve.generate_le_iff]
      intro Z k hk
      cases hk
      rw [← Sieve.overEquiv_symm_iff _ v.left, OrderIso.symm_apply_apply,
          ← Sieve.overEquiv_symm_iff _ v, OrderIso.symm_apply_apply]
      exact hv
    let fam : Presieve.FamilyOfElements Q R.arrows := fun _ _ hf => Classical.choose hf
    have spec {V : Over T} (f : V ⟶ W) (hf : R f) :
        M V (P.map f.op p) (fam f hf) := Classical.choose_spec hf
    have compat : fam.Compatible := by
      intro V₁ V₂ Z u₁ u₂ f₁ f₂ hf₁ hf₂ heq
      have h := congrArg (fun v : Z ⟶ W => P.map v.op p) heq
      simp only [op_comp, CategoryTheory.Functor.map_comp_apply] at h
      have h₁ := restrict u₁ (spec f₁ hf₁)
      rw [h] at h₁
      exact unique Z _ _ _ h₁ (restrict u₂ (spec f₂ hf₂))
    obtain ⟨q, hq, _⟩ :=
      ((isSheaf_iff_isSheaf_of_type _ Q).mp y.obj.torsor.sheaf.property) R hR fam compat
    refine ⟨q, ?_, ?_⟩
    · refine (S'.B.over T).isSeparated W R hR _ _ ?_
      intro V f hf
      rw [y.obj.toB_natural, x.obj.toB_natural]
      exact (congrArg (y.obj.toB V) (hq f hf)).trans (spec f hf).1
    · refine (y.obj.torsor.map φGrp).sheaf.isSeparated W R hR _ _ ?_
      intro V f hf
      rw [← NatTrans.naturality_apply a, ← NatTrans.naturality_apply b, hq f hf]
      exact (spec f hf).2

  choose q hq using globalMatch
  let fwd : x.obj.torsor ⟶ y.obj.torsor :=
    { hom := ObjectProperty.homMk
        { app := fun W => ↾fun p => q W.unop p
          naturality := by
            intro W V u
            ext p
            exact unique V.unop _ _ _ (hq V.unop _) (restrict u.unop (hq W.unop p)) }
      map_smul := by
        intro W g p
        obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S'.A.over T) W).surjective g
        let z := abelianSheafToGrpSheafObjEquiv (S'.A.over T) W m
        refine unique W.unop (z • p) _ (z • q W.unop p) (hq _ _) ⟨?_, ?_⟩
        · exact (y.obj.equivariant W.unop m.toAdd _).trans
            ((congrArg (_ + ·) (hq W.unop p).1).trans (x.obj.equivariant W.unop m.toAdd p).symm)
        · change (y.obj.torsor.toMap φGrp).hom.app W (z • q W.unop p) =
            gPush.toIso.hom.hom.hom.app W ((x.obj.torsor.toMap φGrp).hom.app W (z • p))
          rw [Sheaf.Torsor.toMap_smul, Sheaf.Torsor.toMap_smul]
          have he := gPush.toIso.hom.map_smul W (φGrp.hom.app W z)
            ((x.obj.torsor.toMap φGrp).hom.app W p)
          exact (congrArg (fun t : (y.obj.torsor.map φGrp).sheaf.obj.obj W =>
            φGrp.hom.app W z • t) (hq W.unop p).2).trans he.symm }
  let f : x.obj ⟶ y.obj :=
    { toIso := asIso fwd
      compatible := fun W p => (hq W p).1 }
  refine ⟨f, ?_⟩
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext W p
  have h := congrArg (fun k => k.hom.app W p) (QuotientIso.pushforwardCarrierMap_toMap φ₀T f)
  exact h.trans (hq W.unop p).2

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
