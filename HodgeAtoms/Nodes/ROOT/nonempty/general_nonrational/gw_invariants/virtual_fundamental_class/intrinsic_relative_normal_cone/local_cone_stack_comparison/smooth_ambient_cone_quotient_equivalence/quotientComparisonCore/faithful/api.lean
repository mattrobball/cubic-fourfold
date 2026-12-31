module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

/-- `F` is fibrewise faithful. -/
theorem F_faithful (T : Over X) : ((D.F.app ⟨op T⟩).toFunctor).Faithful := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  refine ⟨fun {x y} f₁ f₂ hf => ?_⟩
  have hf' : pushT.map f₁.hom = pushT.map f₂.hom := by
    have h := congrArg (fun k => k.hom) hf
    change (D.push.app ⟨op T⟩).toFunctor.map f₁.hom = (D.push.app ⟨op T⟩).toFunctor.map f₂.hom at h
    generalize_proofs at happ
    rw [happ] at h
    exact h
  apply ((normalConeObjectProperty J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext
  have hyFac : NormalConeFactors J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB T y.obj :=
    (normalConeObjectProperty_prop J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB ⟨op T⟩ y.obj).mp y.property
  rcases hyFac with ⟨lift_y, hfac_y, _⟩
  refine Sheaf.Torsor.hom_ext_of_coversTop (x.obj.torsor.coversTop) (fun W => Classical.choice W.2) fun W => ?_
  let p := Classical.choice W.2
  let q₁ := f₁.hom.toIso.hom.hom.hom.app (op W.val) p
  let q₂ := f₂.hom.toIso.hom.hom.hom.app (op W.val) p
  obtain ⟨grpEl, hgrp⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over T)).obj (S'.A.over T)).obj.obj (op W.val)) q₁ q₂
  obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W.val)).surjective grpEl
  let a' : S'.A.obj.obj (op W.val.left) := m.toAdd
  -- Apply `toMap` to `q₂ = a' • q₁` and use `hf'` to show `φ₀(a') = 0`
  let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀T
  have hmap1 : (pushT.map f₁.hom).toIso.hom.hom.hom.app (op W.val)
      ((x.obj.torsor.toMap φGrp).hom.app (op W.val) p) =
      (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₁ :=
    congrArg (fun k => k.hom.app (op W.val) p) (QuotientIso.pushforwardCarrierMap_toMap φ₀T f₁.hom)
  have hmap2 : (pushT.map f₂.hom).toIso.hom.hom.hom.app (op W.val)
      ((x.obj.torsor.toMap φGrp).hom.app (op W.val) p) =
      (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₂ :=
    congrArg (fun k => k.hom.app (op W.val) p) (QuotientIso.pushforwardCarrierMap_toMap φ₀T f₂.hom)
  have htoMap_eq : (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₁ =
      (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₂ := by
    rw [← hmap1, hf', hmap2]
  rw [← hgrp, Sheaf.Torsor.toMap_smul] at htoMap_eq
  have hφ0_grp : φGrp.hom.app (op W.val) (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W.val) m) = 1 := by
    have hbij := (y.obj.torsor.map φGrp).bijective (op W.val)
    have heq := hbij.1 (a₁ := (φGrp.hom.app (op W.val)
        (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W.val) m),
        (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₁))
      (a₂ := (1, (y.obj.torsor.toMap φGrp).hom.app (op W.val) q₁))
      (Prod.ext (htoMap_eq.symm.trans (one_smul _ _).symm) rfl)
    exact congrArg Prod.fst heq
  have hφ0 : D.φ₀.hom.app (op W.val.left) a' = 0 := by
    rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv] at hφ0_grp
    have h1 := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W.val)).injective
      (hφ0_grp.trans (map_one _).symm)
    exact congrArg Multiplicative.toAdd h1
  obtain ⟨k, hk⟩ := D.exists_ker_lift W.val.left a' hφ0
  -- Compare cone lifts `c₁ = lift_y q₁` and `c₂ = lift_y q₂`
  let c₁ := lift_y W.val q₁
  let c₂ := lift_y W.val q₂
  have hc12 : c₁ = c₂ := by
    apply S'.jB_injective W.val.left
    rw [hfac_y W.val q₁, hfac_y W.val q₂, f₁.hom.compatible W.val p, f₂.hom.compatible W.val p]
  have hact_fix : Act S'.act (k ≫ D.κ) c₁ = c₁ := by
    apply S'.jB_injective W.val.left
    rw [S'.jB_act, hk, hfac_y W.val q₁]
    have hq : abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W.val)
        (Multiplicative.ofAdd a') • q₁ = q₂ := by
      simpa [a'] using hgrp
    have htoB : y.obj.toB W.val q₁ = y.obj.toB W.val q₂ := by
      have h := congrArg (S'.jB W.val.left) hc12
      rw [hfac_y W.val q₁, hfac_y W.val q₂] at h
      exact h
    change (ConcreteCategory.hom (((J.overPullback AddCommGrpCat T).map S'.δ).hom.app
        (op W.val))) a' + y.obj.toB W.val q₁ = y.obj.toB W.val q₁
    rw [← y.obj.equivariant W.val a' q₁, hq]
    exact htoB.symm
  have hact_zero : Act S'.act (((Over.mkIdTerminal (X := X)).from W.val.left ≫ D.zeroK) ≫ D.κ) c₁ = c₁ := by
    apply S'.jB_injective W.val.left
    rw [S'.jB_act, D.aOfVec_zeroK_κ, map_zero, zero_add]
  -- By `D.pb_act_α.hom_ext`, `Limits.prod.lift k c₁ = Limits.prod.lift (zeroK) c₁`
  have hlift_eq : Limits.prod.lift k c₁ =
      Limits.prod.lift ((Over.mkIdTerminal (X := X)).from W.val.left ≫ D.zeroK) c₁ := by
    apply D.pb_act_α.hom_ext
    · rw [Limits.prod.comp_lift_assoc]
      simp only [Limits.prod.lift_fst_assoc, Limits.prod.lift_snd]
      rw [Limits.prod.comp_lift_assoc]
      simp only [Limits.prod.lift_fst_assoc, Limits.prod.lift_snd]
      exact hact_fix.trans hact_zero.symm
    · simp
  have hk_zero : k = (Over.mkIdTerminal (X := X)).from W.val.left ≫ D.zeroK := by
    have := congrArg (· ≫ Limits.prod.fst (X := D.K) (Y := S'.H)) hlift_eq
    simpa using this
  have ha'_zero : a' = 0 := by
    rw [← hk, hk_zero, D.aOfVec_zeroK_κ]
  have hm1 : m = 1 := by
    change Multiplicative.ofAdd a' = 1
    rw [ha'_zero]; rfl
  change q₁ = q₂
  rw [← hgrp, hm1, map_one, one_smul]

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
