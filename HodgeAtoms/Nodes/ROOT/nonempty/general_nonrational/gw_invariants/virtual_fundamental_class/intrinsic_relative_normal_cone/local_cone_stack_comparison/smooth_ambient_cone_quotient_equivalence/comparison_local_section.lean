module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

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
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll
  instLocallyBijectiveCmpAll

/-- Local existence of a matched section on an fppf cover. -/
theorem exists_local_matched_section (T : Over X) (x y : S'.Q.obj ⟨op T⟩) :
    let J := Scheme.fppfTopology.over X
    let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
    let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
    let hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
        φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
    let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀T
    ∀ (gPush : pushT.obj x.obj ⟶ pushT.obj y.obj),
      ∀ (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W))
      (q : y.obj.torsor.sheaf.obj.obj (op W)),
      ∃ (W' : Over T) (hW : W' ⟶ W) (q₂ : y.obj.torsor.sheaf.obj.obj (op W')),
        Flat hW.left.left ∧ Surjective hW.left.left ∧ LocallyOfFinitePresentation hW.left.left ∧
        y.obj.toB W' q₂ = x.obj.toB W' (x.obj.torsor.sheaf.obj.map hW.op p) ∧
        (y.obj.torsor.toMap φGrp).hom.app (op W') q₂ =
          gPush.toIso.hom.hom.hom.app (op W')
            ((x.obj.torsor.toMap φGrp).hom.app (op W')
              (x.obj.torsor.sheaf.obj.map hW.op p)) := by
  intro J φ₀T φ₁T hcommT pushT φGrp gPush
  have hxFac : NormalConeFactors J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB T x.obj :=
    (normalConeObjectProperty_prop J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB ⟨op T⟩ x.obj).mp
      x.property
  have hyFac : NormalConeFactors J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB T y.obj :=
    (normalConeObjectProperty_prop J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB ⟨op T⟩ y.obj).mp
      y.property
  rcases hxFac with ⟨lift_x, hfac_x, _⟩
  rcases hyFac with ⟨lift_y, hfac_y, _⟩
  intro W p q
  obtain ⟨grpA, hgrpA⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.obj (op W))
    ((y.obj.torsor.toMap φGrp).hom.app (op W) q)
    (gPush.toIso.hom.hom.hom.app (op W) ((x.obj.torsor.toMap φGrp).hom.app (op W) p))
  obtain ⟨mA, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).surjective grpA
  obtain ⟨W'L, pL, a', hFlat, hSurj, hLfp, ha'⟩ := D.exists_fppf_lift_u W.left mA.toAdd
  let W' : Over T := Over.mk (pL ≫ W.hom)
  let hW : W' ⟶ W := Over.homMk pL rfl
  let p' := x.obj.torsor.sheaf.obj.map hW.op p
  let q' := y.obj.torsor.sheaf.obj.map hW.op q
  let q₁ := abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W') (Multiplicative.ofAdd a') • q'
  have hq₁_toMap : (y.obj.torsor.toMap φGrp).hom.app (op W') q₁ =
      gPush.toIso.hom.hom.hom.app (op W') ((x.obj.torsor.toMap φGrp).hom.app (op W') p') := by
    dsimp only [q₁, q', p']
    rw [Sheaf.Torsor.toMap_smul, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    change abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W')
        (Multiplicative.ofAdd (D.φ₀.hom.app (op W'L) a')) •
        (y.obj.torsor.toMap φGrp).hom.app (op W')
          (y.obj.torsor.sheaf.obj.map hW.op q) = _
    rw [ha']
    have hnat1 := (NatTrans.naturality_apply (y.obj.torsor.toMap φGrp).hom hW.op q).symm
    have hnat2 := (NatTrans.naturality_apply (x.obj.torsor.toMap φGrp).hom hW.op p).symm
    have hnat3 : (ConcreteCategory.hom ((Sheaf.Torsor.map φGrp y.obj.torsor).sheaf.obj.map hW.op))
          (ConcreteCategory.hom (gPush.toIso.hom.hom.hom.app (op W))
            (ConcreteCategory.hom ((Sheaf.Torsor.toMap φGrp x.obj.torsor).hom.app (op W)) p)) =
        (ConcreteCategory.hom (gPush.toIso.hom.hom.hom.app (op W')))
          (ConcreteCategory.hom ((Sheaf.Torsor.map φGrp x.obj.torsor).sheaf.obj.map hW.op)
            (ConcreteCategory.hom ((Sheaf.Torsor.toMap φGrp x.obj.torsor).hom.app (op W)) p)) :=
      (NatTrans.naturality_apply gPush.toIso.hom.hom.hom hW.op
        ((x.obj.torsor.toMap φGrp).hom.app (op W) p)).symm
    rw [← hnat1, ← hnat2, ← hnat3, ← hgrpA, (y.obj.torsor.map φGrp).map_smul]
    congr 1
  let c_x : W'L ⟶ S'.H := lift_x W' p'
  let c₁ : W'L ⟶ S'.H := lift_y W' q₁
  have hα_eq : c_x ≫ D.α = c₁ ≫ D.α := by
    apply S.jB_injective W'L
    rw [D.jB_α, D.jB_α]
    change (ConcreteCategory.hom (D.φ₁.hom.app (op W'L)))
        (S'.jB W'.left (lift_x W' (x.obj.torsor.sheaf.obj.map hW.op p))) =
      (ConcreteCategory.hom (D.φ₁.hom.app (op W'L)))
        (S'.jB W'.left (lift_y W' q₁))
    rw [hfac_x W' (x.obj.torsor.sheaf.obj.map hW.op p), hfac_y W' q₁]
    have h1 : (pushT.obj x.obj).toB W' ((x.obj.torsor.toMap φGrp).hom.app (op W') p') =
        φ₁T.hom.app (op W') (x.obj.toB W' p') := by
      have hspec := (Classical.choose_spec (x.obj.exists_unique_pushforward_toB φ₀T φ₁T hcommT W'
        ((x.obj.torsor.toMap φGrp).hom.app (op W') p'))).1 (𝟙 W') p' 0 (by simp; rfl)
      simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at hspec
      exact (QuotientObject.pushforwardToB_def φ₀T φ₁T hcommT x.obj W' _).trans hspec
    have h2 : (pushT.obj y.obj).toB W' ((y.obj.torsor.toMap φGrp).hom.app (op W') q₁) =
        φ₁T.hom.app (op W') (y.obj.toB W' q₁) := by
      have hspec := (Classical.choose_spec (y.obj.exists_unique_pushforward_toB φ₀T φ₁T hcommT W'
        ((y.obj.torsor.toMap φGrp).hom.app (op W') q₁))).1 (𝟙 W') q₁ 0 (by simp; rfl)
      simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at hspec
      exact (QuotientObject.pushforwardToB_def φ₀T φ₁T hcommT y.obj W' _).trans hspec
    change φ₁T.hom.app (op W') (x.obj.toB W' p') = φ₁T.hom.app (op W') (y.obj.toB W' q₁)
    rw [← h1, ← h2, hq₁_toMap]
    exact (gPush.compatible W' ((x.obj.torsor.toMap φGrp).hom.app (op W') p')).symm
  let m : W'L ⟶ D.K ⨯ S'.H := D.pb_act_α.lift c_x c₁ hα_eq
  let k : W'L ⟶ D.K := m ≫ Limits.prod.fst
  have hm_snd : m ≫ Limits.prod.snd = c₁ := D.pb_act_α.lift_snd c_x c₁ hα_eq
  have hm_fst : Act S'.act (k ≫ D.κ) c₁ = c_x := by
    have h1 := D.pb_act_α.lift_fst c_x c₁ hα_eq
    rw [← hm_snd]
    change Limits.prod.lift (m ≫ Limits.prod.fst ≫ D.κ) (m ≫ Limits.prod.snd) ≫ S'.act = c_x
    rw [← Limits.prod.comp_lift_assoc]
    exact h1
  let q₂ := abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W')
      (Multiplicative.ofAdd (S'.aOfVec W'L (k ≫ D.κ))) • q₁
  refine ⟨W', hW, q₂, hFlat, hSurj, hLfp, ?_, ?_⟩
  · dsimp only [q₂]
    rw [y.obj.equivariant W' (S'.aOfVec W'L (k ≫ D.κ)) q₁, ← hfac_y W' q₁]
    have h := S'.jB_act W'L (k ≫ D.κ) c₁
    rw [hm_fst] at h
    have hfx : S'.jB W'L (lift_x W' p') = x.obj.toB W' p' := hfac_x W' p'
    rw [hfx] at h
    exact h.symm
  · dsimp only [q₂]
    rw [Sheaf.Torsor.toMap_smul, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    change abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W')
        (Multiplicative.ofAdd (D.φ₀.hom.app (op W'L) (S'.aOfVec W'L (k ≫ D.κ)))) • _ = _
    rw [D.φ₀_aOfVec_κ W'L k]
    have hq : abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W')
        (Multiplicative.ofAdd (0 : (S.A.over T).obj.obj (op W'))) •
          (ConcreteCategory.hom ((Sheaf.Torsor.toMap φGrp y.obj.torsor).hom.app (op W'))) q₁ =
        (ConcreteCategory.hom ((Sheaf.Torsor.toMap φGrp y.obj.torsor).hom.app (op W'))) q₁ := by
      rw [show abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W')
          (Multiplicative.ofAdd (0 : (S.A.over T).obj.obj (op W'))) = 1 from rfl]
      exact one_smul _ _
    exact hq.trans hq₁_toMap

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
