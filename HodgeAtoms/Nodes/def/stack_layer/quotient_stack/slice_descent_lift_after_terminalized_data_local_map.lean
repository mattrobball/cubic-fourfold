module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.terminalized_quotient_descent_data
import Mathlib.AlgebraicGeometry.Gluing

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack
open QuotientStack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The terminalized local maps lift to one equivariant map on the global torsor, with local
isomorphisms inducing the given isomorphism of terminalized descent data. -/
@[blueprint "slice_descent_lift_after_terminalized_data_local_map"]
theorem quotientSlice_liftAfterTerminalizedData_localMap
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q) {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left)
    (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left)
    (D : (quotientSlice G P).DescentData f)
    (hTerm : TerminalizedQuotientDescentData G P Q hQ U f D)
    (y : QuotientStackObj G Q T)
    (hIso : ((quotientSlice G Q).toDescentData f).obj y ≅ Classical.choose hTerm) :
    let DQ := Classical.choose hTerm
    let hObj := Classical.choose (Classical.choose_spec hTerm)
    ∃ (eps : y.E ⟶ P) (hEquiv : letI := y.act; IsModHom G eps),
      let x : QuotientStackObj G P T :=
        { E := y.E
          π := y.π
          act := y.act
          isTorsor := y.isTorsor
          eps := eps
          isEquivariant := hEquiv }
      ∀ i, ∃ e : pullbackObj (f i) x ≅ D.obj i,
        e.hom.u = (hIso.hom.hom i).u ≫ eqToHom (congrArg QuotientStackObj.E (hObj i)) := by
  classical
  dsimp only
  let DQ := Classical.choose hTerm
  let hObj := Classical.choose (Classical.choose_spec hTerm)
  have hHom := Classical.choose_spec (Classical.choose_spec hTerm)
  have hEqToHom_u : ∀ {T' : Over S} {a b : QuotientStackObj G Q T'} (h : a = b),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro T' a _ rfl
    rfl
  let terminalizeObj : {T' : Over S} → QuotientStackObj G P T' → QuotientStackObj G Q T' :=
    fun {T'} z =>
      { E := z.E
        π := z.π
        act := z.act
        isTorsor := z.isTorsor
        eps := hQ.from z.E
        isEquivariant := ⟨hQ.hom_ext _ _⟩ }
  let terminalizePullbackIso {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁) :
      terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) ≅
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) :=
    eqToIso (by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj])
  have hIso_hom_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁),
      (terminalizePullbackIso t z).hom.u = 𝟙 (pullback z.π t) := by
    intro T₁ T₂ t z
    have h : terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) =
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) := by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  have hIso_inv_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁),
      (terminalizePullbackIso t z).inv.u = 𝟙 (pullback z.π t) := by
    intro T₁ T₂ t z
    have h : (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) =
        terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) := by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  -- The local morphisms `φ i : pullbackObj (f i) y ⟶ terminalizeObj (D.obj i)` in `QuotientStackObj G Q (U i)`
  let φ (i : I) : pullbackObj (f i) y ⟶ terminalizeObj (D.obj i) :=
    hIso.hom.hom i ≫ eqToHom (hObj i)
  have hφ_u (i : I) : (φ i).u =
      (hIso.hom.hom i).u ≫ eqToHom (congrArg QuotientStackObj.E (hObj i)) := by
    change (hIso.hom.hom i).u ≫ (eqToHom (hObj i)).u = _
    rw [hEqToHom_u (hObj i)]
  -- Build the open cover `𝒱E` of `y.E.left` with charts `(pullback y.π (f i)).left`
  have hpbE (i : I) : IsPullback (pullback.fst y.π (f i)).left (pullback.snd y.π (f i)).left
      y.π.left (f i).left :=
    (IsPullback.of_hasPullback y.π (f i)).map (Over.forget S)
  let 𝒱E : Scheme.OpenCover y.E.left :=
    { I₀ := I
      X i := (pullback y.π (f i)).left
      f i := (pullback.fst y.π (f i)).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun e => ?_, fun i => ?_⟩
        · obtain ⟨i, u, hu⟩ := hcov (y.π.left e)
          obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := y.π.left)
            (g := (f i).left) e u hu.symm
          refine ⟨i, (hpbE i).isoPullback.inv z, ?_⟩
          change ((hpbE i).isoPullback.inv ≫ (pullback.fst y.π (f i)).left) z = e
          rw [(hpbE i).isoPullback_inv_fst]
          exact hz1
        · have : IsOpenImmersion (f i).left := hf i
          exact MorphismProperty.of_isPullback (hpbE i).flip this }
  -- Local maps to `P`
  let epsLoc (i : I) : pullback y.π (f i) ⟶ P := (φ i).u ≫ (D.obj i).eps
  -- Helper: projections of `((quotientSlice G Q).mapComp' ...)` on `y`
  have hmapComp'_hom_fst_fst : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π g₁) g₂ ≫ pullback.fst y.π g₁ =
        pullback.fst y.π g₃ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_inv_fst y.π g₁ g₂
  have hmapComp'_hom_fst_snd : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π g₁) g₂ ≫ pullback.snd y.π g₁ =
        pullback.snd y.π g₃ ≫ g₂ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_inv_fst_snd y.π g₁ g₂
  have hmapComp'_hom_snd : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
          pullback.snd (pullback.snd y.π g₁) g₂ =
        pullback.snd y.π g₃ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_inv_snd_snd y.π g₁ g₂
  have hmapComp'_inv_fst : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app y).u ≫
          pullback.fst y.π g₃ =
        pullback.fst (pullback.snd y.π g₁) g₂ ≫ pullback.fst y.π g₁ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_hom_fst y.π g₁ g₂
  have hmapComp'_inv_snd : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app y).u ≫
          pullback.snd y.π g₃ =
        pullback.snd (pullback.snd y.π g₁) g₂ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_hom_snd y.π g₁ g₂
  -- Compatibility of `epsLoc` on overlaps in `Over S`
  have hcompatOver (i j : I) :
      pullback.fst (pullback.fst y.π (f i)) (pullback.fst y.π (f j)) ≫ epsLoc i =
        pullback.snd (pullback.fst y.π (f i)) (pullback.fst y.π (f j)) ≫ epsLoc j := by
    let Z : Over S := pullback (pullback.fst y.π (f i)) (pullback.fst y.π (f j))
    let a : Z ⟶ pullback y.π (f i) := pullback.fst _ _
    let b : Z ⟶ pullback y.π (f j) := pullback.snd _ _
    have hab : a ≫ pullback.fst y.π (f i) = b ≫ pullback.fst y.π (f j) := pullback.condition
    let f₁ : Z ⟶ U i := a ≫ pullback.snd y.π (f i)
    let f₂ : Z ⟶ U j := b ≫ pullback.snd y.π (f j)
    let q : Z ⟶ T := a ≫ pullback.fst y.π (f i) ≫ y.π
    have hf₁ : f₁ ≫ f i = q := by
      dsimp [f₁, q]
      rw [Category.assoc, ← pullback.condition]
    have hf₂ : f₂ ≫ f j = q := by
      dsimp [f₂, q]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hab, Category.assoc]
    have hcomm := hIso.hom.comm q f₁ f₂ hf₁ hf₂
    rw [hHom Z q i j f₁ f₂ hf₁ hf₂] at hcomm
    have hcomm' := congrArg (· ≫ ((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (eqToHom (hObj j))) hcomm
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id] at hcomm'
    have hcomm_u :
        (((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (φ i)).u ≫
          (terminalizePullbackIso f₁ (D.obj i)).inv.u ≫
          (D.hom q f₁ f₂ hf₁ hf₂).u ≫
          (terminalizePullbackIso f₂ (D.obj j)).hom.u ≫
          𝟙 _ =
        ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u ≫
          (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (φ j)).u :=
      congrArg QuotientStackHom.u hcomm'
    rw [hIso_inv_u, hIso_hom_u] at hcomm_u
    simp only [Category.comp_id] at hcomm_u
    erw [Category.comp_id, Category.id_comp] at hcomm_u
    have hcomm_u2 :
        (((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (φ i)).u ≫
          (D.hom q f₁ f₂ hf₁ hf₂).u =
        ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u ≫
          (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (φ j)).u :=
      hcomm_u
    let s₁ : Z ⟶ pullback (pullback.snd y.π (f i)) f₁ :=
      pullback.lift a (𝟙 Z) (by simp [f₁])
    let s₂ : Z ⟶ pullback (pullback.snd y.π (f j)) f₂ :=
      pullback.lift b (𝟙 Z) (by simp [f₂])
    have hs₁_trans : s₁ ≫ ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u = s₂ := by
      let m₁ : pullback (pullback.snd y.π (f i)) f₁ ⟶ pullback y.π q :=
        (((quotientSlice G Q).mapComp' (f i).op.toLoc f₁.op.toLoc q.op.toLoc
          (by rw [← hf₁]; rfl)).inv.toNatTrans.app y).u
      let m₂ : pullback y.π q ⟶ pullback (pullback.snd y.π (f j)) f₂ :=
        (((quotientSlice G Q).mapComp' (f j).op.toLoc f₂.op.toLoc q.op.toLoc
          (by rw [← hf₂]; rfl)).hom.toNatTrans.app y).u
      change s₁ ≫ (m₁ ≫ m₂) = s₂
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc,
            hmapComp'_hom_fst_fst (f j) f₂ q hf₂, hmapComp'_inv_fst (f i) f₁ q hf₁,
            ← Category.assoc s₁, pullback.lift_fst, pullback.lift_fst, hab]
        · rw [Category.assoc, Category.assoc, Category.assoc,
            hmapComp'_hom_fst_snd (f j) f₂ q hf₂, ← Category.assoc m₁ (pullback.snd y.π q),
            hmapComp'_inv_snd (f i) f₁ q hf₁, ← Category.assoc s₁,
            pullback.lift_snd, Category.id_comp, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc,
          hmapComp'_hom_snd (f j) f₂ q hf₂, hmapComp'_inv_snd (f i) f₁ q hf₁,
          pullback.lift_snd, pullback.lift_snd]
    have hstep := congrArg (fun m => s₁ ≫ m ≫ pullback.fst (D.obj j).π f₂ ≫ (D.obj j).eps) hcomm_u2
    dsimp only at hstep
    have hDcomm : (D.hom q f₁ f₂ hf₁ hf₂).u ≫ pullback.fst (D.obj j).π f₂ ≫ (D.obj j).eps =
        pullback.fst (D.obj i).π f₁ ≫ (D.obj i).eps :=
      (D.hom q f₁ f₂ hf₁ hf₂).commutes
    have hmap_fst (k : I) (gk : Z ⟶ U k) :
        (((quotientSlice G Q).map gk.op.toLoc).toFunctor.map (φ k)).u ≫
          pullback.fst (D.obj k).π gk =
        pullback.fst (pullback.snd y.π (f k)) gk ≫ (φ k).u :=
      pullback.lift_fst _ _ _
    have hlhs :
        s₁ ≫ ((((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (φ i)).u ≫
            (D.hom q f₁ f₂ hf₁ hf₂).u) ≫ pullback.fst (D.obj j).π f₂ ≫ (D.obj j).eps =
          a ≫ epsLoc i := by
      rw [Category.assoc, hDcomm, ← Category.assoc (((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (φ i)).u,
        hmap_fst i f₁, Category.assoc, ← Category.assoc s₁, pullback.lift_fst]
    have hrhs :
        s₁ ≫ (((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u ≫
            (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (φ j)).u) ≫
            pullback.fst (D.obj j).π f₂ ≫ (D.obj j).eps =
          b ≫ epsLoc j := by
      rw [Category.assoc ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u,
        ← Category.assoc s₁, hs₁_trans,
        ← Category.assoc (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (φ j)).u,
        hmap_fst j f₂, Category.assoc, ← Category.assoc s₂, pullback.lift_fst]
    exact hlhs.symm.trans (hstep.trans hrhs)
  -- Glue `epsLoc` along `𝒱E` in `Scheme`
  have hcompatScheme (i j : I) :
      pullback.fst (𝒱E.f i) (𝒱E.f j) ≫ (epsLoc i).left =
        pullback.snd (𝒱E.f i) (𝒱E.f j) ≫ (epsLoc j).left := by
    have hpb := (IsPullback.of_hasPullback (pullback.fst y.π (f i)) (pullback.fst y.π (f j))).map
      (Over.forget S)
    have h := congrArg CommaMorphism.left (hcompatOver i j)
    have h1 := congrArg (hpb.isoPullback.inv ≫ ·) h
    simp only [Over.comp_left] at h1
    change hpb.isoPullback.inv ≫ (Over.forget S).map (pullback.fst _ _) ≫ (epsLoc i).left =
      hpb.isoPullback.inv ≫ (Over.forget S).map (pullback.snd _ _) ≫ (epsLoc j).left at h1
    rw [hpb.isoPullback_inv_fst_assoc, hpb.isoPullback_inv_snd_assoc] at h1
    exact h1
  let epsLeft : y.E.left ⟶ P.left := 𝒱E.glueMorphisms (fun i => (epsLoc i).left) hcompatScheme
  have hepsOverS : epsLeft ≫ P.hom = y.E.hom := by
    refine 𝒱E.hom_ext _ _ fun i => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact (epsLoc i).w.trans (pullback.fst y.π (f i)).w.symm
  let eps : y.E ⟶ P := Over.homMk epsLeft hepsOverS
  have heps_fac (i : I) : pullback.fst y.π (f i) ≫ eps = (φ i).u ≫ (D.obj i).eps := by
    apply Over.OverMorphism.ext
    exact 𝒱E.ι_glueMorphisms (fun i => (epsLoc i).left) hcompatScheme i
  -- Check `IsModHom G eps` locally on the open cover `G ⊗ pullback y.π (f i) ⟶ G ⊗ y.E`
  have hpbGE (i : I) :
      IsPullback (G ◁ pullback.fst y.π (f i)) (snd G (pullback y.π (f i)))
        (snd G y.E) (pullback.fst y.π (f i)) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (G ◁ pullback.fst y.π (f i)) (snd G (pullback y.π (f i))) (by simp))
      fun s => ?_)
    refine ⟨CartesianMonoidalCategory.lift (s.fst ≫ fst G y.E) s.snd, ?_, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using s.condition.symm
    · simp
    · intro m hm1 hm2
      apply CartesianMonoidalCategory.hom_ext
      · rw [← hm1]; simp
      · simpa using hm2
  have hpbGE_sch (i : I) :
      IsPullback (G ◁ pullback.fst y.π (f i)).left (snd G (pullback y.π (f i))).left
        (snd G y.E).left (pullback.fst y.π (f i)).left :=
    (hpbGE i).map (Over.forget S)
  let 𝒱GE : Scheme.OpenCover (G ⊗ y.E).left :=
    { I₀ := I
      X i := (G ⊗ pullback y.π (f i)).left
      f i := (G ◁ pullback.fst y.π (f i)).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ?_, fun i => ?_⟩
        · obtain ⟨i, u, hu⟩ := 𝒱E.exists_eq ((snd G y.E).left p)
          obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
            (f := (snd G y.E).left) (g := (pullback.fst y.π (f i)).left) p u hu.symm
          refine ⟨i, (hpbGE_sch i).isoPullback.inv z, ?_⟩
          change ((hpbGE_sch i).isoPullback.inv ≫ (G ◁ pullback.fst y.π (f i)).left) z = p
          rw [(hpbGE_sch i).isoPullback_inv_fst]
          exact hz1
        · have : IsOpenImmersion (pullback.fst y.π (f i)).left := 𝒱E.map_prop i
          exact MorphismProperty.of_isPullback (hpbGE_sch i).flip this }
  have hEquiv : letI := y.act; IsModHom G eps := by
    let : ModObj G y.E := y.act
    refine ⟨Over.OverMorphism.ext (𝒱GE.hom_ext _ _ fun i => ?_)⟩
    change ((G ◁ pullback.fst y.π (f i)) ≫ γ[G, y.E] ≫ eps).left =
      ((G ◁ pullback.fst y.π (f i)) ≫ (G ◁ eps) ≫ γ[G, P]).left
    congr 1
    have hsmul_fst :
        pullbackSMul y.π (f i) y.isTorsor.actOver ≫ pullback.fst y.π (f i) =
          (G ◁ pullback.fst y.π (f i)) ≫ γ[G, y.E] :=
      pullback.lift_fst _ _ _
    have hφ_eq :
        pullbackSMul y.π (f i) y.isTorsor.actOver ≫ (φ i).u =
          (G ◁ (φ i).u) ≫ γ[G, (D.obj i).E] :=
      (φ i).equivariant.smul_hom
    have hD_eq : γ[G, (D.obj i).E] ≫ (D.obj i).eps = (G ◁ (D.obj i).eps) ≫ γ[G, P] :=
      (D.obj i).isEquivariant.smul_hom
    calc (G ◁ pullback.fst y.π (f i)) ≫ γ[G, y.E] ≫ eps
        = ((G ◁ pullback.fst y.π (f i)) ≫ γ[G, y.E]) ≫ eps := (Category.assoc _ _ _).symm
      _ = (pullbackSMul y.π (f i) y.isTorsor.actOver ≫ pullback.fst y.π (f i)) ≫ eps := by
          rw [hsmul_fst]
      _ = pullbackSMul y.π (f i) y.isTorsor.actOver ≫ (φ i).u ≫ (D.obj i).eps := by
          rw [Category.assoc, heps_fac i]
      _ = ((G ◁ (φ i).u) ≫ γ[G, (D.obj i).E]) ≫ (D.obj i).eps := by
          rw [← Category.assoc, hφ_eq]
      _ = (G ◁ (φ i).u) ≫ (G ◁ (D.obj i).eps) ≫ γ[G, P] := by
          rw [Category.assoc, hD_eq]
      _ = (G ◁ ((φ i).u ≫ (D.obj i).eps)) ≫ γ[G, P] := by
          rw [← whiskerLeft_comp_assoc]
      _ = (G ◁ (pullback.fst y.π (f i) ≫ eps)) ≫ γ[G, P] := by
          rw [heps_fac i]
      _ = (G ◁ pullback.fst y.π (f i)) ≫ (G ◁ eps) ≫ γ[G, P] := by
          rw [whiskerLeft_comp_assoc]
  -- Assemble `x` and local isomorphisms `e i : pullbackObj (f i) x ≅ D.obj i`
  refine ⟨eps, hEquiv, fun i => ?_⟩
  let x : QuotientStackObj G P T :=
    { E := y.E
      π := y.π
      act := y.act
      isTorsor := y.isTorsor
      eps := eps
      isEquivariant := hEquiv }
  let eHom : pullbackObj (f i) x ⟶ D.obj i :=
    { u := (φ i).u
      overT := (φ i).overT
      isIso := (φ i).isIso
      equivariant := (φ i).equivariant
      commutes := (heps_fac i).symm }
  have : IsIso (φ i).u := (φ i).isIso
  let eInv : D.obj i ⟶ pullbackObj (f i) x :=
    { u := inv (φ i).u
      overT := by
        rw [IsIso.inv_comp_eq]
        exact (φ i).overT.symm
      isIso := inferInstance
      equivariant := by
        let : ModObj G (pullbackObj (f i) x).E := (pullbackObj (f i) x).act
        let : ModObj G (D.obj i).E := (D.obj i).act
        refine ⟨?_⟩
        rw [← cancel_mono (φ i).u, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          Category.assoc, (φ i).equivariant.smul_hom]
        change γ[G, (D.obj i).E] = (G ◁ inv (φ i).u) ≫ (G ◁ (φ i).u) ≫ γ[G, (D.obj i).E]
        rw [← whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      commutes := by
        rw [IsIso.inv_comp_eq]
        exact heps_fac i }
  refine ⟨⟨eHom, eInv, QuotientStackHom.ext (IsIso.hom_inv_id (φ i).u),
      QuotientStackHom.ext (IsIso.inv_hom_id (φ i).u)⟩, hφ_u i⟩

end HodgeAtoms.Stack
