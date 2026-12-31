module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import StacksFrontier.AlgebraicGeometry.Spaces.FieldPointGaloisDescent
import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

/-- Every field-valued point of a Deligne–Mumford stack `Y`, read through a map
`τ : h_K ⟶ Y` from the stack of a field spectrum `K` and a `K`-point `a` of `K`, is picked
up, after a finite separable field extension `e : K' ⟶ K`, by an affine étale scheme chart:
there are an affine scheme `W₀`, a representable étale map `w : h_{W₀} ⟶ Y`, a `K'`-point
`s` of `W₀`, and in the fibre of `Y` over `K'` an isomorphism `τ(a ∘ e) ≅ w(s)`. -/
@[blueprint "stack_relative_differential_affine_cover.target_chart_point"]
theorem dmAffineTargetChart_point
    (hY : IsDeligneMumford Y) (K : Scheme.{u}) (hK : IsSpecOfField K)
    (τ : (schemeStack K).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (a : (yoneda.obj K).obj (op K)) :
    ∃ (K' : Scheme.{u}) (_ : IsSpecOfField K') (e : K' ⟶ K) (_ : Etale e)
      (W₀ : Scheme.{u}) (_ : IsAffine W₀)
      (w : (schemeStack W₀).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) w)
      (s : (yoneda.obj W₀).obj (op K')),
      Nonempty (((τ.app ⟨op K'⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((yoneda.obj K).map (op e) a)))) ≅
        ((w.app ⟨op K'⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
  classical
  obtain ⟨U, p, hpEt, hpSurj⟩ := hY.exists_etale_atlas
  let aTrans : (schemeStack K).toSchPseudofunctor.StrongTrans
      (schemeStack K).toSchPseudofunctor :=
    ofPresheafHom (yonedaEquiv.symm a)
  let t0 : (schemeStack K).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    aTrans.vcomp τ
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  obtain ⟨R₁, π₁, hEt_u⟩ := hpEt.2.2 K t0
  obtain ⟨R₂, π₂, hSurj_u₂⟩ := hpSurj.2.2 K t0
  let u : π₁.U ⟶ K := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let u₂ : π₂.U ⟶ K := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hEt' : Etale u := hEt_u
  have hSurj_u : Surjective u := by
    let p₂ := (R₂.equiv (op π₂.U)).obj
      (show ULift.{u + 1} (Discrete (R₂.space.obj (op π₂.U))) from
        ⟨⟨π₂.a.app (op π₂.U) (𝟙 π₂.U)⟩⟩)
    have _ := R₁.isEquivalence (op π₂.U)
    let r₁Obj := (R₁.equiv (op π₂.U)).objPreimage p₂
    let r₁ : R₁.space.obj (op π₂.U) := pt R₁.space r₁Obj
    have hr₁_base : R₁.toBase.app (op π₂.U) r₁ = u₂ := by
      have hIso : (R₁.equiv (op π₂.U)).obj r₁Obj ≅ p₂ :=
        (R₁.equiv (op π₂.U)).objObjPreimageIso p₂
      have hSnd : pt (yoneda.obj K) ((R₁.equiv (op π₂.U)).obj r₁Obj).snd =
          pt (yoneda.obj K) p₂.snd :=
        hom_eq (yoneda.obj K) hIso.hom.snd
      have hEq1 : R₁.toBase.app (op π₂.U) r₁ =
          pt (yoneda.obj K) ((R₁.equiv (op π₂.U)).obj r₁Obj).snd := by
        rcases r₁Obj with ⟨⟨r₁'⟩⟩
        rfl
      have hEq2 : pt (yoneda.obj K) p₂.snd = u₂ := by
        have hpre : yoneda.map u₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
        have happ := congrArg (fun (φ : yoneda.obj π₂.U ⟶ yoneda.obj K) =>
          φ.app (op π₂.U) (𝟙 π₂.U)) hpre
        simpa [SpaceRep.toBase, hE, p₂] using happ.symm
      exact hEq1.trans (hSnd.trans hEq2)
    let r₁' : yoneda.obj π₂.U ⟶ R₁.space := yonedaEquiv.symm r₁
    have hr₁'_comp : r₁' ≫ R₁.toBase = yoneda.map u₂ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hr₁_base]
      simp [yonedaEquiv]
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    have hs_surj : Surjective (hr.snd r₁') := π₁.isEtaleAtlas.surjective_snd r₁'
    let fstHom : hr.pullback r₁' ⟶ π₁.U := yoneda.preimage (hr.fst r₁')
    have hcomm : fstHom ≫ u = hr.snd r₁' ≫ u₂ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage,
        ← Category.assoc, hr.w r₁', Category.assoc, hr₁'_comp]
    constructor
    intro z
    obtain ⟨w₂, hw₂⟩ := hSurj_u₂.surj z
    obtain ⟨q, hq⟩ := hs_surj.surj w₂
    refine ⟨fstHom q, ?_⟩
    have hq' : u (fstHom q) = u₂ w₂ := by
      have := congrArg (fun (f : hr.pullback r₁' ⟶ K) => f q) hcomm
      simpa [Scheme.Hom.comp_apply, hq] using this
    exact hq'.trans hw₂
  -- Transport `K` to `Spec` of its field.
  have hKex : ∃ (Fld : CommRingCat.{u}), IsField Fld ∧ Nonempty (K ≅ Spec Fld) := hK
  obtain ⟨Fld, hFld, ⟨eK⟩⟩ := hKex
  letI : Field Fld := IsField.toField hFld
  have hRingEq : (@CommRingCat.of Fld Field.toCommRing) = Fld :=
    CommRingCat.of_carrier Fld
  let eKfull : K ≅ Spec (@CommRingCat.of Fld Field.toCommRing) :=
    eK ≪≫ (eqToIso (congrArg Spec hRingEq)).symm
  haveI hEt_q : Etale (u ≫ eKfull.hom) := by
    haveI := hEt'
    infer_instance
  have hne : Nonempty π₁.U := by
    obtain ⟨x, hx⟩ := hSurj_u.surj (eKfull.inv default)
    exact ⟨x⟩
  obtain ⟨L, hLField, hLAlg, hLFin, hLPar, f, hf⟩ :=
    Stacks.AlgebraicGeometry.Etale.exists_finiteSeparable_point Fld (u ≫ eKfull.hom) hne
  letI : Field L := hLField
  letI : Algebra Fld L := hLAlg
  letI : Module.Finite Fld L := hLFin
  haveI : Algebra.IsSeparable Fld L := hLPar
  haveI : FiniteDimensional Fld L := hLFin
  have hEtSpec := Stacks.AlgebraicGeometry.etale_specMap_algebraMap Fld L
  have heEt : Etale (f ≫ u) := by
    have h1 : Etale (f ≫ (u ≫ eKfull.hom)) := by
      rw [hf]
      exact hEtSpec
    have heq : f ≫ u = (f ≫ (u ≫ eKfull.hom)) ≫ eKfull.inv := by
      simp [Category.assoc]
    rw [heq]
    haveI := h1
    infer_instance
  let K' : Scheme.{u} := Spec (.of L)
  let e : K' ⟶ K := f ≫ u
  have hK'field : IsSpecOfField K' :=
    ⟨CommRingCat.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩
  -- The pullback object over `K'`.
  let rElem : R₁.space.obj (op K') := π₁.a.app (op K') f
  let p' := (R₁.equiv (op K')).obj
    (show ULift.{u + 1} (Discrete (R₁.space.obj (op K'))) from ⟨⟨rElem⟩⟩)
  let sU : K' ⟶ U := pt (yoneda.obj U) p'.fst
  have hp'_snd : pt (yoneda.obj K) p'.snd = e := by
    have hpre : yoneda.map u = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
    have happ := congrArg (fun (φ : yoneda.obj π₁.U ⟶ yoneda.obj K) =>
      φ.app (op K') f) hpre
    show pt (yoneda.obj K) p'.snd = f ≫ u
    simpa [SpaceRep.toBase, hE, p', rElem] using happ.symm
  -- Replace the atlas scheme by an affine open around the point of `U`.
  obtain ⟨V, hVaff, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := sU default) (U := ⊤) (by simp)
  have hVaff' : IsAffine V.toScheme := hVaff
  have hrange : Set.range ⇑sU ⊆ Set.range ⇑V.ι := by
    rintro _ ⟨y, rfl⟩
    have hy : y = default := Subsingleton.elim y default
    refine ⟨⟨sU default, hxV⟩, ?_⟩
    simp [hy]
  let sW : K' ⟶ V.toScheme := IsOpenImmersion.lift V.ι sU hrange
  have hsW : sW ≫ V.ι = sU := IsOpenImmersion.lift_fac V.ι sU hrange
  let ιMap : (schemeStack V.toScheme).toSchPseudofunctor.StrongTrans
      (schemeStack U).toSchPseudofunctor :=
    ofPresheafHom (yoneda.map V.ι)
  have hιrep : IsRepresentableWith (HoldsViaSome @Etale) ιMap :=
    schemeMap_isRepresentableWith V.ι (by infer_instance)
  have hcomp : ∀ {X Y Z : Scheme.{u}} (k : X ⟶ Y) (l : Y ⟶ Z),
      Etale k → Etale l → Etale (k ≫ l) := by
    intro X Y Z k l hk hl
    haveI := hk
    haveI := hl
    infer_instance
  let w : (schemeStack V.toScheme).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    ιMap.vcomp p
  have hw : IsRepresentableWith (HoldsViaSome @Etale) w :=
    compositionRepresentable_of_comp hcomp ιMap p hιrep hpEt
  have hfst : p'.fst =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op K')).symm sU := by
    apply pt_injective
    rfl
  have step1 : ((schemeStackMap V.ι).app ⟨op K'⟩).toFunctor.obj
        (ULift.up (Discrete.mk sW)) = p'.fst := by
    show ((schemeStackMap V.ι).app ⟨op K'⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V.toScheme) (op K')).symm sW) =
      p'.fst
    rw [schemeStackMap_app_obj_point, hsW, ← hfst]
  have eqW : ((w.app ⟨op K'⟩).toFunctor.obj (ULift.up (Discrete.mk sW))) =
      ((p.app ⟨op K'⟩).toFunctor.obj p'.fst) := by
    have hvcomp : ((w.app ⟨op K'⟩).toFunctor.obj (ULift.up (Discrete.mk sW))) =
        ((p.app ⟨op K'⟩).toFunctor.obj
          (((schemeStackMap V.ι).app ⟨op K'⟩).toFunctor.obj
            (ULift.up (Discrete.mk sW)))) := rfl
    rw [hvcomp, step1]
  have eqτ : ((τ.app ⟨op K'⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((yoneda.obj K).map (op e) a)))) =
      ((t0.app ⟨op K'⟩).toFunctor.obj p'.snd) := by
    have hvcompτ : ((t0.app ⟨op K'⟩).toFunctor.obj p'.snd) =
        ((τ.app ⟨op K'⟩).toFunctor.obj
          (((aTrans).app ⟨op K'⟩).toFunctor.obj p'.snd)) := rfl
    have haTrans_obj : (((aTrans).app ⟨op K'⟩).toFunctor.obj p'.snd) =
        ULift.up (Discrete.mk ((yoneda.obj K).map (op e) a)) := by
      apply pt_injective
      show (yoneda.obj K).map (op (pt (yoneda.obj K) p'.snd)) a =
        (yoneda.obj K).map (op e) a
      exact congrArg (fun q => (yoneda.obj K).map (op q) a) hp'_snd
    rw [hvcompτ, haTrans_obj]
    rfl
  refine ⟨K', hK'field, e, heEt, V.toScheme, hVaff', w, hw, sW, ⟨?_⟩⟩
  exact (eqToIso eqτ) ≪≫ p'.iso.symm ≪≫ (eqToIso eqW.symm)

end HodgeAtoms.Stack
