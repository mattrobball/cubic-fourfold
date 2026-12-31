module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.alg_space_reduction_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_point_lifts_to_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# Integral algebraic spaces, and integrality of coarse spaces of integral substacks

New-layer restatement (all schemes of a universe `u`; algebraic spaces are TauCeti's `AlgSpace`;
stacks over any base scheme `B`) of the old `integralAlgebraicSpace` and
`integral_coarse_moduli_space` (stated there over `Spec ℂ`; nothing in them uses the complex
numbers). The old definition carried the coarse-moduli setting as parameters; integrality is a
property of the algebraic space alone, so here it takes only the space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u


/-- Let `X` be a stack over `B` and `W` an integral closed substack of `X` (so `X` is
Deligne--Mumford, separated and of finite type over `B`). If an algebraic space `M`, with a
morphism `π_W : W ⟶ M`, is a coarse moduli space of `W` (as a stack over `B`, for some witnesses
that `W` is Deligne--Mumford, separated and of finite type over `B`), then `M` is an integral
algebraic space. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space"]
theorem integral_coarse_moduli_space {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralSubstack.IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hCoarse :
      ∃ (hDM : IsDeligneMumford W.W.toStack)
        (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
        (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
        (π_W : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M)),
        coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π_W) :
    integralAlgebraicSpace M := by
  classical
  open Opposite Limits in
  have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩) (f g : x ⟶ y), f = g := by
    intro P S x y f g
    cases f; cases g; congr
  rcases hCoarse with ⟨hDM, hSep, hFT, π_W, hCoarse⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: M is decent
    obtain ⟨q, hq, _⟩ := hCoarse.1 (AlgSpace.ofScheme.obj B) (W.W.toStackOver X).toBase
    let qh : M.obj ⟶ yoneda.obj B := q.hom
    have hq_sep : IsSeparatedHom qh :=
      coarseModuliSpace_isSeparatedHom (W.W.toStackOver X) hDM hSep hFT M π_W hCoarse q hq
    have pcomp : ∀ {A₁ A₂ A₃ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂) (ψ : A₂ ⟶ A₃) (x : Points A₁),
        Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
      exact pointsMap_comp
    have pid : ∀ (A₁ : SchemePresheaf.{u}) (x : Points A₁), Points.map (𝟙 A₁) x = x := by
      exact pointsMap_id
    have pcont : ∀ {A₁ A₂ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂), Continuous (Points.map φ) := by
      intro A₁ A₂ φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pcomp u φ _).symm
      rw [h]
      exact continuous_iSup_rng (i := U)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have compactIso : ∀ {A₁ A₂ : SchemePresheaf.{u}} (e : A₁ ≅ A₂),
        CompactSpace (Points A₁) ↔ CompactSpace (Points A₂) := by
      intro A₁ A₂ e
      let h : Points A₁ ≃ₜ Points A₂ :=
        Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv,
          fun x => by rw [← pcomp, e.hom_inv_id, pid],
          fun x => by rw [← pcomp, e.inv_hom_id, pid]⟩ (pcont e.hom) (pcont e.inv)
      exact ⟨fun h₁ => @Homeomorph.compactSpace _ _ _ _ h₁ h,
        fun h₂ => @Homeomorph.compactSpace _ _ _ _ h₂ h.symm⟩
    intro _x K _ α _
    refine (qcqs_algebraic_space_agreement
      (X := AlgSpace.ofScheme.obj (Spec (.of K))) (Y := M) α).1.mpr ?_
    intro S hS y
    let a : yoneda.obj (Spec (.of K)) ⟶ M.obj := homOfStrongTrans α
    let aB : Spec (.of K) ⟶ B := yoneda.preimage (a ≫ qh)
    let yB : S ⟶ B := yoneda.preimage (y ≫ qh)
    let PB : Scheme.{u} := pullback aB yB
    have haB_qc : QuasiCompact aB := by
      constructor
      intro U _ _
      exact (Set.toFinite (aB ⁻¹' U)).isCompact
    have hsnd_qc : QuasiCompact (pullback.snd aB yB) := inferInstance
    have hPB_compact : CompactSpace PB := by
      have : CompactSpace S := inferInstance
      have h1 : IsCompact ((pullback.snd aB yB) ⁻¹' (Set.univ : Set S)) :=
        hsnd_qc.isCompact_preimage _ isOpen_univ isCompact_univ
      exact isCompact_univ_iff.mp (by simpa using h1)
    let g : yoneda.obj PB ⟶ pullback qh qh :=
      pullback.lift (yoneda.map (pullback.fst aB yB) ≫ a)
        (yoneda.map (pullback.snd aB yB) ≫ y) (by
          simp only [Category.assoc]
          have haB' : a ≫ qh = yoneda.map aB := (yoneda.map_preimage (a ≫ qh)).symm
          have hyB' : y ≫ qh = yoneda.map yB := (yoneda.map_preimage (y ≫ qh)).symm
          rw [haB', hyB', ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
    have hYpb : IsPullback (yoneda.map (pullback.fst aB yB))
        (yoneda.map (pullback.snd aB yB)) (yoneda.map aB) (yoneda.map yB) :=
      (IsPullback.of_hasPullback aB yB).map yoneda
    have hdiagIso : pullback (pullback.diagonal qh) g ≅ pullback a y := by
      let P := pullback a y
      let Q := pullback (pullback.diagonal qh) g
      have hPaB : pullback.fst a y ≫ yoneda.map aB = pullback.snd a y ≫ yoneda.map yB := by
        rw [yoneda.map_preimage, yoneda.map_preimage, ← Category.assoc, ← Category.assoc,
          pullback.condition]
      let pPB : P ⟶ yoneda.obj PB := hYpb.lift (pullback.fst a y) (pullback.snd a y) hPaB
      let toQ : P ⟶ Q := pullback.lift (pullback.fst a y ≫ a) pPB (by
        apply pullback.hom_ext
        · simp [g, pPB, Category.assoc]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, g, pullback.lift_snd]
          rw [← Category.assoc, hYpb.lift_snd]
          exact pullback.condition)
      have hQcond : pullback.snd (pullback.diagonal qh) g ≫
            yoneda.map (pullback.fst aB yB) ≫ a =
          pullback.snd (pullback.diagonal qh) g ≫
            yoneda.map (pullback.snd aB yB) ≫ y := by
        have h1 := congrArg (fun m => m ≫ pullback.fst qh qh)
          (pullback.condition (f := pullback.diagonal qh) (g := g))
        have h2 := congrArg (fun m => m ≫ pullback.snd qh qh)
          (pullback.condition (f := pullback.diagonal qh) (g := g))
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
          Category.comp_id, g, pullback.lift_fst, pullback.lift_snd] at h1 h2
        exact h1.symm.trans h2
      let toP : Q ⟶ P := pullback.lift
        (pullback.snd (pullback.diagonal qh) g ≫ yoneda.map (pullback.fst aB yB))
        (pullback.snd (pullback.diagonal qh) g ≫ yoneda.map (pullback.snd aB yB))
        (by simpa only [Category.assoc] using hQcond)
      refine ⟨toP, toQ, ?_, ?_⟩
      · apply pullback.hom_ext
        · have h1 := congrArg (fun m => m ≫ pullback.fst qh qh)
            (pullback.condition (f := pullback.diagonal qh) (g := g))
          simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id] at h1
          have hg1 : g ≫ pullback.fst qh qh = yoneda.map (pullback.fst aB yB) ≫ a :=
            pullback.lift_fst _ _ _
          rw [hg1] at h1
          simp only [toP, toQ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.id_comp]
          exact h1.symm
        · apply hYpb.hom_ext <;> simp [toP, toQ, pPB, Category.assoc]
      · apply pullback.hom_ext <;> simp [toP, toQ, pPB, Category.assoc]
    let hr := hq_sep.rep
    let Z : Scheme.{u} := hr.pullback g
    let i : Z ⟶ PB := hr.snd g
    have hi : AlgebraicGeometry.IsClosedImmersion i := hq_sep.property_snd g
    have hZ_compact : CompactSpace Z := by
      have h1 : IsCompact (i ⁻¹' (Set.univ : Set PB)) :=
        hi.isClosedEmbedding.isCompact_preimage isCompact_univ
      exact isCompact_univ_iff.mp (by simpa using h1)
    have hPointsZ_compact : CompactSpace (Points (yoneda.obj Z)) := by
      have hcont : Continuous (schemePoint Z) := by
        have hfun : schemePoint Z = fun z : Z => Points.map (𝟙 (yoneda.obj Z)) (schemePoint Z z) :=
          funext fun z => (pid _ _).symm
        rw [hfun]
        exact continuous_iSup_rng (i := Z)
          (continuous_iSup_rng (i := 𝟙 (yoneda.obj Z)) continuous_coinduced_rng)
      have hsurj : Function.Surjective (schemePoint Z) := by
        intro z
        induction z using Points.ind with
        | mk fp =>
          rcases fp with ⟨T, ⟨R, hR, ⟨eT⟩⟩, t⟩
          let t' : T ⟶ Z := t
          let : Field R := hR.toField
          have : Nonempty (Spec (.of R)) := inferInstance
          obtain ⟨x0'⟩ := ‹Nonempty (Spec (.of R))›
          let x0 : T := eT.inv x0'
          refine ⟨t' x0, ?_⟩
          rw [schemePoint_eq]
          refine Points.sound ⟨Spec (T.residueField x0),
            ⟨T.residueField x0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            Spec.map (t'.residueFieldMap x0), T.fromSpecResidueField x0, ?_⟩
          change Spec.map (t'.residueFieldMap x0) ≫ Z.fromSpecResidueField (t' x0) =
            T.fromSpecResidueField x0 ≫ t'
          exact t'.SpecMap_residueFieldMap_fromSpecResidueField x0
      have huniv : IsCompact (Set.univ : Set (Points (yoneda.obj Z))) := by
        rw [← hsurj.range_eq, ← Set.image_univ]
        exact isCompact_univ.image hcont
      exact isCompact_univ_iff.mp huniv
    have hZiso : yoneda.obj Z ≅ pullback a y :=
      (hr.isPullback g).isoPullback.trans hdiagIso
    exact (compactIso hZiso).mp hPointsZ_compact
  · -- Part 2: every étale presentation of M is reduced
    obtain ⟨M_red, ι, hι_mono, hMred_red, hMred_fac⟩ := algSpace_reduction_exists M
    have hι_inj : ∀ T : Scheme.{u}, Function.Injective (ι.hom.app (op T)) := fun T => by
      have : Mono (ι.hom.app (op T)) := inferInstance
      exact (CategoryTheory.mono_iff_injective _).mp inferInstance
    obtain ⟨U, p, hp_et, hp_surj⟩ := W.etaleAtlas_exists
    have hU_red : IsReduced U := W.etaleAtlases_reduced U p hp_et hp_surj
    let u : yoneda.obj U ⟶ M.obj := homOfStrongTrans (p.vcomp π_W)
    obtain ⟨u', hu'⟩ := hMred_fac U u
    have hmem : ∀ (T : Scheme.{u}) (w : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ m' : M_red.obj.obj (op T),
          ι.hom.app (op T) m' = pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w) :=
      coarse_point_lifts_to_reduction W.W.toStack M π_W M_red ι hι_mono hMred_fac U p hp_et hp_surj
    -- Lift π_W along ι to π_W' : W.W.toStack ⟶ ofAlgSpace M_red
    let liftObj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : W.W.toStack.toSchPseudofunctor.obj b), M_red.obj.obj b.as :=
      fun b w => (hmem b.as.unop w).choose
    have hliftObj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : W.W.toStack.toSchPseudofunctor.obj b),
        ι.hom.app b.as (liftObj b w) = pt M.obj ((π_W.app b).toFunctor.obj w) :=
      fun b w => (hmem b.as.unop w).choose_spec
    let π_W' : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M_red) :=
      { app := fun b =>
          match b with
          | ⟨op T⟩ =>
            Cat.Hom.ofFunctor
              { obj := fun w => ⟨⟨liftObj ⟨op T⟩ w⟩⟩
                map := fun {w₁ w₂} k => homOfEq M_red.obj (T := T) (by
                  apply hι_inj T
                  change ι.hom.app (op T) (liftObj ⟨op T⟩ w₁) =
                    ι.hom.app (op T) (liftObj ⟨op T⟩ w₂)
                  rw [hliftObj, hliftObj]
                  exact hom_eq M.obj ((π_W.app ⟨op T⟩).toFunctor.map k))
                map_id := fun _ => discSub _ _ _ _ _ _
                map_comp := fun _ _ => discSub _ _ _ _ _ _ }
        naturality := fun {a b} v =>
          match a, b, v with
          | ⟨op T₁⟩, ⟨op T₂⟩, v =>
            Cat.Hom.isoMk
              (NatIso.ofComponents
                (fun w =>
                  have heq : liftObj ⟨op T₂⟩ ((W.W.toStack.toSchPseudofunctor.map v).toFunctor.obj w) =
                      M_red.obj.map v.as (liftObj ⟨op T₁⟩ w) := by
                    apply hι_inj T₂
                    rw [hliftObj, NatTrans.naturality_apply, hliftObj]
                    have h1 : M.obj.map v.as (pt M.obj ((π_W.app ⟨op T₁⟩).toFunctor.obj w)) =
                        pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map v).toFunctor.obj
                          ((π_W.app ⟨op T₁⟩).toFunctor.obj w)) :=
                      (pt_map M.obj v.as.unop ((π_W.app ⟨op T₁⟩).toFunctor.obj w)).symm
                    rw [h1]
                    exact hom_eq M.obj ((Cat.Hom.toNatIso (π_W.naturality v)).hom.app w)
                  ⟨homOfEq M_red.obj (T := T₂) heq,
                   homOfEq M_red.obj (T := T₂) heq.symm,
                   discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩)
                (fun _ => discSub _ _ _ _ _ _))
        naturality_id := fun a => by
          rcases a with ⟨⟨T⟩⟩
          ext w
          exact discSub _ _ _ _ _ _
        naturality_comp := fun {a b c} _ _ => by
          rcases a with ⟨⟨T₁⟩⟩; rcases b with ⟨⟨T₂⟩⟩; rcases c with ⟨⟨T₃⟩⟩
          ext w
          exact discSub _ _ _ _ _ _ }
    obtain ⟨r, ⟨mod_r⟩, _⟩ := hCoarse.1 M_red π_W'
    have hcomp_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_W.vcomp (HodgeAtoms.Stack.ofPresheafHom (r ≫ ι).hom)) π_W) := by
      refine ⟨{
        app := fun ⟨op T⟩ =>
          NatTrans.toCatHom₂
            { app := fun w => homOfEq M.obj (T := T) (by
                have hr_eq : r.hom.app (op T) (pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w)) =
                    liftObj ⟨op T⟩ w :=
                  hom_eq M_red.obj ((mod_r.app ⟨op T⟩).toNatTrans.app w)
                change ι.hom.app (op T) (r.hom.app (op T) (pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w))) =
                  pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w)
                exact (congrArg (ι.hom.app (op T)) hr_eq).trans (hliftObj ⟨op T⟩ w))
              naturality := fun {_ _} _ => discSub _ _ _ _ _ _ }
        naturality := fun {a b} _ => by
          rcases a with ⟨⟨T₁⟩⟩; rcases b with ⟨⟨T₂⟩⟩
          ext w
          exact discSub _ _ _ _ _ _ }⟩
    have hid_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_W.vcomp (HodgeAtoms.Stack.ofPresheafHom (𝟙 M : M ⟶ M).hom)) π_W) := by
      refine ⟨{
        app := fun ⟨op T⟩ =>
          NatTrans.toCatHom₂
            { app := fun w => homOfEq M.obj (T := T) rfl
              naturality := fun {_ _} _ => discSub _ _ _ _ _ _ }
        naturality := fun {a b} _ => by
          rcases a with ⟨⟨T₁⟩⟩; rcases b with ⟨⟨T₂⟩⟩
          ext w
          exact discSub _ _ _ _ _ _ }⟩
    obtain ⟨f_uniq, _, hf_uniq⟩ := hCoarse.1 M π_W
    have hrι : r ≫ ι = 𝟙 M := (hf_uniq (r ≫ ι) hcomp_mod).trans (hf_uniq (𝟙 M) hid_mod).symm
    have hrι_hom : r.hom ≫ ι.hom = 𝟙 M.obj := congrArg (fun k => k.hom) hrι
    have hιr_hom : ι.hom ≫ r.hom = 𝟙 M_red.obj := by
      apply (cancel_mono ι.hom).1
      rw [Category.assoc, hrι_hom, Category.comp_id, Category.id_comp]
    let eM : M.obj ≅ M_red.obj := ⟨r.hom, ι.hom, hrι_hom, hιr_hom⟩
    intro π
    exact hMred_red ⟨π.U, π.a ≫ eM.hom, π.isEtaleAtlas.comp_iso eM⟩
  · -- Part 3: |M| is irreducible
    let f : StackPoints W.W.toStack → Points M.obj :=
      Quot.lift
        (fun a => Points.mk ⟨a.S, a.isSpecOfField, pt M.obj ((π_W.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)
        (by
          rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
          refine Points.sound ⟨L, hL, i, j, ?_⟩
          have h1 : M.obj.map i.op (pt M.obj ((π_W.app ⟨op a.S⟩).toFunctor.obj a.x)) =
              pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                ((π_W.app ⟨op a.S⟩).toFunctor.obj a.x)) :=
            (pt_map M.obj i _).symm
          have h2 : M.obj.map j.op (pt M.obj ((π_W.app ⟨op b.S⟩).toFunctor.obj b.x)) =
              pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
                ((π_W.app ⟨op b.S⟩).toFunctor.obj b.x)) :=
            (pt_map M.obj j _).symm
          rw [h1, h2]
          exact hom_eq M.obj
            ((Cat.Hom.toNatIso (π_W.naturality i.op.toLoc)).inv.app a.x ≫
              (π_W.app ⟨op L⟩).toFunctor.map e.hom ≫
              (Cat.Hom.toNatIso (π_W.naturality j.op.toLoc)).hom.app b.x))
    have hf_cont : @Continuous _ _ (StackPoints.instTopologicalSpace W.W.toStack)
        inferInstance f := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
      rw [continuous_coinduced_dom]
      let u : yoneda.obj U ⟶ M.obj := homOfStrongTrans (p.vcomp π_W)
      have hfun : f ∘ StackPoints.ofScheme p = fun y : U => Points.map u (schemePoint U y) := by
        funext y
        let c := U.fromSpecResidueField y
        simp only [Function.comp_apply, schemePoint_eq, Points.map_mk]
        show Points.mk (FieldPoint.mk (Spec (U.residueField y)) _ _) =
          Points.mk (FieldPoint.mk (Spec (U.residueField y)) _ _)
        congr 1
        refine congrArg (FieldPoint.mk (Spec (U.residueField y)) _) ?_
        let idObj : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ :=
          ULift.up (Discrete.mk (𝟙 U))
        let cObj : (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (U.residueField y))⟩ :=
          ULift.up (Discrete.mk c)
        have hcomp_id : ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj ≅
            cObj :=
          ⟨homOfEq (yoneda.obj U) (Category.comp_id c),
           homOfEq (yoneda.obj U) (Category.comp_id c).symm,
           discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
        have hnat := (Cat.Hom.toNatIso (p.naturality c.op.toLoc)).inv.app idObj
        exact hom_eq M.obj ((π_W.app ⟨op (Spec (U.residueField y))⟩).toFunctor.map
          (hnat ≫ (p.app ⟨op (Spec (U.residueField y))⟩).toFunctor.map hcomp_id.hom))
      rw [hfun]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
    have hf_surj : Function.Surjective f := by
      intro z
      induction z using Points.ind with
      | mk a =>
        rcases a with ⟨S, ⟨R, hR, ⟨e⟩⟩, m⟩
        let : Field R := hR.toField
        let K := AlgebraicClosure R
        let i : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ e.inv
        let m' : M.obj.obj (op (Spec (.of K))) := M.obj.map i.op m
        obtain ⟨x, hq⟩ := hCoarse.2.exists_obj K m'
        let w : StackPoints W.W.toStack :=
          Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
        refine ⟨w, ?_⟩
        have hpm : pt M.obj ((π_W.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m' := hq
        show Points.mk _ = Points.mk _
        refine Points.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, 𝟙 _, i, ?_⟩
        simp [m', hpm]
    let : TopologicalSpace (StackPoints W.W.toStack) := StackPoints.instTopologicalSpace W.W.toStack
    have hW_irr : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    have huniv : IsIrreducible (Set.univ : Set (Points M.obj)) := by
      rw [← hf_surj.range_eq, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image f hf_cont.continuousOn
    exact { toPreirreducibleSpace := ⟨huniv.isPreirreducible⟩
            toNonempty := by obtain ⟨x, _⟩ := huniv.nonempty; exact ⟨x⟩ }

end HodgeAtoms.Stack
