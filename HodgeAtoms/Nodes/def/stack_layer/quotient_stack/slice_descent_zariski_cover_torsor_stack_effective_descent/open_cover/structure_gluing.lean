module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.carrier_gluing
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transition.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
@[blueprint "slice_descent_zariski_cover_torsor_stack_open_cover_structure_gluing"]
theorem quotientSlice_openCover_structureGlue (G : Over S) [GrpObj G]
    {P : Over S} [ModObj G P]
    {T : Over S} {I : Type u} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left)
    (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left)
    (D : (quotientSlice G P).DescentData f) :
    ∃ (x : QuotientStackObj G P T) (a : ((quotientSlice G P).toDescentData f).obj x ≅ D)
      (h : (quotientSlice_openCover_carrierGlueData hf D).glued ≅ x.E.left),
      ∀ i : I, (a.hom.hom i).u.left ≫
          (quotientSlice_openCover_carrierGlueData hf D).toGlueData.ι i ≫ h.hom =
        (pullback.fst x.π (f i)).left := by
  classical
  have : ∀ i, IsOpenImmersion (f i).left := hf
  have : ∀ i, Mono (f i) := fun i =>
    (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (f i).left))
  let GD : Scheme.GlueData.{u} := quotientSlice_openCover_carrierGlueData hf D
  -- Step 1: Structure map `πLeft : GD.glued ⟶ T.left`, `E : Over S`, `π : E ⟶ T`, `ιOver i : (D.obj i).E ⟶ E`
  have hπ_glue : ∀ (ij : (MultispanShape.prod GD.J).L),
      GD.toGlueData.diagram.fst ij ≫ ((D.obj ij.1).π ≫ f ij.1).left =
        GD.toGlueData.diagram.snd ij ≫ ((D.obj ij.2).π ≫ f ij.2).left := by
    rintro ⟨i, j⟩
    change (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)) ≫ (D.obj i).π ≫ f i).left =
      ((quotientSliceDescentTransition D i j ≫
        pullback.fst (D.obj j).π (pullback.fst (f j) (f i))) ≫ (D.obj j).π ≫ f j).left
    congr 1
    rw [Category.assoc, quotientSliceDescentTransition_fst_assoc,
      ← Category.assoc (quotientSliceDescentTransport _ _ _ _),
      quotientSliceDescentTransport_π, Category.assoc, ← pullback.condition,
      pullback.condition_assoc]
  let πLeft : GD.glued ⟶ T.left :=
    Multicoequalizer.desc GD.toGlueData.diagram T.left (fun i => ((D.obj i).π ≫ f i).left) hπ_glue
  have hι_πLeft (i : I) : GD.toGlueData.ι i ≫ πLeft = ((D.obj i).π ≫ f i).left :=
    Multicoequalizer.π_desc GD.toGlueData.diagram T.left (fun i => ((D.obj i).π ≫ f i).left) hπ_glue i
  let E : Over S := Over.mk (πLeft ≫ T.hom)
  let π : E ⟶ T := Over.homMk πLeft rfl
  let ιOver (i : I) : (D.obj i).E ⟶ E :=
    Over.homMk (GD.toGlueData.ι i) (by
      change GD.toGlueData.ι i ≫ πLeft ≫ T.hom = (D.obj i).E.hom
      rw [← Category.assoc, hι_πLeft, Over.comp_left, Category.assoc, (f i).w, (D.obj i).π.w])
  have hιOver_π (i : I) : ιOver i ≫ π = (D.obj i).π ≫ f i :=
    Over.OverMorphism.ext (hι_πLeft i)
  have hglueOver (i j : I) :
      quotientSliceDescentTransition D i j ≫
          pullback.fst (D.obj j).π (pullback.fst (f j) (f i)) ≫ ιOver j =
        pullback.fst (D.obj i).π (pullback.fst (f i) (f j)) ≫ ιOver i := by
    apply Over.OverMorphism.ext
    exact GD.toGlueData.glue_condition i j
  have (i : I) : Mono (ιOver i) :=
    (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (GD.toGlueData.ι i)))
  -- Step 2: Pullback square `(D.obj i).E ⟶ E` over `U i ⟶ T`
  have hpreimage_πLeft (i : I) :
      πLeft ⁻¹' (Set.range (f i).left) = Set.range (GD.toGlueData.ι i) := by
    ext z
    constructor
    · rintro ⟨ui, hui⟩
      obtain ⟨j, ej, rfl⟩ := GD.ι_jointly_surjective z
      have heq : (f j).left ((D.obj j).π.left ej) = (f i).left ui := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← hι_πLeft j, Scheme.Hom.comp_apply]
        exact hui.symm
      have hpb_f := (IsPullback.of_hasPullback (f j) (f i)).map (Over.forget S)
      obtain ⟨u0, hu0_1, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := (f j).left) (g := (f i).left) ((D.obj j).π.left ej) ui heq
      let uji : (pullback (f j) (f i)).left := hpb_f.isoPullback.inv u0
      have huji_fst : (pullback.fst (f j) (f i)).left uji = (D.obj j).π.left ej := by
        change (hpb_f.isoPullback.inv ≫ (Over.forget S).map (pullback.fst (f j) (f i))) u0 = _
        rw [hpb_f.isoPullback_inv_fst]
        exact hu0_1
      have hpb_V := (IsPullback.of_hasPullback (D.obj j).π (pullback.fst (f j) (f i))).map
        (Over.forget S)
      obtain ⟨v0, hv0_1, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := (D.obj j).π.left) (g := (pullback.fst (f j) (f i)).left) ej uji huji_fst.symm
      let v : GD.V (j, i) := hpb_V.isoPullback.inv v0
      have hv_fst : GD.f j i v = ej := by
        change (hpb_V.isoPullback.inv ≫ (Over.forget S).map
          (pullback.fst (D.obj j).π (pullback.fst (f j) (f i)))) v0 = ej
        rw [hpb_V.isoPullback_inv_fst]
        exact hv0_1
      refine ⟨(GD.t j i ≫ GD.f i j) v, ?_⟩
      change (GD.t j i ≫ GD.f i j ≫ GD.toGlueData.ι i) v = GD.toGlueData.ι j ej
      rw [GD.toGlueData.glue_condition j i, Scheme.Hom.comp_apply, hv_fst]
    · rintro ⟨ei, rfl⟩
      refine ⟨(D.obj i).π.left ei, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hι_πLeft i, Over.comp_left]
      rfl
  have hpb_chart_sch (i : I) :
      IsPullback (GD.toGlueData.ι i) (D.obj i).π.left πLeft (f i).left := by
    refine ⟨⟨by rw [hι_πLeft i]; rfl⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      apply IsOpenImmersion.lift (GD.toGlueData.ι i) s.fst
      rw [← hpreimage_πLeft i]
      rintro _ ⟨w, rfl⟩
      exact ⟨s.snd w, by rw [← Scheme.Hom.comp_apply, ← s.condition, Scheme.Hom.comp_apply]⟩
    · intro s
      exact IsOpenImmersion.lift_fac _ _ _
    · intro s
      rw [← cancel_mono (f i).left, Category.assoc, ← Over.comp_left, ← hι_πLeft i,
        IsOpenImmersion.lift_fac_assoc, s.condition]
    · intro s m hm1 _
      rw [← cancel_mono (GD.toGlueData.ι i), hm1, IsOpenImmersion.lift_fac]
  have hpb_chart_over (i : I) : IsPullback (ιOver i) (D.obj i).π π (f i) := by
    refine ⟨⟨hιOver_π i⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      let sSch : PullbackCone πLeft (f i).left :=
        PullbackCone.mk s.fst.left s.snd.left (congrArg CommaMorphism.left s.condition)
      let mLeft : s.pt.left ⟶ (D.obj i).E.left := (hpb_chart_sch i).isLimit.lift sSch
      refine Over.homMk mLeft ?_
      have hm1 : mLeft ≫ GD.toGlueData.ι i = s.fst.left :=
        (hpb_chart_sch i).isLimit.fac sSch .left
      change mLeft ≫ (D.obj i).E.hom = s.pt.hom
      rw [← (ιOver i).w]
      change mLeft ≫ GD.toGlueData.ι i ≫ E.hom = s.pt.hom
      rw [← Category.assoc, hm1, s.fst.w]
    · intro s
      exact Over.OverMorphism.ext ((hpb_chart_sch i).isLimit.fac _ .left)
    · intro s
      exact Over.OverMorphism.ext ((hpb_chart_sch i).isLimit.fac _ .right)
    · intro s m hm1 _
      rw [← cancel_mono (ιOver i), hm1]
      let sSch : PullbackCone πLeft (f i).left :=
        PullbackCone.mk s.fst.left s.snd.left (congrArg CommaMorphism.left s.condition)
      exact Over.OverMorphism.ext ((hpb_chart_sch i).isLimit.fac sSch .left).symm
  -- Canonical isomorphism `k i : pullback π (f i) ≅ (D.obj i).E`
  let k (i : I) : pullback π (f i) ≅ (D.obj i).E := (hpb_chart_over i).isoPullback.symm
  have hk_hom_ι (i : I) : (k i).hom ≫ ιOver i = pullback.fst π (f i) :=
    (hpb_chart_over i).isoPullback_inv_fst
  have hk_hom_π (i : I) : (k i).hom ≫ (D.obj i).π = pullback.snd π (f i) :=
    (hpb_chart_over i).isoPullback_inv_snd
  -- Step 3: Glue `eps : E ⟶ P`
  have heps_glue : ∀ (ij : (MultispanShape.prod GD.J).L),
      GD.toGlueData.diagram.fst ij ≫ (D.obj ij.1).eps.left =
        GD.toGlueData.diagram.snd ij ≫ (D.obj ij.2).eps.left := by
    rintro ⟨i, j⟩
    change (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)) ≫ (D.obj i).eps).left =
      ((quotientSliceDescentTransition D i j ≫
        pullback.fst (D.obj j).π (pullback.fst (f j) (f i))) ≫ (D.obj j).eps).left
    congr 1
    rw [quotientSliceDescentTransition_def, Category.assoc, Category.assoc,
      pullback.lift_fst_assoc, Category.comp_id]
    exact ((D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j))
      (pullback.snd (f i) (f j)) rfl pullback.condition.symm).commutes).symm
  let epsLeft : GD.glued ⟶ P.left :=
    Multicoequalizer.desc GD.toGlueData.diagram P.left (fun i => (D.obj i).eps.left) heps_glue
  have hι_epsLeft (i : I) : GD.toGlueData.ι i ≫ epsLeft = (D.obj i).eps.left :=
    Multicoequalizer.π_desc GD.toGlueData.diagram P.left (fun i => (D.obj i).eps.left) heps_glue i
  have hepsOverS : epsLeft ≫ P.hom = E.hom := by
    refine GD.openCover.hom_ext _ _ fun i => ?_
    change GD.toGlueData.ι i ≫ epsLeft ≫ P.hom = GD.toGlueData.ι i ≫ E.hom
    rw [← Category.assoc, hι_epsLeft i, (D.obj i).eps.w]
    exact (ιOver i).w.symm
  let eps : E ⟶ P := Over.homMk epsLeft hepsOverS
  have hιOver_eps (i : I) : ιOver i ≫ eps = (D.obj i).eps :=
    Over.OverMorphism.ext (hι_epsLeft i)
  -- Step 4: Glue the `G`-action `act : ModObj G E`
  -- First: `V_ij` is the pullback of `ιOver i` and `ιOver j` in `Over S`
  have hpb_V_over (i j : I) :
      IsPullback (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)))
        (quotientSliceDescentTransition D i j ≫
          pullback.fst (D.obj j).π (pullback.fst (f j) (f i)))
        (ιOver i) (ιOver j) := by
    have hlim : IsLimit (GD.vPullbackCone i j) := GD.vPullbackConeIsLimit i j
    refine ⟨⟨(hglueOver i j).symm⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      let sSch : PullbackCone (GD.toGlueData.ι i) (GD.toGlueData.ι j) :=
        PullbackCone.mk s.fst.left s.snd.left (congrArg CommaMorphism.left s.condition)
      refine Over.homMk (hlim.lift sSch) ?_
      have hm1 : hlim.lift sSch ≫ GD.f i j = s.fst.left := hlim.fac sSch .left
      change hlim.lift sSch ≫ (pullback (D.obj i).π (pullback.fst (f i) (f j))).hom = s.pt.hom
      rw [← (pullback.fst (D.obj i).π (pullback.fst (f i) (f j))).w]
      change hlim.lift sSch ≫ GD.f i j ≫ (D.obj i).E.hom = s.pt.hom
      rw [← Category.assoc, hm1, s.fst.w]
    · intro s
      exact Over.OverMorphism.ext (hlim.fac _ .left)
    · intro s
      exact Over.OverMorphism.ext (hlim.fac _ .right)
    · intro s m hm1 _
      have : Mono (pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) :=
        (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (GD.f i j)))
      rw [← cancel_mono (pullback.fst (D.obj i).π (pullback.fst (f i) (f j))), hm1]
      let sSch : PullbackCone (GD.toGlueData.ι i) (GD.toGlueData.ι j) :=
        PullbackCone.mk s.fst.left s.snd.left (congrArg CommaMorphism.left s.condition)
      exact Over.OverMorphism.ext (hlim.fac sSch .left).symm
  -- Helper: `X ⊗ _` preserves pullbacks in `Over S`, and `X ◁ u` is a pullback of `u` along `snd X _`
  have hpb_whiskerLeft : ∀ {X A B C Z : Over S} {p₁ : Z ⟶ A} {p₂ : Z ⟶ B}
      {q₁ : A ⟶ C} {q₂ : B ⟶ C}, IsPullback p₁ p₂ q₁ q₂ →
      IsPullback (X ◁ p₁) (X ◁ p₂) (X ◁ q₁) (X ◁ q₂) := by
    intro X A B C Z p₁ p₂ q₁ q₂ hpb
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (X ◁ p₁) (X ◁ p₂) (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, hpb.w]))
      fun s => ?_)
    have hfst : s.fst ≫ fst X A = s.snd ≫ fst X B := by
      have h := congrArg (· ≫ fst X C) s.condition
      simpa using h
    have hsnd : (s.fst ≫ snd X A) ≫ q₁ = (s.snd ≫ snd X B) ≫ q₂ := by
      have h := congrArg (· ≫ snd X C) s.condition
      simpa using h
    let m2 : s.pt ⟶ Z := hpb.lift (s.fst ≫ snd X A) (s.snd ≫ snd X B) hsnd
    refine ⟨CartesianMonoidalCategory.lift (s.fst ≫ fst X A) m2, ?_, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [m2]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [m2, hfst]
    · intro m hm1 hm2
      apply CartesianMonoidalCategory.hom_ext
      · rw [← hm1]; simp
      · apply hpb.hom_ext
        · simpa [m2] using congrArg (· ≫ snd X A) hm1
        · simpa [m2] using congrArg (· ≫ snd X B) hm2
  have hpb_snd : ∀ {X A B : Over S} (u : A ⟶ B),
      IsPullback (X ◁ u) (snd X A) (snd X B) u := by
    intro X A B u
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (X ◁ u) (snd X A) (by simp)) fun s => ?_)
    refine ⟨CartesianMonoidalCategory.lift (s.fst ≫ fst X B) s.snd, ?_, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using s.condition.symm
    · simp
    · intro m hm1 hm2
      apply CartesianMonoidalCategory.hom_ext
      · rw [← hm1]; simp
      · simpa using hm2
  -- Open cover of `(X ⊗ E).left` from `GD.openCover`
  let coverTensor (X : Over S) : Scheme.OpenCover (X ⊗ E).left :=
    { I₀ := I
      X i := (X ⊗ (D.obj i).E).left
      f i := (X ◁ ιOver i).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ?_, fun i => ?_⟩
        · obtain ⟨i, u, hu⟩ := GD.openCover.exists_eq ((snd X E).left p)
          have hpb := (hpb_snd (X := X) (ιOver i)).map (Over.forget S)
          obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
            (f := (snd X E).left) (g := (ιOver i).left) p u hu.symm
          refine ⟨i, hpb.isoPullback.inv z, ?_⟩
          change (hpb.isoPullback.inv ≫ (Over.forget S).map (X ◁ ιOver i)) z = p
          rw [hpb.isoPullback_inv_fst]
          exact hz1
        · have hpb := (hpb_snd (X := X) (ιOver i)).map (Over.forget S)
          have : IsOpenImmersion (ιOver i).left := inferInstanceAs (IsOpenImmersion (GD.toGlueData.ι i))
          exact MorphismProperty.of_isPullback hpb.flip this }
  -- Equivariance of `quotientSliceDescentTransition D i j`
  have htrans_equiv (i j : I) :
      pullbackSMul (D.obj i).π (pullback.fst (f i) (f j)) (D.obj i).isTorsor.actOver ≫
          quotientSliceDescentTransition D i j =
        (G ◁ quotientSliceDescentTransition D i j) ≫
          pullbackSMul (D.obj j).π (pullback.fst (f j) (f i)) (D.obj j).isTorsor.actOver := by
    let d := D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j))
      (pullback.snd (f i) (f j)) rfl pullback.condition.symm
    let sw : pullback (D.obj j).π (pullback.snd (f i) (f j)) ⟶
        pullback (D.obj j).π (pullback.fst (f j) (f i)) :=
      pullback.map (D.obj j).π (pullback.snd (f i) (f j)) (D.obj j).π (pullback.fst (f j) (f i))
        (𝟙 _) (pullbackSymmetry (f i) (f j)).hom (𝟙 _) (by simp) (by simp)
    have hsw : pullbackSMul (D.obj j).π (pullback.snd (f i) (f j)) (D.obj j).isTorsor.actOver ≫ sw =
        (G ◁ sw) ≫ pullbackSMul (D.obj j).π (pullback.fst (f j) (f i)) (D.obj j).isTorsor.actOver := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc]
        dsimp only [pullbackSMul]
        rw [pullback.lift_fst, pullback.lift_fst, ← whiskerLeft_comp_assoc, pullback.lift_fst,
          Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc]
        dsimp only [pullbackSMul]
        rw [pullback.lift_snd_assoc, pullback.lift_snd, whiskerLeft_snd_assoc, pullback.lift_snd,
          Category.assoc]
    have hd : pullbackSMul (D.obj i).π (pullback.fst (f i) (f j)) (D.obj i).isTorsor.actOver ≫ d.u =
        (G ◁ d.u) ≫ pullbackSMul (D.obj j).π (pullback.snd (f i) (f j)) (D.obj j).isTorsor.actOver :=
      d.equivariant.smul_hom
    rw [quotientSliceDescentTransition_def]
    change _ ≫ d.u ≫ sw = (G ◁ (d.u ≫ sw)) ≫ _
    rw [← Category.assoc, hd, Category.assoc, hsw, whiskerLeft_comp_assoc]
  -- Compatibility of local actions on `coverTensor G`
  have hsmul_compat (i j : I) :
      pullback.fst ((coverTensor G).f i) ((coverTensor G).f j) ≫
          (γ[G, (D.obj i).E] ≫ ιOver i).left =
        pullback.snd ((coverTensor G).f i) ((coverTensor G).f j) ≫
          (γ[G, (D.obj j).E] ≫ ιOver j).left := by
    have hpb := (hpb_whiskerLeft (X := G) (hpb_V_over i j)).map (Over.forget S)
    have hover :
        (G ◁ pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) ≫
            γ[G, (D.obj i).E] ≫ ιOver i =
          (G ◁ (quotientSliceDescentTransition D i j ≫
              pullback.fst (D.obj j).π (pullback.fst (f j) (f i)))) ≫
            γ[G, (D.obj j).E] ≫ ιOver j := by
      have h1 : (G ◁ pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) ≫ γ[G, (D.obj i).E] =
          pullbackSMul (D.obj i).π (pullback.fst (f i) (f j)) (D.obj i).isTorsor.actOver ≫
            pullback.fst (D.obj i).π (pullback.fst (f i) (f j)) :=
        (pullback.lift_fst _ _ _).symm
      have h2 : (G ◁ pullback.fst (D.obj j).π (pullback.fst (f j) (f i))) ≫ γ[G, (D.obj j).E] =
          pullbackSMul (D.obj j).π (pullback.fst (f j) (f i)) (D.obj j).isTorsor.actOver ≫
            pullback.fst (D.obj j).π (pullback.fst (f j) (f i)) :=
        (pullback.lift_fst _ _ _).symm
      calc (G ◁ pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) ≫ γ[G, (D.obj i).E] ≫ ιOver i
          = ((G ◁ pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) ≫ γ[G, (D.obj i).E]) ≫
              ιOver i := (Category.assoc _ _ _).symm
        _ = pullbackSMul (D.obj i).π (pullback.fst (f i) (f j)) (D.obj i).isTorsor.actOver ≫
              pullback.fst (D.obj i).π (pullback.fst (f i) (f j)) ≫ ιOver i := by
              rw [h1, Category.assoc]
        _ = pullbackSMul (D.obj i).π (pullback.fst (f i) (f j)) (D.obj i).isTorsor.actOver ≫
              quotientSliceDescentTransition D i j ≫
              pullback.fst (D.obj j).π (pullback.fst (f j) (f i)) ≫ ιOver j := by
              rw [← hglueOver i j]
        _ = ((G ◁ quotientSliceDescentTransition D i j) ≫
              pullbackSMul (D.obj j).π (pullback.fst (f j) (f i)) (D.obj j).isTorsor.actOver) ≫
              pullback.fst (D.obj j).π (pullback.fst (f j) (f i)) ≫ ιOver j := by
              rw [← Category.assoc, htrans_equiv i j]
        _ = (G ◁ quotientSliceDescentTransition D i j) ≫
              ((G ◁ pullback.fst (D.obj j).π (pullback.fst (f j) (f i))) ≫ γ[G, (D.obj j).E]) ≫
              ιOver j := by
              rw [Category.assoc, ← Category.assoc (pullbackSMul _ _ _), ← h2]
        _ = (G ◁ (quotientSliceDescentTransition D i j ≫
              pullback.fst (D.obj j).π (pullback.fst (f j) (f i)))) ≫
              γ[G, (D.obj j).E] ≫ ιOver j := by
              rw [Category.assoc, whiskerLeft_comp_assoc]
    have h := congrArg (hpb.isoPullback.inv ≫ ·) (congrArg CommaMorphism.left hover)
    simp only [Over.comp_left] at h
    change hpb.isoPullback.inv ≫ (Over.forget S).map _ ≫ _ =
      hpb.isoPullback.inv ≫ (Over.forget S).map _ ≫ _ at h
    rw [hpb.isoPullback_inv_fst_assoc, hpb.isoPullback_inv_snd_assoc] at h
    exact h
  let smulLeft : (G ⊗ E).left ⟶ E.left :=
    (coverTensor G).glueMorphisms (fun i => (γ[G, (D.obj i).E] ≫ ιOver i).left) hsmul_compat
  have hsmulOverS : smulLeft ≫ E.hom = (G ⊗ E).hom := by
    refine (coverTensor G).hom_ext _ _ fun i => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact (γ[G, (D.obj i).E] ≫ ιOver i).w.trans (G ◁ ιOver i).w.symm
  let smul : G ⊗ E ⟶ E := Over.homMk smulLeft hsmulOverS
  have hsmul_fac (i : I) : (G ◁ ιOver i) ≫ smul = γ[G, (D.obj i).E] ≫ ιOver i := by
    apply Over.OverMorphism.ext
    exact (coverTensor G).ι_glueMorphisms _ hsmul_compat i
  -- Check `ModObj G E` axioms locally
  let actE : ModObj G E :=
    { smul := smul
      one_smul := by
        apply Over.OverMorphism.ext
        refine (coverTensor (𝟙_ (Over S))).hom_ext _ _ fun i => ?_
        change (((𝟙_ (Over S)) ◁ ιOver i) ≫ (η[G] ▷ E) ≫ smul).left =
          (((𝟙_ (Over S)) ◁ ιOver i) ≫ (λ_ E).hom).left
        congr 1
        have hnat : ((𝟙_ (Over S)) ◁ ιOver i) ≫ (η[G] ▷ E) =
            (η[G] ▷ (D.obj i).E) ≫ (G ◁ ιOver i) :=
          whisker_exchange η[G] (ιOver i)
        have h1 : (η[G] ▷ (D.obj i).E) ≫ γ[G, (D.obj i).E] = (λ_ (D.obj i).E).hom :=
          ModObj.one_smul (M := G) (X := (D.obj i).E)
        rw [← Category.assoc, hnat, Category.assoc, hsmul_fac i, ← Category.assoc, h1,
          leftUnitor_naturality]
      mul_smul := by
        apply Over.OverMorphism.ext
        refine (coverTensor (G ⊗ G)).hom_ext _ _ fun i => ?_
        change (((G ⊗ G) ◁ ιOver i) ≫ (μ[G] ▷ E) ≫ smul).left =
          (((G ⊗ G) ◁ ιOver i) ≫ (α_ G G E).hom ≫ (G ◁ smul) ≫ smul).left
        congr 1
        have h1 : ((G ⊗ G) ◁ ιOver i) ≫ (μ[G] ▷ E) = (μ[G] ▷ (D.obj i).E) ≫ (G ◁ ιOver i) :=
          whisker_exchange μ[G] (ιOver i)
        have h2 : ((G ⊗ G) ◁ ιOver i) ≫ (α_ G G E).hom =
            (α_ G G (D.obj i).E).hom ≫ (G ◁ (G ◁ ιOver i)) :=
          associator_naturality_right G G (ιOver i)
        have hmul : (μ[G] ▷ (D.obj i).E) ≫ γ[G, (D.obj i).E] =
            (α_ G G (D.obj i).E).hom ≫ (G ◁ γ[G, (D.obj i).E]) ≫ γ[G, (D.obj i).E] :=
          ModObj.mul_smul (M := G) (X := (D.obj i).E)
        rw [← Category.assoc, h1, Category.assoc, hsmul_fac i, ← Category.assoc,
          hmul, Category.assoc, Category.assoc, ← hsmul_fac i,
          ← whiskerLeft_comp_assoc, ← hsmul_fac i, whiskerLeft_comp_assoc,
          ← Category.assoc (α_ G G (D.obj i).E).hom, ← h2,
          Category.assoc] }
  have hactOver : γ[G, E] ≫ π = snd G E ≫ π := by
    apply Over.OverMorphism.ext
    refine (coverTensor G).hom_ext _ _ fun i => ?_
    change ((G ◁ ιOver i) ≫ smul ≫ π).left = ((G ◁ ιOver i) ≫ snd G E ≫ π).left
    congr 1
    rw [← Category.assoc, hsmul_fac i, Category.assoc, hιOver_π i, ← Category.assoc,
      (D.obj i).isTorsor.actOver, Category.assoc, ← hιOver_π i, whiskerLeft_snd_assoc]
  have hepsEquiv : IsModHom G eps := by
    refine ⟨Over.OverMorphism.ext ((coverTensor G).hom_ext _ _ fun i => ?_)⟩
    change ((G ◁ ιOver i) ≫ smul ≫ eps).left = ((G ◁ ιOver i) ≫ (G ◁ eps) ≫ γ[G, P]).left
    congr 1
    have hDeq : γ[G, (D.obj i).E] ≫ (D.obj i).eps = (G ◁ (D.obj i).eps) ≫ γ[G, P] :=
      (D.obj i).isEquivariant.smul_hom
    rw [← Category.assoc, hsmul_fac i, Category.assoc, hιOver_eps i,
      hDeq, ← hιOver_eps i, whiskerLeft_comp_assoc]
  -- Step 5: Check `IsFppfGTorsor π`
  let 𝒱T : Scheme.OpenCover T.left :=
    { I₀ := I
      X i := (U i).left
      f i := (f i).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hcov, hf⟩ }
  have hpull_iso_π (i : I) :
      pullback.snd π.left (f i).left = (hpb_chart_sch i).isoPullback.inv ≫ (D.obj i).π.left := by
    change pullback.snd πLeft (f i).left = _
    rw [(hpb_chart_sch i).isoPullback_inv_snd]
  have hFlat : Flat π.left := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) 𝒱T]
    intro i
    change Flat (pullback.snd π.left (f i).left)
    rw [hpull_iso_π i]
    have : Flat (D.obj i).π.left := (D.obj i).isTorsor.isFlat
    infer_instance
  have hSurj : Surjective π.left := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Surjective) 𝒱T]
    intro i
    change Surjective (pullback.snd π.left (f i).left)
    rw [hpull_iso_π i]
    have : Surjective (D.obj i).π.left := (D.obj i).isTorsor.isSurjective
    infer_instance
  have hLFP : LocallyOfFinitePresentation π.left := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation) 𝒱T]
    intro i
    change LocallyOfFinitePresentation (pullback.snd π.left (f i).left)
    rw [hpull_iso_π i]
    have : LocallyOfFinitePresentation (D.obj i).π.left :=
      (D.obj i).isTorsor.locallyOfFinitePresentation
    infer_instance
  -- `IsIso (fppfTorsorMap π hactOver)` via open cover `q i : E_i ×_{U_i} E_i ⟶ E ×_T E`
  have hι_π (i : I) : GD.toGlueData.ι i ≫ π.left = (D.obj i).π.left ≫ (f i).left := by
    change GD.toGlueData.ι i ≫ πLeft = (D.obj i).π.left ≫ (f i).left
    rw [hι_πLeft i]; rfl
  let qEE (i : I) : pullback (D.obj i).π.left (D.obj i).π.left ⟶ pullback π.left π.left :=
    pullback.map (D.obj i).π.left (D.obj i).π.left π.left π.left
      (GD.toGlueData.ι i) (GD.toGlueData.ι i) (f i).left (hι_π i).symm (hι_π i).symm
  have hpb_qEE (i : I) :
      IsPullback (qEE i) (pullback.fst (D.obj i).π.left (D.obj i).π.left ≫ (D.obj i).π.left)
        (pullback.fst π.left π.left ≫ π.left) (f i).left := by
    refine ⟨⟨by simp [qEE, hι_π i]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      have h1 : (s.fst ≫ pullback.fst π.left π.left) ≫ πLeft = s.snd ≫ (f i).left := by
        change (s.fst ≫ pullback.fst π.left π.left) ≫ π.left = s.snd ≫ (f i).left
        simpa [Category.assoc] using s.condition
      have h2 : (s.fst ≫ pullback.snd π.left π.left) ≫ πLeft = s.snd ≫ (f i).left := by
        change (s.fst ≫ pullback.snd π.left π.left) ≫ π.left = s.snd ≫ (f i).left
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        exact h1
      let a1 := (hpb_chart_sch i).lift (s.fst ≫ pullback.fst π.left π.left) s.snd h1
      let a2 := (hpb_chart_sch i).lift (s.fst ≫ pullback.snd π.left π.left) s.snd h2
      refine pullback.lift a1 a2 ?_
      rw [(hpb_chart_sch i).lift_snd, (hpb_chart_sch i).lift_snd]
    · intro s
      apply pullback.hom_ext
      · simp [qEE]
      · simp [qEE]
    · intro s
      simp
    · intro s m hm1 _
      apply pullback.hom_ext
      · rw [← cancel_mono (GD.toGlueData.ι i)]
        have h := congrArg (· ≫ pullback.fst π.left π.left) hm1
        simpa [qEE] using h
      · rw [← cancel_mono (GD.toGlueData.ι i)]
        have h := congrArg (· ≫ pullback.snd π.left π.left) hm1
        simpa [qEE] using h
  have (i : I) : IsOpenImmersion (qEE i) :=
    MorphismProperty.of_isPullback (hpb_qEE i).flip (hf i)
  let 𝒱EE : Scheme.OpenCover (pullback π.left π.left) :=
    { I₀ := I
      X i := pullback (D.obj i).π.left (D.obj i).π.left
      f i := qEE i
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ?_, fun i => inferInstance⟩
        obtain ⟨i, u, hu⟩ := hcov ((pullback.fst π.left π.left ≫ π.left) p)
        obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := pullback.fst π.left π.left ≫ π.left) (g := (f i).left) p u hu.symm
        refine ⟨i, (hpb_qEE i).isoPullback.inv z, ?_⟩
        change ((hpb_qEE i).isoPullback.inv ≫ qEE i) z = p
        rw [(hpb_qEE i).isoPullback_inv_fst]
        exact hz1 }
  have hpb_torsorMap (i : I) :
      IsPullback (G ◁ ιOver i).left (fppfTorsorMap (D.obj i).π (D.obj i).isTorsor.actOver)
        (fppfTorsorMap π hactOver) (qEE i) := by
    have hcomm : (G ◁ ιOver i).left ≫ fppfTorsorMap π hactOver =
        fppfTorsorMap (D.obj i).π (D.obj i).isTorsor.actOver ≫ qEE i := by
      apply pullback.hom_ext
      · dsimp only [fppfTorsorMap, qEE]
        rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc]
        exact congrArg CommaMorphism.left (hsmul_fac i)
      · dsimp only [fppfTorsorMap, qEE]
        rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
        exact congrArg CommaMorphism.left (whiskerLeft_snd G (ιOver i))
    have hpbG := (hpb_snd (X := G) (ιOver i)).map (Over.forget S)
    have hconeCond : ∀ (s : PullbackCone (fppfTorsorMap π hactOver) (qEE i)),
        s.fst ≫ (snd G E).left =
          (s.snd ≫ pullback.snd (D.obj i).π.left (D.obj i).π.left) ≫ GD.toGlueData.ι i := by
      intro s
      have h := congrArg (· ≫ pullback.snd π.left π.left) s.condition
      simpa [fppfTorsorMap, qEE] using h
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      exact hpbG.lift s.fst (s.snd ≫ pullback.snd _ _) (hconeCond s)
    · intro s
      exact hpbG.lift_fst _ _ _
    · intro s
      have hfst : hpbG.lift s.fst (s.snd ≫ pullback.snd _ _) (hconeCond s) ≫
          (G ◁ ιOver i).left = s.fst :=
        hpbG.lift_fst _ _ _
      rw [← cancel_mono (qEE i), Category.assoc, ← hcomm, ← Category.assoc, hfst, s.condition]
    · intro s m hm1 _
      have : IsOpenImmersion (G ◁ ιOver i).left := (coverTensor G).map_prop i
      have hfst : hpbG.lift s.fst (s.snd ≫ pullback.snd _ _) (hconeCond s) ≫
          (G ◁ ιOver i).left = s.fst :=
        hpbG.lift_fst _ _ _
      rw [← cancel_mono (G ◁ ιOver i).left, hm1]
      exact hfst.symm
  have hTorsorIso : IsIso (fppfTorsorMap π hactOver) := by
    change MorphismProperty.isomorphisms Scheme (fppfTorsorMap π hactOver)
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme) 𝒱EE]
    intro i
    change IsIso (pullback.snd (fppfTorsorMap π hactOver) (qEE i))
    have heq : pullback.snd (fppfTorsorMap π hactOver) (qEE i) =
        (hpb_torsorMap i).isoPullback.inv ≫
          fppfTorsorMap (D.obj i).π (D.obj i).isTorsor.actOver := by
      rw [(hpb_torsorMap i).isoPullback_inv_snd]
    rw [heq]
    have : IsIso (fppfTorsorMap (D.obj i).π (D.obj i).isTorsor.actOver) :=
      (D.obj i).isTorsor.isTorsorIso
    infer_instance
  let hTors : IsFppfGTorsor π :=
    { actOver := hactOver
      isFlat := hFlat
      isSurjective := hSurj
      locallyOfFinitePresentation := hLFP
      isTorsorIso := hTorsorIso }
  -- Assemble `x : QuotientStackObj G P T`
  let x : QuotientStackObj G P T :=
    { E := E
      π := π
      act := actE
      isTorsor := hTors
      eps := eps
      isEquivariant := hepsEquiv }
  -- Step 6: Local isomorphisms `e i : pullbackObj (f i) x ≅ D.obj i` and descent iso `a`
  have hk_equiv (i : I) :
      pullbackSMul π (f i) hTors.actOver ≫ (k i).hom = (G ◁ (k i).hom) ≫ γ[G, (D.obj i).E] := by
    rw [← cancel_mono (ιOver i), Category.assoc, hk_hom_ι i]
    dsimp only [pullbackSMul]
    rw [pullback.lift_fst, Category.assoc, ← hsmul_fac i, ← whiskerLeft_comp_assoc, hk_hom_ι i]
    rfl
  let eHom (i : I) : pullbackObj (f i) x ⟶ D.obj i :=
    { u := (k i).hom
      overT := hk_hom_π i
      isIso := inferInstance
      equivariant := ⟨hk_equiv i⟩
      commutes := by
        change (k i).hom ≫ (D.obj i).eps = pullback.fst π (f i) ≫ eps
        rw [← hιOver_eps i, ← Category.assoc, hk_hom_ι i] }
  let eInv (i : I) : D.obj i ⟶ pullbackObj (f i) x :=
    { u := (k i).inv
      overT := by
        change (k i).inv ≫ pullback.snd π (f i) = (D.obj i).π
        rw [← hk_hom_π i, Iso.inv_hom_id_assoc]
      isIso := inferInstance
      equivariant := by
        let : ModObj G (pullbackObj (f i) x).E := (pullbackObj (f i) x).act
        let : ModObj G (D.obj i).E := (D.obj i).act
        refine ⟨?_⟩
        rw [← cancel_mono (k i).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc]
        change γ[G, (D.obj i).E] = (G ◁ (k i).inv) ≫ pullbackSMul π (f i) hTors.actOver ≫ (k i).hom
        rw [hk_equiv i, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      commutes := by
        change (k i).inv ≫ pullback.fst π (f i) ≫ eps = (D.obj i).eps
        rw [← hk_hom_ι i, ← Category.assoc, Iso.inv_hom_id_assoc, hιOver_eps i] }
  let e (i : I) : pullbackObj (f i) x ≅ D.obj i :=
    { hom := eHom i
      inv := eInv i
      hom_inv_id := QuotientStackHom.ext (k i).hom_inv_id
      inv_hom_id := QuotientStackHom.ext (k i).inv_hom_id }
  -- Key transport property into `E`: `quotientSliceDescentTransport D g v h ≫ ιOver i₂ = g ≫ ιOver i₁`
  have htransport_ι : ∀ {Y : Over S} {i₁ i₂ : I} (g : Y ⟶ (D.obj i₁).E) (v : Y ⟶ U i₂)
      (h : (g ≫ (D.obj i₁).π) ≫ f i₁ = v ≫ f i₂),
      quotientSliceDescentTransport D g v h ≫ ιOver i₂ = g ≫ ιOver i₁ := by
    intro Y i₁ i₂ g v h
    let uv : Y ⟶ pullback (f i₁) (f i₂) := pullback.lift (g ≫ (D.obj i₁).π) v h
    let z : Y ⟶ pullback (D.obj i₁).π (pullback.fst (f i₁) (f i₂)) :=
      pullback.lift g uv (by simp [uv])
    have hz : z ≫ quotientSliceDescentTransition D i₁ i₂ ≫
        pullback.fst (D.obj i₂).π (pullback.fst (f i₂) (f i₁)) =
        quotientSliceDescentTransport D g v h := by
      rw [quotientSliceDescentTransition_fst, quotientSliceDescentTransport_comp]
      congr 1
      · simp [z]
      · simp [z, uv]
    calc quotientSliceDescentTransport D g v h ≫ ιOver i₂
        = (z ≫ quotientSliceDescentTransition D i₁ i₂ ≫
            pullback.fst (D.obj i₂).π (pullback.fst (f i₂) (f i₁))) ≫ ιOver i₂ := by rw [hz]
      _ = z ≫ quotientSliceDescentTransition D i₁ i₂ ≫
            pullback.fst (D.obj i₂).π (pullback.fst (f i₂) (f i₁)) ≫ ιOver i₂ := by
            simp only [Category.assoc]
      _ = z ≫ pullback.fst (D.obj i₁).π (pullback.fst (f i₁) (f i₂)) ≫ ιOver i₁ := by
            rw [hglueOver i₁ i₂]
      _ = g ≫ ιOver i₁ := by rw [← Category.assoc, pullback.lift_fst]
  -- Helper: projection of `((quotientSlice G P).toDescentData f).obj x`'s transition map
  have hmapComp'_hom_fst_fst : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G P).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app x).u ≫
          pullback.fst (pullback.snd π g₁) g₂ ≫ pullback.fst π g₁ =
        pullback.fst π g₃ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_inv_fst π g₁ g₂
  have hmapComp'_inv_fst : ∀ {B C : Over S} (g₁ : B ⟶ T) (g₂ : C ⟶ B) (g₃ : C ⟶ T)
      (hg : g₂ ≫ g₁ = g₃),
      (((quotientSlice G P).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app x).u ≫
          pullback.fst π g₃ =
        pullback.fst (pullback.snd π g₁) g₂ ≫ pullback.fst π g₁ := by
    rintro B C g₁ g₂ _ rfl
    exact pullbackLeftPullbackSndIso_hom_fst π g₁ g₂
  let a : ((quotientSlice G P).toDescentData f).obj x ≅ D :=
    Pseudofunctor.DescentData.isoMk e fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
      subst hf₂
      apply QuotientStackHom.ext
      apply pullback.hom_ext
      · rw [← cancel_mono (ιOver i₂)]
        -- LHS:
        have hlhs :
            ((((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
                D.hom (f₂ ≫ f i₂) f₁ f₂ hf₁ rfl).u ≫
              pullback.fst (D.obj i₂).π f₂) ≫ ιOver i₂ =
            pullback.fst (pullback.snd π (f i₁)) f₁ ≫ pullback.fst π (f i₁) := by
          let m : pullback (pullback.snd π (f i₁)) f₁ ⟶ pullback (D.obj i₁).π f₁ :=
            (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom).u
          have hm_fst : m ≫ pullback.fst (D.obj i₁).π f₁ =
              pullback.fst (pullback.snd π (f i₁)) f₁ ≫ (k i₁).hom :=
            pullback.lift_fst _ _ _
          have hm_snd : m ≫ pullback.snd (D.obj i₁).π f₁ =
              pullback.snd (pullback.snd π (f i₁)) f₁ :=
            (pullback.lift_snd _ _ _).trans (Category.comp_id _)
          have hm_eq : m = pullback.lift (pullback.fst (pullback.snd π (f i₁)) f₁ ≫ (k i₁).hom)
              (pullback.snd (pullback.snd π (f i₁)) f₁)
              (by rw [Category.assoc, hk_hom_π i₁, pullback.condition]) := by
            apply pullback.hom_ext
            · rw [hm_fst, pullback.lift_fst]
            · rw [hm_snd, pullback.lift_snd]
          change (m ≫ (D.hom (f₂ ≫ f i₂) f₁ f₂ hf₁ rfl).u ≫ pullback.fst (D.obj i₂).π f₂) ≫
              ιOver i₂ = _
          rw [hm_eq, quotientSliceDescentTransport_of_hom D f₁ f₂ hf₁
            (pullback.fst (pullback.snd π (f i₁)) f₁ ≫ (k i₁).hom)
            (pullback.snd (pullback.snd π (f i₁)) f₁)
            (by rw [Category.assoc, hk_hom_π i₁, pullback.condition]),
            htransport_ι, Category.assoc, hk_hom_ι i₁]
        -- RHS:
        have hrhs :
            (((((quotientSlice G P).toDescentData f).obj x).hom (f₂ ≫ f i₂) f₁ f₂ hf₁ rfl ≫
                ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u ≫
              pullback.fst (D.obj i₂).π f₂) ≫ ιOver i₂ =
            pullback.fst (pullback.snd π (f i₁)) f₁ ≫ pullback.fst π (f i₁) := by
          let t₁ : pullback (pullback.snd π (f i₁)) f₁ ⟶ pullback π (f₂ ≫ f i₂) :=
            (((quotientSlice G P).mapComp' (f i₁).op.toLoc f₁.op.toLoc (f₂ ≫ f i₂).op.toLoc
              (by rw [← hf₁]; rfl)).inv.toNatTrans.app x).u
          let t₂ : pullback π (f₂ ≫ f i₂) ⟶ pullback (pullback.snd π (f i₂)) f₂ :=
            (((quotientSlice G P).mapComp' (f i₂).op.toLoc f₂.op.toLoc (f₂ ≫ f i₂).op.toLoc
              rfl).hom.toNatTrans.app x).u
          have hm₂_fst : (((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u ≫
              pullback.fst (D.obj i₂).π f₂ =
              pullback.fst (pullback.snd π (f i₂)) f₂ ≫ (k i₂).hom :=
            pullback.lift_fst _ _ _
          change (((t₁ ≫ t₂) ≫ (((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u) ≫
              pullback.fst (D.obj i₂).π f₂) ≫ ιOver i₂ = _
          rw [Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u,
            hm₂_fst, Category.assoc, hk_hom_ι i₂,
            hmapComp'_hom_fst_fst (f i₂) f₂ (f₂ ≫ f i₂) rfl,
            hmapComp'_inv_fst (f i₁) f₁ (f₂ ≫ f i₂) hf₁]
        exact hlhs.trans hrhs.symm
      · have h1 := (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
            D.hom (f₂ ≫ f i₂) f₁ f₂ hf₁ rfl).overT
        have h2 := ((((quotientSlice G P).toDescentData f).obj x).hom (f₂ ≫ f i₂) f₁ f₂ hf₁ rfl ≫
            ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).overT
        exact h1.trans h2.symm
  refine ⟨x, a, Iso.refl GD.glued, fun i => ?_⟩
  change (k i).hom.left ≫ (GD.toGlueData.ι i ≫ 𝟙 GD.glued) = (pullback.fst π (f i)).left
  rw [Category.comp_id]
  exact congrArg CommaMorphism.left (hk_hom_ι i)

end HodgeAtoms.Stack
