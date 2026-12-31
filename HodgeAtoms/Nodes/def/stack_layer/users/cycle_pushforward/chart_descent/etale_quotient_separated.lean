module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Separatedness of an algebraic space quotient from a closed equivalence relation

Conrad, Lemma 4.1 (last sentence): if `Q` is an algebraic space over `S` presented by an étale
atlas `q : U ⟶ Q` with kernel pair `R = U ×_Q U` such that `(t, s) : R ⟶ U ×_S U` is a closed
immersion, then `Q` is separated over `S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If `q : U ⟶ Q` is an étale atlas of an algebraic space `Q` over `S` whose kernel pair
`s, t : R ⇉ U` is an étale equivalence relation with closed-immersion graph
`(t, s) : R ⟶ U ×_S U`, then the stack of `Q` over `S` is separated over `S`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_separated"]
theorem chartDescent_etaleQuotientSeparated {S : Scheme.{u}} (U R : Over S) (s t : R ⟶ U)
    (hRel : EtaleEquivRel s.left t.left)
    (hClosed : IsClosedImmersion (Limits.pullback.lift t.left s.left (t.w.trans s.w.symm) :
      R.left ⟶ Limits.pullback U.hom U.hom))
    (Q : Over (AlgSpace.ofScheme.obj S))
    (q : (Over.post AlgSpace.ofScheme).obj U ⟶ Q)
    (hqAtlas : EtaleAtlas q.left.hom)
    (hqPull : IsPullback (yoneda.map t.left) (yoneda.map s.left) q.left.hom q.left.hom) :
    dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace Q) := by
  let _ := hRel
  have hSep : IsSeparatedHom Q.hom.hom := by
    let q0 : Q.left.obj ⟶ yoneda.obj S := Q.hom.hom
    change MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal q0)
    let ι : pullback q0 q0 ⟶ Q.left.obj ⨯ Q.left.obj :=
      prod.lift (pullback.fst q0 q0) (pullback.snd q0 q0)
    have hι_mono : Mono ι := by
      refine ⟨fun {Z} f₁ f₂ h => ?_⟩
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ prod.fst) h
        simpa [ι, Category.assoc] using h1
      · have h2 := congrArg (· ≫ prod.snd) h
        simpa [ι, Category.assoc] using h2
    have hdiag_comm : 𝟙 Q.left.obj ≫ diag Q.left.obj = pullback.diagonal q0 ≫ ι := by
      apply prod.hom_ext
      · simp [ι]
      · simp [ι]
    have hpb_diag : IsPullback (𝟙 Q.left.obj) (pullback.diagonal q0) (diag Q.left.obj) ι := by
      refine IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk (𝟙 Q.left.obj) (pullback.diagonal q0) hdiag_comm)
          fun s => ?_)
      have hs : s.fst ≫ pullback.diagonal q0 = s.snd := by
        apply (cancel_mono ι).1
        rw [Category.assoc, ← hdiag_comm, Category.id_comp]
        exact s.condition
      exact ⟨s.fst, Category.comp_id s.fst, hs, fun hm _ => (Category.comp_id _).symm.trans hm⟩
    have hd := Q.left.property.diagonal_locallyQuasiFinite
    have hrep := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_diag hd.rep
    have hdesc : MorphismProperty.DescendsAlong @IsClosedImmersion.{u}
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      (fun (P : MorphismProperty Scheme.{u})
          [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
          [IsZariskiLocalAtTarget P] =>
        (inferInstance : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)))
        @IsClosedImmersion
    exact MorphismProperty.relative_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hrep (by
        intro V g
        let hr := hqAtlas.relativelyRepresentable
        let x := g ≫ pullback.fst q0 q0
        let y := g ≫ pullback.snd q0 q0
        let p₁ := hr.snd x
        let p₂ := hr.snd (yoneda.map p₁ ≫ y)
        have : Etale p₁ := hqAtlas.etale_snd x
        have : Surjective p₁ := hqAtlas.surjective_snd x
        have : Etale p₂ := hqAtlas.etale_snd (yoneda.map p₁ ≫ y)
        have : Surjective p₂ := hqAtlas.surjective_snd (yoneda.map p₁ ≫ y)
        refine ⟨_, p₂ ≫ p₁, ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, ?_⟩
        have hu : (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.fst q0 q0 =
            yoneda.map p₂ ≫ (yoneda.map (hr.fst' x) ≫ q.left.hom) := by
          simpa [x, Functor.relativelyRepresentable.map_fst', p₁] using
            (yoneda.map p₂ ≫= hr.w x).symm
        have hv : (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.snd q0 q0 =
            yoneda.map (hr.fst' (yoneda.map p₁ ≫ y)) ≫ q.left.hom := by
          simpa [y, Functor.relativelyRepresentable.map_fst', p₂] using
            (hr.w (yoneda.map p₁ ≫ y)).symm
        have hqOver : q.left.hom ≫ Q.hom.hom = yoneda.map U.hom := by
          exact congrArg (fun f => f.hom) (Over.w q)
        let u : hr.pullback (yoneda.map p₁ ≫ y) ⟶ U.left := p₂ ≫ hr.fst' x
        let v : hr.pullback (yoneda.map p₁ ≫ y) ⟶ U.left := hr.fst' (yoneda.map p₁ ≫ y)
        have hu' : (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.fst q0 q0 =
            yoneda.map u ≫ q.left.hom := by
          calc
            _ = yoneda.map p₂ ≫ (yoneda.map (hr.fst' x) ≫ q.left.hom) := hu
            _ = (yoneda.map p₂ ≫ yoneda.map (hr.fst' x)) ≫ q.left.hom :=
              (Category.assoc _ _ _).symm
            _ = yoneda.map u ≫ q.left.hom := by
              rw [← Functor.map_comp]
        have hv' : (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.snd q0 q0 =
            yoneda.map v ≫ q.left.hom := by
          simpa [v] using hv
        have huv_map : yoneda.map (u ≫ U.hom) = yoneda.map (v ≫ U.hom) := by
          calc
            yoneda.map (u ≫ U.hom) = yoneda.map u ≫ yoneda.map U.hom := by
              rw [Functor.map_comp]
            _ = (yoneda.map u ≫ q.left.hom) ≫ q0 := by
              rw [← hqOver]
              exact (Category.assoc _ _ _).symm
            _ = ((yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.fst q0 q0) ≫ q0 := by
              rw [hu']
            _ = ((yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.snd q0 q0) ≫ q0 := by
              calc
                _ = (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ (pullback.fst q0 q0 ≫ q0) :=
                  Category.assoc _ _ _
                _ = (yoneda.map (p₂ ≫ p₁) ≫ g) ≫ (pullback.snd q0 q0 ≫ q0) := by
                  rw [pullback.condition]
                _ = ((yoneda.map (p₂ ≫ p₁) ≫ g) ≫ pullback.snd q0 q0) ≫ q0 :=
                  (Category.assoc _ _ _).symm
            _ = (yoneda.map v ≫ q.left.hom) ≫ q0 := by rw [hv'.symm]
            _ = yoneda.map v ≫ (q.left.hom ≫ q0) := Category.assoc _ _ _
            _ = yoneda.map v ≫ yoneda.map U.hom := by
              exact congrArg (fun f => yoneda.map v ≫ f) hqOver
            _ = yoneda.map (v ≫ U.hom) := by rw [Functor.map_comp]
        have huv : u ≫ U.hom = v ≫ U.hom := Functor.map_injective yoneda huv_map
        let z : hr.pullback (yoneda.map p₁ ≫ y) ⟶ Limits.pullback U.hom U.hom :=
          pullback.lift u v huv
        let b : yoneda.obj (Limits.pullback U.hom U.hom) ⟶ pullback q0 q0 :=
          pullback.lift
            (yoneda.map (pullback.fst U.hom U.hom) ≫ q.left.hom)
            (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) (by
              calc
                (yoneda.map (pullback.fst U.hom U.hom) ≫ q.left.hom) ≫ q0 =
                    yoneda.map (pullback.fst U.hom U.hom) ≫ (q.left.hom ≫ q0) :=
                  Category.assoc _ _ _
                _ = yoneda.map (pullback.fst U.hom U.hom) ≫ yoneda.map U.hom := by
                  exact congrArg (fun f => yoneda.map (pullback.fst U.hom U.hom) ≫ f) hqOver
                _ = yoneda.map (pullback.fst U.hom U.hom ≫ U.hom) := by
                  rw [← Functor.map_comp]
                _ = yoneda.map (pullback.snd U.hom U.hom ≫ U.hom) := by
                  rw [pullback.condition]
                _ = yoneda.map (pullback.snd U.hom U.hom) ≫ yoneda.map U.hom := by
                  rw [Functor.map_comp]
                _ = (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) ≫ q0 := by
                  calc
                    _ = yoneda.map (pullback.snd U.hom U.hom) ≫ (q.left.hom ≫ q0) :=
                      congrArg (fun f => yoneda.map (pullback.snd U.hom U.hom) ≫ f) hqOver.symm
                    _ = (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) ≫ q0 :=
                      (Category.assoc _ _ _).symm)
        have hgFactor : yoneda.map (p₂ ≫ p₁) ≫ g = yoneda.map z ≫ b := by
          apply pullback.hom_ext
          · calc
              _ = yoneda.map u ≫ q.left.hom := hu'
              _ = yoneda.map (z ≫ pullback.fst U.hom U.hom) ≫ q.left.hom := by
                rw [pullback.lift_fst]
              _ = (yoneda.map z ≫ yoneda.map (pullback.fst U.hom U.hom)) ≫ q.left.hom := by
                rw [Functor.map_comp]
              _ = yoneda.map z ≫
                  (yoneda.map (pullback.fst U.hom U.hom) ≫ q.left.hom) :=
                Category.assoc _ _ _
              _ = yoneda.map z ≫ (b ≫ pullback.fst q0 q0) := by simp [b]
              _ = (yoneda.map z ≫ b) ≫ pullback.fst q0 q0 :=
                (Category.assoc _ _ _).symm
          · calc
              _ = yoneda.map v ≫ q.left.hom := hv'
              _ = yoneda.map (z ≫ pullback.snd U.hom U.hom) ≫ q.left.hom := by
                rw [pullback.lift_snd]
              _ = (yoneda.map z ≫ yoneda.map (pullback.snd U.hom U.hom)) ≫ q.left.hom := by
                rw [Functor.map_comp]
              _ = yoneda.map z ≫
                  (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) :=
                Category.assoc _ _ _
              _ = yoneda.map z ≫ (b ≫ pullback.snd q0 q0) := by simp [b]
              _ = (yoneda.map z ≫ b) ≫ pullback.snd q0 q0 :=
                (Category.assoc _ _ _).symm
        let j : R.left ⟶ Limits.pullback U.hom U.hom :=
          Limits.pullback.lift t.left s.left (t.w.trans s.w.symm)
        let J : yoneda.obj R.left ⟶ yoneda.obj (Limits.pullback U.hom U.hom) := yoneda.map j
        let r : yoneda.obj R.left ⟶ Q.left.obj := yoneda.map t.left ≫ q.left.hom
        have hJfst : J ≫ yoneda.map (pullback.fst U.hom U.hom) = yoneda.map t.left := by
          dsimp [J]
          rw [← Functor.map_comp]
          simp [j]
        have hJsnd : J ≫ yoneda.map (pullback.snd U.hom U.hom) = yoneda.map s.left := by
          dsimp [J]
          rw [← Functor.map_comp]
          simp [j]
        have hqtqs : yoneda.map t.left ≫ q.left.hom = yoneda.map s.left ≫ q.left.hom :=
          hqPull.w
        have hJcomm : J ≫ b = r ≫ pullback.diagonal q0 := by
          apply pullback.hom_ext
          · calc
              (J ≫ b) ≫ pullback.fst q0 q0 =
                  J ≫ (b ≫ pullback.fst q0 q0) := Category.assoc _ _ _
              _ = J ≫ (yoneda.map (pullback.fst U.hom U.hom) ≫ q.left.hom) := by simp [b]
              _ = (J ≫ yoneda.map (pullback.fst U.hom U.hom)) ≫ q.left.hom :=
                (Category.assoc _ _ _).symm
              _ = yoneda.map t.left ≫ q.left.hom := congrArg (fun f => f ≫ q.left.hom) hJfst
              _ = r ≫ pullback.diagonal q0 ≫ pullback.fst q0 q0 := by simp [r]
          · calc
              (J ≫ b) ≫ pullback.snd q0 q0 =
                  J ≫ (b ≫ pullback.snd q0 q0) := Category.assoc _ _ _
              _ = J ≫ (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) := by simp [b]
              _ = (J ≫ yoneda.map (pullback.snd U.hom U.hom)) ≫ q.left.hom :=
                (Category.assoc _ _ _).symm
              _ = yoneda.map s.left ≫ q.left.hom := congrArg (fun f => f ≫ q.left.hom) hJsnd
              _ = yoneda.map t.left ≫ q.left.hom := hqtqs.symm
              _ = r ≫ pullback.diagonal q0 ≫ pullback.snd q0 q0 := by simp [r]
        have hJ : IsPullback J r b (pullback.diagonal q0) := by
          refine IsPullback.of_isLimit
            (PullbackCone.isLimitAux' (PullbackCone.mk J r hJcomm) fun c => ?_)
          let c₁ := c.fst ≫ yoneda.map (pullback.fst U.hom U.hom)
          let c₂ := c.fst ≫ yoneda.map (pullback.snd U.hom U.hom)
          have hc₁ : c₁ ≫ q.left.hom = c.snd := by
            calc
              c₁ ≫ q.left.hom = c.fst ≫
                  (yoneda.map (pullback.fst U.hom U.hom) ≫ q.left.hom) := Category.assoc _ _ _
              _ = c.fst ≫ (b ≫ pullback.fst q0 q0) := by simp [b]
              _ = (c.fst ≫ b) ≫ pullback.fst q0 q0 := (Category.assoc _ _ _).symm
              _ = (c.snd ≫ pullback.diagonal q0) ≫ pullback.fst q0 q0 := by rw [c.condition]
              _ = c.snd := by simp
          have hc₂ : c₂ ≫ q.left.hom = c.snd := by
            calc
              c₂ ≫ q.left.hom = c.fst ≫
                  (yoneda.map (pullback.snd U.hom U.hom) ≫ q.left.hom) := Category.assoc _ _ _
              _ = c.fst ≫ (b ≫ pullback.snd q0 q0) := by simp [b]
              _ = (c.fst ≫ b) ≫ pullback.snd q0 q0 := (Category.assoc _ _ _).symm
              _ = (c.snd ≫ pullback.diagonal q0) ≫ pullback.snd q0 q0 := by rw [c.condition]
              _ = c.snd := by simp
          have hc₁₂ : c₁ ≫ q.left.hom = c₂ ≫ q.left.hom := hc₁.trans hc₂.symm
          let k := hqPull.lift c₁ c₂ hc₁₂
          have hUprod : IsPullback (yoneda.map (pullback.fst U.hom U.hom))
              (yoneda.map (pullback.snd U.hom U.hom)) (yoneda.map U.hom) (yoneda.map U.hom) :=
            (IsPullback.of_hasPullback U.hom U.hom).map yoneda
          have hkJ : k ≫ J = c.fst := by
            apply hUprod.hom_ext
            · calc
                k ≫ J ≫ yoneda.map (pullback.fst U.hom U.hom) = k ≫ yoneda.map t.left :=
                  congrArg (fun f => k ≫ f) hJfst
                _ = c₁ := hqPull.lift_fst c₁ c₂ hc₁₂
                _ = c.fst ≫ yoneda.map (pullback.fst U.hom U.hom) := rfl
            · calc
                k ≫ J ≫ yoneda.map (pullback.snd U.hom U.hom) = k ≫ yoneda.map s.left :=
                  congrArg (fun f => k ≫ f) hJsnd
                _ = c₂ := hqPull.lift_snd c₁ c₂ hc₁₂
                _ = c.fst ≫ yoneda.map (pullback.snd U.hom U.hom) := rfl
          have hkR : k ≫ r = c.snd := by
            calc
              k ≫ r = (k ≫ yoneda.map t.left) ≫ q.left.hom :=
                (Category.assoc _ _ _).symm
              _ = c₁ ≫ q.left.hom := by rw [hqPull.lift_fst]
              _ = c.snd := hc₁
          exact ⟨k, hkJ, hkR, by
            intro m hmJ hmR
            apply hqPull.hom_ext
            · have hm := congrArg (fun f => f ≫ yoneda.map (pullback.fst U.hom U.hom)) hmJ
              calc
                m ≫ yoneda.map t.left = m ≫ (J ≫ yoneda.map (pullback.fst U.hom U.hom)) :=
                  congrArg (fun f => m ≫ f) hJfst.symm
                _ = (m ≫ J) ≫ yoneda.map (pullback.fst U.hom U.hom) :=
                  (Category.assoc _ _ _).symm
                _ = c.fst ≫ yoneda.map (pullback.fst U.hom U.hom) := hm
                _ = c₁ := rfl
                _ = k ≫ yoneda.map t.left := (hqPull.lift_fst c₁ c₂ hc₁₂).symm
            · have hm := congrArg (fun f => f ≫ yoneda.map (pullback.snd U.hom U.hom)) hmJ
              calc
                m ≫ yoneda.map s.left = m ≫ (J ≫ yoneda.map (pullback.snd U.hom U.hom)) :=
                  congrArg (fun f => m ≫ f) hJsnd.symm
                _ = (m ≫ J) ≫ yoneda.map (pullback.snd U.hom U.hom) :=
                  (Category.assoc _ _ _).symm
                _ = c.fst ≫ yoneda.map (pullback.snd U.hom U.hom) := hm
                _ = c₂ := rfl
                _ = k ≫ yoneda.map s.left := (hqPull.lift_snd c₁ c₂ hc₁₂).symm⟩
        have hJz : IsClosedImmersion (pullback.snd j z) :=
          MorphismProperty.IsStableUnderBaseChange.of_isPullback
            (IsPullback.of_hasPullback j z) hClosed
        have hZpres : IsPullback (yoneda.map (pullback.fst j z))
            (yoneda.map (pullback.snd j z)) (yoneda.map j) (yoneda.map z) :=
          (IsPullback.of_hasPullback j z).map yoneda
        have hPasted := hZpres.paste_horiz hJ.flip
        let gV := yoneda.map (p₂ ≫ p₁) ≫ g
        have hPasted' : IsPullback (yoneda.map (pullback.fst j z) ≫ r)
            (yoneda.map (pullback.snd j z)) (pullback.diagonal q0) gV := by
          simpa only [← hgFactor] using hPasted
        have hRepPB := hrep.isPullback gV
        let hIso := hPasted'.isoIsPullback _ _ hRepPB
        let hIsoScheme := yoneda.preimageIso hIso
        have hClosedSnd : IsClosedImmersion (hrep.snd gV) := by
          have hIsoSnd' : hIso.hom ≫ yoneda.map (hrep.snd gV) = yoneda.map (pullback.snd j z) :=
            hPasted'.isoIsPullback_hom_snd _ _ hRepPB
          have hIsoSnd : hIsoScheme.hom ≫ hrep.snd gV = pullback.snd j z := by
            apply yoneda.map_injective
            simpa only [hIsoScheme, Functor.preimageIso_hom, Functor.map_preimage,
              Functor.map_comp] using hIsoSnd'
          have he : Arrow.mk (pullback.snd j z) ≅ Arrow.mk (hrep.snd gV) :=
            Arrow.isoMk hIsoScheme (Iso.refl _) hIsoSnd
          exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion he).1 hJz
        exact hClosedSnd)
  exact (algebraic_space_agreement_separated Q).mpr hSep

end HodgeAtoms.Stack
