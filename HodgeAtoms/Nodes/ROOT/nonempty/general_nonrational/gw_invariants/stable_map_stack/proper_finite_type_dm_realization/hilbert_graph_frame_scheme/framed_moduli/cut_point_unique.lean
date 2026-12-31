module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_curve_maps.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} {D : Loci w s I n qB L q hq}
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  {Y : Over B} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w} {H : InvertibleSheaf Y.left}

/-- The curve of a stable map pulled back from the marked graph locus is cartesian over the
universal marked curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.stable_curve_cartesian"]
theorem FiberwiseStableTrivial.isPullback_curve {T : Scheme.{0}} {a : T ⟶ markedScheme D}
    (U : FiberwiseStableTrivial D Y r hr H a) :
    IsPullback (U.iso.hom ≫ pullback.fst (curveToMarked D) a) U.F.curve.toBase
      (curveToMarked D) a := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ U.iso rfl U.iso_toBase
  rw [Category.assoc, pullback.condition, ← Category.assoc, U.iso_toBase]

/-- A point of the rigidified locus, with a cartesian map from a marked curve to the universal
curve, is determined by the maps of the curve to the frame space and to the target. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique"]
theorem cut_point_unique {d : ℕ} (cut : HilbertGraphRigidifiedCut D Y r hr H d)
    (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
    {T C : Scheme.{0}} (πC : C ⟶ T) (σ : Fin n → (T ⟶ C))
    (hW : ∀ {Z : Scheme.{0}} (g g' : Z ⟶ W), g ≫ q = g' ≫ q → g ≫ r = g' ≫ r → g = g')
    (hHilb : ∀ (b b' : T ⟶ S) (γ γ' : C ⟶ I.subscheme), b ≫ s = b' ≫ s →
      IsPullback γ πC (πΓ(I, s, w)) b → IsPullback γ' πC (πΓ(I, s, w)) b' →
      γ ≫ I.subschemeι ≫ pullback.snd s w = γ' ≫ I.subschemeι ≫ pullback.snd s w → b = b')
    (a a' : T ⟶ cut.space) (hbase : a ≫ testBase D cut.toMarked = a' ≫ testBase D cut.toMarked)
    (t t' : C ⟶ U.F.curve.total) (h : IsPullback t πC U.F.curve.toBase a)
    (h' : IsPullback t' πC U.F.curve.toBase a')
    (hσ : ∀ i, σ i ≫ t = a ≫ U.F.curve.marking i)
    (hσ' : ∀ i, σ i ≫ t' = a' ≫ U.F.curve.marking i)
    (hp : t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D =
      t' ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)
    (hf : t ≫ U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) =
      t' ≫ U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked)) :
    a = a' ∧ t = t' := by
  let j : U.F.curve.total ⟶ markedCurve D := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked
  let g₁ : markedCurve D ⟶ pullback (πΓ(I, s, w)) D.unmarked.inclusion := pullback.fst _ _
  let g₂ : pullback (πΓ(I, s, w)) D.unmarked.inclusion ⟶ I.subscheme := pullback.fst _ _
  have sq₀ : IsPullback j U.F.curve.toBase (curveToMarked D) cut.toMarked := U.isPullback_curve
  have sq₁ : IsPullback g₁ (curveToMarked D)
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget :=
    IsPullback.of_hasPullback _ _
  have sq₂ : IsPullback g₂ (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
      (πΓ(I, s, w)) D.unmarked.inclusion := IsPullback.of_hasPullback _ _
  have sq : IsPullback ((j ≫ g₁) ≫ g₂) U.F.curve.toBase (πΓ(I, s, w))
      ((cut.toMarked ≫ D.marked.forget) ≫ D.unmarked.inclusion) :=
    (sq₀.paste_horiz sq₁).paste_horiz sq₂
  have hm : (cut.toMarked ≫ D.marked.forget) ≫ D.unmarked.inclusion =
      cut.toMarked ≫ markedToHilbert D.marked D.unmarked.inclusion := by
    rw [markedToHilbert_def]
    exact Category.assoc _ _ _
  have hbs : ((cut.toMarked ≫ D.marked.forget) ≫ D.unmarked.inclusion) ≫ s =
      testBase D cut.toMarked := by
    rw [hm, testBase_def]
    exact Category.assoc _ _ _
  -- the composites of the universal family with the two projections
  have hjq : ((j ≫ g₁) ≫ g₂) ≫ I.subschemeι ≫ pullback.snd s w ≫ q =
      U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D := by
    rw [projToP_eq]
    simp only [j, g₁, g₂, Category.assoc]
  have hjr : ((j ≫ g₁) ≫ g₂) ≫ I.subschemeι ≫ pullback.snd s w ≫ r =
      U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) := by
    rw [U.iso_map, marked_projToY_eq]
    simp only [j, g₁, g₂, Category.assoc]
  have hγ : (t ≫ (j ≫ g₁) ≫ g₂) ≫ I.subschemeι ≫ pullback.snd s w =
      (t' ≫ (j ≫ g₁) ≫ g₂) ≫ I.subschemeι ≫ pullback.snd s w := by
    apply hW
    · have h1 := congrArg (t ≫ ·) hjq
      have h2 := congrArg (t' ≫ ·) hjq
      simp only [Category.assoc] at h1 h2 hp ⊢
      rw [h1, h2, hp]
    · have h1 := congrArg (t ≫ ·) hjr
      have h2 := congrArg (t' ≫ ·) hjr
      simp only [Category.assoc] at h1 h2 hf ⊢
      rw [h1, h2, hf]
  have hb : a ≫ (cut.toMarked ≫ D.marked.forget) ≫ D.unmarked.inclusion =
      a' ≫ (cut.toMarked ≫ D.marked.forget) ≫ D.unmarked.inclusion := by
    refine hHilb _ _ _ _ ?_ (h.paste_horiz sq) (h'.paste_horiz sq) hγ
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hbs).trans (hbase.trans
      ((congrArg (a' ≫ ·) hbs).symm.trans (Category.assoc _ _ _).symm)))
  have hγ' : t ≫ (j ≫ g₁) ≫ g₂ = t' ≫ (j ≫ g₁) ≫ g₂ := by
    rw [← cancel_mono I.subschemeι]
    apply pullback.hom_ext
    · have h1 := (h.paste_horiz sq).w
      have h2 := (h'.paste_horiz sq).w
      exact (Category.assoc _ _ _).trans (h1.trans ((congrArg (πC ≫ ·) hb).trans
        (h2.symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans (hγ.trans (Category.assoc _ _ _).symm)
  have hmark : ∀ i, U.F.curve.marking i ≫ j = cut.toMarked ≫ D.marked.sectionAt i := by
    intro i
    rw [← pulledSection_fst D cut.toMarked i, ← U.iso_mark i]
    exact (Category.assoc _ _ _).symm
  have ha : a = a' := by
    have := cut.mono_toMarked
    rw [← cancel_mono cut.toMarked]
    refine markedScheme_hom_ext D _ _ ?_ fun i => ?_
    · rw [Category.assoc, Category.assoc, ← hm]
      exact hb
    · have key : ∀ (a₀ : T ⟶ cut.space) (t₀ : C ⟶ U.F.curve.total)
          (_ : σ i ≫ t₀ = a₀ ≫ U.F.curve.marking i),
          (a₀ ≫ cut.toMarked) ≫ D.marked.sectionAt i ≫ g₁ ≫ g₂ = σ i ≫ t₀ ≫ (j ≫ g₁) ≫ g₂ := by
        intro a₀ t₀ h₀
        have h1 := congrArg (fun z => a₀ ≫ z ≫ g₁ ≫ g₂) (hmark i)
        have h2 := congrArg (fun z => z ≫ j ≫ g₁ ≫ g₂) h₀
        simp only [Category.assoc] at h1 h2 ⊢
        exact h1.symm.trans h2.symm
      exact (key a t (hσ i)).trans ((congrArg (σ i ≫ ·) hγ').trans (key a' t' (hσ' i)).symm)
  refine ⟨ha, ?_⟩
  refine sq.hom_ext hγ' ?_
  rw [h.w, h'.w, ha]

end HodgeAtoms.HilbertGraph
