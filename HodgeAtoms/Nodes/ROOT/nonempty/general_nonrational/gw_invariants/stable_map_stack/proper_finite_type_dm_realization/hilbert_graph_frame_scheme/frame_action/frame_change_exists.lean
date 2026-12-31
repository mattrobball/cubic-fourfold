module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.classify_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_gl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.iso_conj

public section

universe v u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GeneralLinear
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1

/-- The matrix of the `T`-point `g` of the general linear group scheme: the pullback of the generic
matrix along `g`. -/
local notation3 "glMat[" R ", " r ", " g "]" =>
  fun (i j : ULift (Fin r)) =>
    ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
      (Over.Hom.left g ≫ eqToHom (groupScheme_X_left R r)).appTop)
        (genericMatrix R r (ULift.down i) (ULift.down j))

/-- A map `G ⊗ P ⟶ P` which on points satisfies the two laws of an action is a module structure. -/
theorem modObj_of_points {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G P : C}
    [MonObj G] (s : G ⊗ P ⟶ P) (h1 : ∀ (T : C) (p : T ⟶ P), lift (1 : T ⟶ G) p ≫ s = p)
    (h2 : ∀ (T : C) (g h : T ⟶ G) (p : T ⟶ P),
      lift (g * h) p ≫ s = lift g (lift h p ≫ s) ≫ s) :
    ∃ m : ModObj G P, m.smul = s := by
  refine ⟨{ smul := s, one_smul := ?_, mul_smul := ?_ }, rfl⟩
  · refine Eq.trans ?_ ((h1 (𝟙_ C ⊗ P) (snd _ _)).trans (leftUnitor_hom P).symm)
    refine congrArg (fun k => k ≫ s) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Hom.one_def]
      refine (whiskerRight_fst _ _).trans ?_
      exact congrArg (fun k => k ≫ η[G]) (toUnit_unique _ _)
    · rw [lift_snd]
      exact whiskerRight_snd _ _
  · refine Eq.trans ?_ ((h2 ((G ⊗ G) ⊗ P) (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)
      (snd _ _)).trans ?_)
    · refine congrArg (fun k => k ≫ s) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Hom.mul_def, ← comp_lift]
        refine (whiskerRight_fst _ _).trans ?_
        rw [lift_fst_snd, Category.comp_id]
      · rw [lift_snd]
        exact whiskerRight_snd _ _
    · refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (fun k => k ≫ s) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc]
        refine Eq.symm ((congrArg (fun k => (α_ G G P).hom ≫ k) (whiskerLeft_fst _ _)).trans ?_)
        exact associator_hom_fst _ _ _
      · rw [lift_snd, Category.assoc]
        refine Eq.symm ((congrArg (fun k => (α_ G G P).hom ≫ k) (whiskerLeft_snd _ _)).trans ?_)
        rw [← Category.assoc]
        refine congrArg (fun k => k ≫ s) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst, Category.assoc, associator_hom_snd_fst]
        · rw [lift_snd, Category.assoc, associator_hom_snd_snd]

/-- The points of the general linear group scheme give automorphisms of the free sheaf through
their matrices; the product of two points acts as the composite, the action is compatible with
pullback, and every automorphism comes from exactly one point. -/
theorem glFrame_exists (R : Type u) [CommRing R] (r : ℕ) :
    ∃ gl : ∀ T : Over (Spec (.of R)), (T ⟶ (groupScheme R r).X) →
        (SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅
          SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r))),
      (∀ T g, (gl T g).hom =
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom) ∧
      (∀ T, gl T 1 = Iso.refl _) ∧
      (∀ T g g', gl T (g * g') = gl T g' ≪≫ gl T g) ∧
      (∀ (T T' : Over (Spec (.of R))) (a : T' ⟶ T) (g : T ⟶ (groupScheme R r).X),
        (Scheme.Modules.pullback a.left).map (gl T g).hom ≫
            (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom =
          (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom ≫
            (gl T' (a ≫ g)).hom) ∧
      ∀ T, Function.Injective (gl T) := by
  obtain ⟨hmul, hnat, huniq⟩ := glPoint_freeMatrixHom_action R r
  have hone : ∀ T : Over (Spec (.of R)),
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left)
        glMat[R, r, (1 : T ⟶ (groupScheme R r).X)]).hom = 𝟙 _ := by
    intro T
    obtain ⟨e, he, hu⟩ := huniq T (Iso.refl _)
    have h2 := hmul T e e
    have h3 : e * e = e := by
      refine hu (e * e) (h2.trans ?_)
      exact (congrArg (fun k => k ≫ _) he).trans ((Category.id_comp _).trans he)
    have h4 : e = 1 := mul_eq_left.1 h3
    rw [← h4]
    exact he
  refine ⟨fun T g =>
    { hom := (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom
      inv := (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g⁻¹]).hom
      hom_inv_id := by
        exact (hmul T g⁻¹ g).symm.trans ((congrArg (fun k => (FiniteLocallyFreeSheaf.freeMatrixHom
          (X := T.left) glMat[R, r, k]).hom) (inv_mul_cancel g)).trans (hone T))
      inv_hom_id := by
        exact (hmul T g g⁻¹).symm.trans ((congrArg (fun k => (FiniteLocallyFreeSheaf.freeMatrixHom
          (X := T.left) glMat[R, r, k]).hom) (mul_inv_cancel g)).trans (hone T)) }, fun T g => rfl, fun T => Iso.ext (hone T),
    fun T g g' => Iso.ext (hmul T g g'), hnat, ?_⟩
  intro T g g' h
  obtain ⟨e, he, hu⟩ := huniq T (Iso.refl _)
  have key : ∀ k : T ⟶ (groupScheme R r).X, (FiniteLocallyFreeSheaf.freeMatrixHom
      (X := T.left) glMat[R, r, k]).hom = 𝟙 _ → k = 1 := by
    intro k hk
    exact (hu k hk).trans (hu 1 (hone T)).symm
  have h1 : g * g'⁻¹ = 1 := by
    refine key _ ((hmul T g g'⁻¹).trans ?_)
    refine (congrArg (fun k => _ ≫ k) (congrArg Iso.hom h)).trans ?_
    refine (hmul T g' g'⁻¹).symm.trans ?_
    exact (congrArg (fun k => (FiniteLocallyFreeSheaf.freeMatrixHom
      (X := T.left) glMat[R, r, k]).hom) (mul_inv_cancel g')).trans (hone T)
  exact mul_inv_eq_one.1 h1

variable {R : Type u} [CommRing R] {Y : Over (Spec (.of R))}
  {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}

/-- The general linear group acts on the framed moduli scheme by changing the frame. -/
theorem frameChangeTransformation_exists
    (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol) :
    Nonempty (FrameChangeTransformation Y H hH n d hd pol D) := by
  obtain ⟨gl, glmat, glone, glmul, glnat, -⟩ := glFrame_exists R (3 * d + n - 1)
  -- the classifying property of a point with a changed frame
  have uniq : ∀ (T : Over (Spec (.of R))) (g : T ⟶ (groupScheme R (3 * d + n - 1)).X)
      (p q q' : T ⟶ D.P),
      (∃ h : D.pullbackObj T q ⟶ D.pullbackObj T p,
        D.pullbackFrame T q ≪≫ markedTransport pol T _ _ h =
          (gl T g).symm ≪≫ D.pullbackFrame T p) →
      (∃ h : D.pullbackObj T q' ⟶ D.pullbackObj T p,
        D.pullbackFrame T q' ≪≫ markedTransport pol T _ _ h =
          (gl T g).symm ≪≫ D.pullbackFrame T p) → q = q' := by
    intro T g p q q' h h'
    exact (framedModuli_existsUnique D T (D.pullbackObj T p) (D.pullback_stable T p)
      (fun K _ _ s => D.pullback_degree T p K s) _).unique h h'
  -- the action map
  obtain ⟨σ, ⟨g0, hg0⟩, -⟩ := framedModuli_existsUnique D
    ((groupScheme R (3 * d + n - 1)).X ⊗ D.P) (D.pullbackObj _ (snd _ _)) (D.pullback_stable _ _)
    (fun K _ _ s => D.pullback_degree _ _ K s)
    ((gl _ (fst _ _)).symm ≪≫ D.pullbackFrame _ (snd _ _))
  have points' : ∀ (T : Over (Spec (.of R)))
      (b : T ⟶ (groupScheme R (3 * d + n - 1)).X ⊗ D.P),
      ∃ h : D.pullbackObj T (b ≫ σ) ⟶ D.pullbackObj T (b ≫ snd _ _),
        D.pullbackFrame T (b ≫ σ) ≪≫ markedTransport pol T _ _ h =
          (gl T (b ≫ fst _ _)).symm ≪≫ D.pullbackFrame T (b ≫ snd _ _) := by
    intro T b
    obtain ⟨q, hq, -, -⟩ := markedMapPullback_exists Y n
    obtain ⟨hb, hm, hf⟩ := hq b (D.pullbackObj _ (snd _ _))
    obtain ⟨g1, h1⟩ := framedModuli_classify_pullback D σ _ g0 b _ _ hb hm hf
    obtain ⟨g2, h2⟩ := framedModuli_classify_pullback D (snd _ _) _ (𝟙 _) b _ _ hb hm hf
    have e0 : (D.pullbackFrame _ σ).hom ≫ (markedTransport pol _ _ _ g0).hom =
        (gl _ (fst _ _)).inv ≫ (D.pullbackFrame _ (snd _ _)).hom := congrArg Iso.hom hg0
    have e1 : (D.pullbackFrame _ (snd (groupScheme R (3 * d + n - 1)).X D.P)).hom ≫
        (markedTransport pol _ _ _ (𝟙 _)).hom = (D.pullbackFrame _ (snd _ _)).hom := by
      rw [markedTransport_id]
      exact Category.comp_id _
    have h1' := h1.trans
      (congrArg (fun k => _ ≫ (Scheme.Modules.pullback b.left).map k ≫ _) e0)
    have h2' := h2.trans
      (congrArg (fun k => _ ≫ (Scheme.Modules.pullback b.left).map k ≫ _) e1)
    have h3' := h1'.trans (framePull_precomp b.left _ _ _ (gl _ (fst _ _)) (gl T (b ≫ fst _ _))
      (D.pullbackFrame _ (snd _ _)).hom _ (glnat _ _ b (fst _ _)))
    have h3 := h3'.trans (congrArg (fun k => _ ≫ k) h2'.symm)
    refine ⟨g1 ≫ Groupoid.inv g2, ?_⟩
    have h4 : markedTransport pol T _ _ g2 ≪≫ markedTransport pol T _ _ (Groupoid.inv g2) =
        Iso.refl _ := by
      rw [← markedTransport_comp, Groupoid.comp_inv, markedTransport_id]
    have h5 : D.pullbackFrame T (b ≫ σ) ≪≫ markedTransport pol T _ _ g1 =
        (gl T (b ≫ fst _ _)).symm ≪≫ D.pullbackFrame T (b ≫ snd _ _) ≪≫
          markedTransport pol T _ _ g2 := Iso.ext h3
    exact (congrArg (fun k => D.pullbackFrame T (b ≫ σ) ≪≫ k)
      (markedTransport_comp ..)).trans (iso_trans_cancel_right h5 h4)
  have points : ∀ (T : Over (Spec (.of R))) (g : T ⟶ (groupScheme R (3 * d + n - 1)).X)
      (p : T ⟶ D.P), ∃ h : D.pullbackObj T (lift g p ≫ σ) ⟶ D.pullbackObj T p,
        D.pullbackFrame T (lift g p ≫ σ) ≪≫ markedTransport pol T _ _ h =
          (gl T g).symm ≪≫ D.pullbackFrame T p := by
    intro T g p
    have h := points' T (lift g p)
    rwa [lift_fst, lift_snd] at h
  -- the two laws of an action
  have law1 : ∀ (T : Over (Spec (.of R))) (p : T ⟶ D.P),
      lift (1 : T ⟶ (groupScheme R (3 * d + n - 1)).X) p ≫ σ = p := by
    intro T p
    refine uniq T 1 p _ p (points T 1 p) ⟨𝟙 _, ?_⟩
    exact iso_trans_refl_comm _ (markedTransport_id ..) (glone T)
  have law2 : ∀ (T : Over (Spec (.of R))) (g h : T ⟶ (groupScheme R (3 * d + n - 1)).X)
      (p : T ⟶ D.P), lift (g * h) p ≫ σ = lift g (lift h p ≫ σ) ≫ σ := by
    intro T g h p
    obtain ⟨k1, hk1⟩ := points T h p
    obtain ⟨k2, hk2⟩ := points T g (lift h p ≫ σ)
    refine uniq T (g * h) p _ _ (points T (g * h) p) ⟨k2 ≫ k1, ?_⟩
    exact (congrArg (fun k => D.pullbackFrame T (lift g (lift h p ≫ σ) ≫ σ) ≪≫ k)
      (markedTransport_comp ..)).trans ((iso_frame_change_comp hk2 hk1).trans
        (congrArg (fun k => Iso.symm k ≪≫ D.pullbackFrame T p) (glmul T g h).symm))
  obtain ⟨m, hm⟩ := modObj_of_points σ law1 law2
  subst hm
  refine ⟨{ glAut := gl, glAut_matrix := glmat, isModObjAction := m, act_eq := ?_ }⟩
  intro T g a
  obtain ⟨h, hh⟩ := points T g a
  let iso : D.pullbackObj T (lift g a ≫ m.smul) ≅ D.pullbackObj T a :=
    ⟨h, Groupoid.inv h, Groupoid.comp_inv h, Groupoid.inv_comp h⟩
  have F := markedMapHom_cartesian h
  refine ⟨⟨iso, h.iso.inv.hom.curve.hom, rfl, F.1, F.2.1, F.2.2.1, F.2.2.2, ?_⟩⟩
  have e := frameComparison_eq_markedTransport (pol := pol) _ _ iso
    h.iso.inv.hom.curve.hom rfl F.1 F.2.1 F.2.2.1 F.2.2.2
  exact (congrArg (fun k => (D.pullbackFrame T (lift g a ≫ m.smul)).hom ≫ k) e).trans
    (congrArg Iso.hom hh)

end HodgeAtoms.Stack
