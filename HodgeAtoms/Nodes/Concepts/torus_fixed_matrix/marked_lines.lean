module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_lines
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.labelled_flip.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.polarization_twist
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.free_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_fiber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Obj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A morphism of a family over its base, with a comparison isomorphism fixing a frame of the
direct image, induces the identity on the direct image. -/
theorem pushforward_action_eq_id_of_frame {C W : Scheme.{0}} (π : C ⟶ W) (D : C.Modules)
    (c : C ⟶ C) (h : c ≫ π = π) (θ : (Scheme.Modules.pullback c).obj D ⟶ D) {n : ℕ}
    (φ : SheafOfModules.free (R := W.ringCatSheaf) (Fin n) ≅ (Scheme.Modules.pushforward π).obj D)
    (hφ : ∀ i, θ.app ⊤ (c.pullbackSectionsLE D ⊤ ⊤ le_rfl
        ((Scheme.Modules.Hom.app (X := W) φ.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) (Fin n) (op ⊤) i))) =
      (Scheme.Modules.Hom.app (X := W) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) (Fin n) (op ⊤) i)) :
    (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app D ≫
          (Scheme.Modules.pushforward c).map θ) ≫
        (Scheme.Modules.pushforwardComp c π).hom.app D ≫
        (Scheme.Modules.pushforwardCongr h).hom.app D =
      𝟙 ((Scheme.Modules.pushforward π).obj D) := by
  let a : (Scheme.Modules.pushforward π).obj D ⟶ (Scheme.Modules.pushforward π).obj D :=
    (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app D ≫
          (Scheme.Modules.pushforward c).map θ) ≫
        (Scheme.Modules.pushforwardComp c π).hom.app D ≫
        (Scheme.Modules.pushforwardCongr h).hom.app D
  change a = 𝟙 _
  have key : φ.hom ≫ a = φ.hom := HilbertGraph.freeHom_ext_basis _ _ fun i => by
    refine Eq.trans ?_ ((HilbertGraph.frameAction_app c h θ ⊤ _ le_rfl).trans (hφ i))
    rfl
  exact (φ.inv_hom_id_assoc a).symm.trans ((congrArg (φ.inv ≫ ·) key).trans φ.inv_hom_id)

/-- The direct images of the polarizations of stable maps form a functorial system of locally
free sheaves on the total category of the postcomposition action which detects automorphisms. -/
theorem nonempty_loopLines (T : Grp (Over Base)) {Y : Scheme.{0}} (p : Y ⟶ Base)
    [ModObj T.X (Over.mk p)] (H : InvertibleSheaf Y)
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback (Over.mk p).hom s).Over (Spec (.of K)) := ⟨pullback.snd (Over.mk p).hom s⟩
      IsVeryAmple K (pullback (Over.mk p).hom s)
        ((InvertibleSheaf.pullback (pullback.fst (Over.mk p).hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData (Over.mk p) H hH n d hd)
    (hpol : ∀ (S : Over Base) (v : MarkedMapObject (Over.mk p).hom S.hom n),
      pol.sheaf S v = stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst _ _) H)
    (lin : CoherentLinearizationGeneral (G := T.X) p
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H).obj)
    (P : (markedMapSlicePseudofunctor (Over.mk p).hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over Base) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject (Over.mk p).hom U.hom n), P.prop ⟨op U⟩ X →
        P.prop ⟨op U⟩ ((markedMapPostcompAct
          (TargetPresheafAction.ofModObj T (Over.mk p)) n U g).obj X))
    (hst : ∀ (S : Over Base) (v : MarkedMapObject (Over.mk p).hom S.hom n), P.prop ⟨op S⟩ v →
      PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (S : Over Base) (v : MarkedMapObject (Over.mk p).hom S.hom n), P.prop ⟨op S⟩ v →
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let C_s := pullback v.of.obj.curve.toBase s
        let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
        letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback
          (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (X : FppfSliceStack Base) (hX : X.val = P.fullsubcategory)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hA : A.action = (restrictMarkedMapCoherentAction
      (TargetPresheafAction.ofModObj T (Over.mk p)) n P hP).action) :
    Nonempty (LoopLines A) := by
  obtain ⟨X, hX'⟩ := X
  dsimp only at hX A hA
  subst hX
  obtain ⟨act, hres⟩ := A
  dsimp only at hA
  subst hA
  let A₀ := TargetPresheafAction.ofModObj T (Over.mk p)
  let A := restrictMarkedMapCoherentAction A₀ n P hP
  change Nonempty (LoopLines (X := ⟨P.fullsubcategory, hX'⟩) A)
  let 𝒢 := yonedaGrp.obj T
  have hgr : ∀ x, IsGroupoid (A.action.obj x) := fun ⟨x⟩ => action_fiber_isGroupoid A hX'.1 x
  obtain ⟨flip, fb, fid, fcomp, finj⟩ := exists_labelledFlip A.action
  obtain ⟨τ, hτ⟩ := exists_polarizationTwist p H n lin
  let W (Q : A.action.Grothendieck) : Over Base := Q.base.base.unop
  let ξ (Q : A.action.Grothendieck) : MarkedMapObject (Over.mk p).hom (W Q).hom n := Q.fiber.obj
  have hξ (Q : A.action.Grothendieck) : P.prop ⟨op (W Q)⟩ (ξ Q) := Q.fiber.property
  let C (Q : A.action.Grothendieck) : PointedPrestableFamily (W Q).left n := (ξ Q).of.obj.curve
  let f (Q : A.action.Grothendieck) : familyOver (C Q) ⟶ Over.mk p :=
    Over.homMk ((ξ Q).of.obj.map ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, (ξ Q).of.obj.w]
      rfl)
  let h₀ {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : W Q' ⟶ W Q := m.base.base.unop
  let ℓ {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : W Q' ⟶ T.X := 𝒢.singleObjFiber m.base
  let κ {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : (C Q').total ⟶ (C Q).total :=
    markedLabelCurve T (Over.mk p) A₀ n P hP (flip m)
  have hcart {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') :
      IsPullback (κ m) (C Q').toBase (C Q).toBase (h₀ m).left ∧
        ∀ i, (C Q').marking i ≫ κ m = (h₀ m).left ≫ (C Q).marking i := by
    have := markedLabelCurve_cartesian T (Over.mk p) A₀ n P hP (flip m)
    rw [fb m] at this
    exact this
  let k {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : familyOver (C Q') ⟶ familyOver (C Q) :=
    Over.homMk (κ m) (by
      change κ m ≫ (C Q).toBase ≫ (W Q).hom = (C Q').toBase ≫ (W Q').hom
      rw [← Category.assoc, (hcart m).1.w, Category.assoc, Over.w])
  let v (Q : A.action.Grothendieck) : familyOver (C Q) ⟶ W Q := Over.homMk (C Q).toBase rfl
  let g {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : familyOver (C Q') ⟶ T.X := v Q' ≫ ℓ m
  have hkv {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : k m ≫ v Q = v Q' ≫ h₀ m :=
    Over.OverMorphism.ext (hcart m).1.w
  have hev {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') : g m • (k m ≫ f Q) = f Q' := by
    obtain ⟨t, ht, he⟩ := markedLabelCurve_evaluation T (Over.mk p) n P hP (flip m)
    have hl : 𝒢.singleObjFiber (flip m).base.unop = 𝒢.singleObjFiber m.base := by rw [fb m]; rfl
    have ht' : k m ≫ f Q = t := Over.OverMorphism.ext ht
    rw [ht']
    refine Over.OverMorphism.ext (Eq.trans ?_ he.symm)
    exact congrArg (fun q : W Q' ⟶ T.X => ((v Q' ≫ q) •
      (show familyOver (C Q') ⟶ Over.mk p from t)).left) hl.symm
  have hgcomp {Q Q' Q'' : A.action.Grothendieck} (m : Q ⟶ Q') (m' : Q' ⟶ Q'') :
      g m' * (k m' ≫ g m) = g (m ≫ m') := by
    have hl : ℓ (m ≫ m') = ℓ m' * (h₀ m' ≫ ℓ m) := 𝒢.singleObjFiber_comp m.base m'.base
    change (v Q'' ≫ ℓ m') * (k m' ≫ v Q' ≫ ℓ m) = v Q'' ≫ ℓ (m ≫ m')
    rw [hl, MonObj.comp_mul, ← Category.assoc, hkv, Category.assoc]
  have hκcomp {Q Q' Q'' : A.action.Grothendieck} (m : Q ⟶ Q') (m' : Q' ⟶ Q'') :
      κ m' ≫ κ m = κ (m ≫ m') := by
    change _ = markedLabelCurve T (Over.mk p) A₀ n P hP (flip (m ≫ m'))
    rw [fcomp m m', markedLabelCurve_comp]
  have hκid (Q : A.action.Grothendieck) : κ (𝟙 Q) = 𝟙 _ := by
    change markedLabelCurve T (Over.mk p) A₀ n P hP (flip (𝟙 Q)) = _
    rw [fid Q, markedLabelCurve_id]
  let D (Q : A.action.Grothendieck) : (C Q).total.Modules :=
    (stableMapPolarization (C Q) (f Q).left H).obj
  let θ {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') :
      (Scheme.Modules.pullback (κ m)).obj (D Q) ≅ D Q' :=
    τ (C Q) (C Q') (h₀ m) (k m) (hcart m).1 (hcart m).2 (g m) (f Q) (f Q') (hev m)
  let tr {Q Q' : A.action.Grothendieck} (m : Q ⟶ Q') (s : Γ(D Q, ⊤)) : Γ(D Q', ⊤) :=
    (θ m).hom.app ⊤ ((κ m).pullbackSectionsLE (D Q) ⊤ ⊤ le_rfl s)
  have htr {Q Q' Q'' : A.action.Grothendieck} (m : Q ⟶ Q') (m' : Q' ⟶ Q'') (s : Γ(D Q, ⊤)) :
      tr (m ≫ m') s = tr m' (tr m s) :=
    hτ (C Q) (C Q') (C Q'') (h₀ m) (k m) (hcart m).1 (hcart m).2 (g m) (f Q) (f Q') (hev m)
      (h₀ m') (k m') (hcart m').1 (hcart m').2 (g m') (f Q'') (hev m')
      (h₀ (m ≫ m')) (k (m ≫ m')) (hcart (m ≫ m')).1 (hcart (m ≫ m')).2 (g (m ≫ m'))
      (hev (m ≫ m')) rfl (Over.OverMorphism.ext (hκcomp m m')) (hgcomp m m') s
  have hsec {Z : Scheme.{0}} (M : Z.Modules) (q : Z ⟶ Z) (hq : q = 𝟙 Z) :
      Function.Injective (q.pullbackSectionsLE M ⊤ ⊤ le_rfl) := by
    subst hq
    exact Function.LeftInverse.injective (HilbertGraph.pullbackId_app_pullbackSectionsLE M)
  have hinj (Q : A.action.Grothendieck) : Function.Injective (tr (𝟙 Q)) := by
    have hi : IsIso (θ (𝟙 Q)).hom := (θ (𝟙 Q)).isIso_hom
    exact (ConcreteCategory.bijective_of_isIso ((θ (𝟙 Q)).hom.app ⊤)).1.comp
      (hsec (D Q) (κ (𝟙 Q)) (hκid Q))
  have htrid (Q : A.action.Grothendieck) (s : Γ(D Q, ⊤)) : tr (𝟙 Q) s = s := by
    refine hinj Q ?_
    rw [← htr]
    exact congrArg (fun m : Q ⟶ Q => tr m s) (Category.comp_id (𝟙 Q))
  refine ⟨{
    C := fun Q => (C Q).total
    π := fun Q => (C Q).toBase
    D := D
    c := κ
    sq := fun m => (hcart m).1.toCommSq
    θ := θ
    θ_id := htrid
    θ_comp := htr
    baseChange := ?_
    free_local := ?_
    rigid := ?_ }⟩
  · intro Q Q' m
    have hb := isIso_pushforwardBaseChange_of_pol pol (W Q) (ξ Q) (hst _ _ (hξ Q))
      (hdeg _ _ (hξ Q)) (W Q').left (h₀ m).left
    rw [hpol] at hb
    exact isIso_pushforwardBaseChange_app_of_isIso_source
      (CommSq.mk (pullback.condition (f := (C Q).toBase) (g := (h₀ m).left)))
      (hcart m).1.isoPullback.hom (hcart m).1.isoPullback_hom_snd (hcart m).1.isoPullback_hom_fst
      (hcart m).1.toCommSq (stableMapPolarization (C Q) (f Q).left H).obj hb
  · intro Q y
    obtain ⟨U, hy, ⟨φ⟩⟩ := exists_open_free_directImage pol (W Q) (ξ Q) (hst _ _ (hξ Q))
      (hdeg _ _ (hξ Q)) y
    rw [hpol] at φ
    exact ⟨U, 3 * d + n - 1, hy, ⟨(SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso
      Equiv.ulift.symm.toIso ≪≫ φ⟩⟩
  · intro Q r φ m hm h
    have hbase : κ m ≫ (C Q).toBase = (C Q).toBase := by
      rw [(hcart m).1.w]
      have : h₀ m = 𝟙 (W Q) := congrArg (fun q : Q.base ⟶ Q.base => q.base.unop) hm
      rw [this]
      exact Category.comp_id _
    have hc : κ m = 𝟙 _ :=
      framedModuli_eq_id_of_pushforward_action (Over.mk p) H hH n d hd (W Q)
        ⟨ξ Q, hst _ _ (hξ Q)⟩ (hdeg _ _ (hξ Q)) _ rfl (κ m) hbase (θ m).hom
        (pushforward_action_eq_id_of_frame (C Q).toBase (D Q) (κ m) hbase (θ m).hom φ h)
    apply finj
    refine markedLabelCurve_ext T (Over.mk p) A₀ n P hP _ _ ?_ (hc.trans (hκid Q).symm)
    rw [fb, fb, hm]
    rfl

end HodgeAtoms
