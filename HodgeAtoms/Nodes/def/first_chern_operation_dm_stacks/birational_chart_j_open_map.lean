module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import Mathlib.Topology.Homeomorph.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.point_map_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The point map of a representable open immersion is an open map: on every
scheme chart of the target its image is cut out by the pulled-back open
immersion of schemes. -/
@[blueprint "birational_chart_j_open_map"]
theorem birationalChart_j_openMap
    {Y V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s) :
    @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology V)
      (dmFiniteTypeProperStacks.pointsTopology Y) jPts := by
  have Hcomp : ∀ {A Z : StackInGroupoids.{u}} {S : Scheme.{u}}
      (t0 : StackInGroupoids.Hom (schemeStack S) A) (φ0 : StackInGroupoids.Hom A Z) (s : S),
      stackPointsMap φ0 (StackPoints.ofScheme t0 s) =
        StackPoints.ofScheme (t0.vcomp φ0) s := by
    intro A Z S t0 φ0 s
    obtain ⟨f, -, hf⟩ := points_map_continuous φ0
    have hf0 := hf S t0 s
    simp only [dmFiniteTypeProperStacks_pointOfScheme] at hf0
    have hfeq := IntegralSubstack.chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq
      φ0 f hf (StackPoints.ofScheme t0 s)
    exact hfeq.symm.trans hf0
  have Hj : ∀ v : StackPoints V, jPts v = stackPointsMap j v := by
    intro v
    exact IntegralSubstack.chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq
      j jPts hjPtsEq v
  have Hid : ∀ {S : Scheme.{u}} {Z : StackInGroupoids.{u}}
      (χ : StackInGroupoids.Hom (schemeStack S) Z) (s : S),
      stackPointsMap χ (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) s) =
        StackPoints.ofScheme χ s :=
    fun χ s => Hcomp _ χ s
  have hfibre : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y)
      (v : StackPoints V) (a : StackPoints (schemeStack T)),
      stackPointsMap j v = stackPointsMap t a →
      ∃ wF : StackPoints (twoFibreProductStack j t),
        stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t) wF = v ∧
        stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t) wF = a := by
    intro T t v a h
    induction v using Quot.ind with
    | _ vy =>
    induction a using Quot.ind with
    | _ aa =>
    rcases vy with ⟨S, hS, y⟩
    rcases aa with ⟨S₂, hS₂, a0⟩
    rw [stackPointsMap_mk, stackPointsMap_mk] at h
    have collapse : ∀ {a b : StackFieldPoint Y.toSchPseudofunctor},
        Relation.EqvGen (fun a b : StackFieldPoint Y.toSchPseudofunctor =>
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
            Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
              (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) a b →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
      intro a b hg
      induction hg with
      | rel a b hr => exact hr
      | refl a' => exact ⟨a'.S, a'.isSpecOfField, 𝟙 a'.S, 𝟙 a'.S, ⟨Iso.refl _⟩⟩
      | symm a' b' _ ih =>
          obtain ⟨L, hL, i, j', ⟨e⟩⟩ := ih
          exact ⟨L, hL, j', i, ⟨e.symm⟩⟩
      | trans a' b' c' _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
    obtain ⟨L, hL, i, j', ⟨e⟩⟩ := collapse (Quot.eqvGen_exact h)
    let yL := (V.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y
    let aL := ((schemeStack T).toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj a0
    have eφ : (j.app (.mk (op L))).toFunctor.obj yL ≅
        (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((j.app (.mk (op S))).toFunctor.obj y) :=
      (Cat.Hom.toNatIso (j.naturality i.op.toLoc)).app y
    have ep : (t.app (.mk (op L))).toFunctor.obj aL ≅
        (Y.toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj
          ((t.app (.mk (op S₂))).toFunctor.obj a0) :=
      (Cat.Hom.toNatIso (t.naturality j'.op.toLoc)).app a0
    let e' : (j.app (.mk (op L))).toFunctor.obj yL ≅
        (t.app (.mk (op L))).toFunctor.obj aL :=
      eφ ≪≫ e ≪≫ ep.symm
    refine ⟨Quot.mk _ (⟨L, hL, ⟨yL, aL, e'⟩⟩ :
      StackFieldPoint (twoFibreProductStack j t).toSchPseudofunctor), ?_, ?_⟩
    · have hw : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t)
          (Quot.mk _ (⟨L, hL, ⟨yL, aL, e'⟩⟩ :
            StackFieldPoint (twoFibreProductStack j t).toSchPseudofunctor)) =
          Quot.mk _ (⟨L, hL, yL⟩ : StackFieldPoint V.toSchPseudofunctor) :=
        stackPointsMap_mk (X := twoFibreProductStack j t) (Y := V) _ L hL ⟨yL, aL, e'⟩
      rw [hw]
      apply Quot.sound
      refine ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId (.mk (op L)))).app yL
    · have hw : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)
          (Quot.mk _ (⟨L, hL, ⟨yL, aL, e'⟩⟩ :
            StackFieldPoint (twoFibreProductStack j t).toSchPseudofunctor)) =
          Quot.mk _ (⟨L, hL, aL⟩ : StackFieldPoint (schemeStack T).toSchPseudofunctor) :=
        stackPointsMap_mk (X := twoFibreProductStack j t) (Y := schemeStack T) _ L hL ⟨yL, aL, e'⟩
      rw [hw]
      apply Quot.sound
      refine ⟨L, hL, 𝟙 L, j', ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso ((schemeStack T).toSchPseudofunctor.mapId (.mk (op L)))).app aL
  have hmain : @IsOpenMap (StackPoints V) (StackPoints Y) (StackPoints.instTopologicalSpace V)
      (StackPoints.instTopologicalSpace Y) (stackPointsMap j) := by
    intro W hW
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T t
    obtain ⟨U, ι, φ, hιopen, hφequiv, hsndiso, hfstiso⟩ :=
      representableOpenImmersion_pullback_representation t j hj
    obtain ⟨esnd⟩ := hsndiso
    obtain ⟨efstj⟩ := hfstiso
    set p : StackInGroupoids.Hom (schemeStack U) V :=
      φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t) with hpdef
    set aι : StackInGroupoids.Hom (schemeStack U) (schemeStack T) :=
      ofPresheafHom (yoneda.map ι) with haιdef
    have hcompSnd : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t) ∘
          stackPointsMap φ = stackPointsMap aι :=
      stackPointsMap_comp_of_iso φ _ aι esnd
    have hcompFstj : stackPointsMap t ∘ stackPointsMap aι = stackPointsMap (p.vcomp j) :=
      stackPointsMap_comp_of_iso aι t (p.vcomp j) efstj
    have Hpreι : ∀ x : U, StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) (ι.base x) =
        StackPoints.ofScheme aι x :=
      fun x => (StackPoints.ofScheme_precomp
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) ι x).symm
    have hset : StackPoints.ofScheme t ⁻¹' (stackPointsMap j '' W) =
        ι.base '' (StackPoints.ofScheme p ⁻¹' W) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨w, hwW, hw⟩
        set a0 : StackPoints (schemeStack T) :=
          StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) s with ha0def
        have ht_a0 : stackPointsMap t a0 = StackPoints.ofScheme t s :=
          Hcomp (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) t s
        have hjeq : stackPointsMap j w = stackPointsMap t a0 := by
          rw [hw, ht_a0]
        obtain ⟨wF, hfstW, hsndW⟩ := hfibre t w a0 hjeq
        obtain ⟨x, hx⟩ := stackPoints_ofScheme_surjective_of_isFiberwiseEquiv φ hφequiv wF
        refine ⟨x, ?_, ?_⟩
        · show StackPoints.ofScheme p x ∈ W
          have hpx : StackPoints.ofScheme p x = w := by
            have h1 : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t)
                (StackPoints.ofScheme φ x) = StackPoints.ofScheme p x :=
              Hcomp φ _ x
            rw [hx] at h1
            exact h1.symm.trans hfstW
          rw [hpx]
          exact hwW
        · have e1 : StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) (ι.base x) =
              StackPoints.ofScheme aι x := Hpreι x
          have e2 : StackPoints.ofScheme aι x =
              stackPointsMap aι (StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) :=
            (Hid aι x).symm
          have e3 : stackPointsMap aι (StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) =
              stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)
                (stackPointsMap φ (StackPoints.ofScheme
                  (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)) :=
            (congrFun hcompSnd _).symm
          have e4 : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)
                (stackPointsMap φ (StackPoints.ofScheme
                  (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)) =
              stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)
                (StackPoints.ofScheme φ x) :=
            congrArg (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) (Hid φ x)
          have e5 : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)
                (StackPoints.ofScheme φ x) =
              stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t) wF :=
            congrArg (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) hx
          have hιx : StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) (ι.base x) = a0 :=
            e1.trans (e2.trans (e3.trans (e4.trans (e5.trans hsndW))))
          exact (isHomeomorph_stackPointsOfScheme_id T).injective hιx
      · rintro ⟨x, hxW, hx⟩
        refine ⟨StackPoints.ofScheme p x, hxW, ?_⟩
        rw [← hx]
        have e1 : stackPointsMap j (StackPoints.ofScheme p x) =
            stackPointsMap (p.vcomp j) (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) := by
          rw [Hcomp p j x, Hid (p.vcomp j) x]
        have e2 : stackPointsMap (p.vcomp j) (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) =
            stackPointsMap t (stackPointsMap aι (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)) :=
          (congrFun hcompFstj _).symm
        have e3 : stackPointsMap t (stackPointsMap aι (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)) =
            stackPointsMap t (StackPoints.ofScheme aι x) :=
          congrArg (stackPointsMap t) (Hid aι x)
        have e4 : stackPointsMap t (StackPoints.ofScheme aι x) =
            StackPoints.ofScheme (aι.vcomp t) x := Hcomp aι t x
        have e5 : StackPoints.ofScheme (aι.vcomp t) x =
            StackPoints.ofScheme t (ι.base x) :=
          StackPoints.ofScheme_precomp t ι x
        exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
    haveI : IsOpenImmersion ι := hιopen
    have hopen : IsOpen (ι.base '' (StackPoints.ofScheme p ⁻¹' W)) :=
      ι.isOpenEmbedding.isOpenMap _ ((StackPoints.isOpen_iff_ofScheme.mp hW) U p)
    exact hset.symm ▸ hopen
  intro W hW
  have himg : jPts '' W = stackPointsMap j '' W := by
    congr 1
    funext v
    exact Hj v
  rw [himg]
  exact hmain W hW

end HodgeAtoms.Stack
