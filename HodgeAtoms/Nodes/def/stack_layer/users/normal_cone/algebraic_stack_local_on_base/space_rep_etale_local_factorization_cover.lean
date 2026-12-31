module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pointwise étale-local image condition on a family of scheme-stack maps gives fppf-local
factorizations of every scheme map into the target. -/
@[blueprint "space_rep_etale_local_factorization_cover"]
theorem space_rep_etale_local_factorization_cover
    {T : Scheme.{u}} {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    {S : Scheme.{u}}
    (x : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ (J : Type u) (V : J → Scheme.{u}) (p : ∀ j, V j ⟶ S),
      Sieve.ofArrows V p ∈ Scheme.fppfTopology S ∧
      ∀ j, ∃ (i : I) (w : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (V j)⟩),
        ((q i).app ⟨op (V j)⟩).toFunctor.obj w =
          ((schemeStack T).toSchPseudofunctor.map (p j).op.toLoc).toFunctor.obj
            x := by
  classical
  -- Step 1: Extract the underlying scheme morphism `g i : U i ⟶ T` of each `q i`.
  let g : ∀ i : I, U i ⟶ T := fun i =>
    (((q i).app ⟨op (U i)⟩).toFunctor.obj
      (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)).down.as
  have hq_apply : ∀ (i : I) {W : Scheme.{u}} (h : W ⟶ U i),
      ((q i).app ⟨op W⟩).toFunctor.obj
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨h⟩⟩) =
      (show (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨h ≫ g i⟩⟩) := by
    intro i W h
    have hnat := (Cat.Hom.toNatIso ((q i).naturality h.op.toLoc)).hom.app
      (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)
    have h1 : (((schemeStack (U i)).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)) =
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨h⟩⟩) :=
      ULift.ext (Discrete.ext (Category.comp_id h))
    have h2 : (((q i).app ⟨op W⟩).toFunctor.obj
        (((schemeStack (U i)).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩))) =
        (((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (((q i).app ⟨op (U i)⟩).toFunctor.obj
            (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩))) :=
      ULift.ext (Discrete.ext (Discrete.eq_of_hom hnat))
    rw [h1] at h2
    exact h2
  -- Helper: any `IsSpecOfField` scheme is a nonempty subsingleton.
  have hFieldSub : ∀ {K : Scheme.{u}}, IsSpecOfField K → Subsingleton K ∧ Nonempty K := by
    intro K hK
    obtain ⟨F, hF, ⟨e⟩⟩ := hK
    let _ := hF.toField
    let e : K ≅ Spec (CommRingCat.of F) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum F))⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  -- Helper: evaluation `Points (yoneda.obj T) → T`.
  let evalPt : Points (yoneda.obj T) → T :=
    Points.lift (fun a => (show a.S ⟶ T from a.x) (Classical.choice (hFieldSub a.isSpecOfField).2)) (by
      rintro a b ⟨L, hL, iL, jL, hEq⟩
      let l₀ : L := Classical.choice (hFieldSub hL).2
      let ax : a.S ⟶ T := a.x
      let bx : b.S ⟶ T := b.x
      have hcomp : iL ≫ ax = jL ≫ bx := hEq
      have h1 : ax (iL l₀) = bx (jL l₀) := by
        simpa [Scheme.Hom.comp_apply] using congrArg (fun φ : L ⟶ T => φ l₀) hcomp
      have ha : iL l₀ = Classical.choice (hFieldSub a.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub a.isSpecOfField).1 _ _
      have hb : jL l₀ = Classical.choice (hFieldSub b.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
      rw [← ha, ← hb]
      exact h1)
  have heval_scheme : ∀ t : T, evalPt (schemePoint T t) = t := by
    intro t
    dsimp only [evalPt, schemePoint]
    rw [Points.lift_mk]
    exact T.fromSpecResidueField_apply t _
  -- Step 2: For each `i`, choose an étale presentation of `R₀ : SpaceRep (q i) id`, yielding
  -- a surjective map `a_i : W_i ⟶ U i` whose composite `h_i = a_i ≫ g i : W_i ⟶ T` is étale.
  have hEtChart : ∀ i : I, ∃ (W : Scheme.{u}) (a : W ⟶ U i),
      Surjective a ∧ Etale (a ≫ g i) := by
    intro i
    obtain ⟨R₀, π₀, hπ₀⟩ := (hq_etale i).2.2 T (Pseudofunctor.StrongTrans.id _)
    let toU : R₀.space ⟶ yoneda.obj (U i) :=
      { app := fun b => TypeCat.ofHom fun r =>
          (((R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)).fst).down.as
        naturality := fun b b' φ => by
          ext r
          have hnat := ((R₀.naturality φ).hom.app
            (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)).fst
          exact Discrete.eq_of_hom hnat }
    have htoU_base : toU ≫ yoneda.map (g i) = R₀.toBase := by
      ext b r
      let c := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)
      have hiso : (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from
          ((q i).app ⟨b⟩).toFunctor.obj c.fst) = c.snd :=
        ULift.ext (Discrete.ext (Discrete.eq_of_hom c.iso.hom))
      have hfst := hq_apply i c.fst.down.as
      have hEq : (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨c.fst.down.as ≫ g i⟩⟩) =
          c.snd := hfst.symm.trans hiso
      exact congrArg (fun z => z.down.as) hEq
    have htoU_iso : IsIso toU := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro b
      rw [isIso_iff_bijective]
      constructor
      · intro r₁ r₂ hr
        let c₁ := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r₁⟩⟩)
        let c₂ := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r₂⟩⟩)
        have hfst_eq : c₁.fst = c₂.fst := ULift.ext (Discrete.ext hr)
        have hsnd_eq : c₁.snd = c₂.snd := by
          have h1 : c₁.snd = ((q i).app ⟨b⟩).toFunctor.obj c₁.fst :=
            (ULift.ext (Discrete.ext (Discrete.eq_of_hom c₁.iso.hom))).symm
          have h2 : c₂.snd = ((q i).app ⟨b⟩).toFunctor.obj c₂.fst :=
            (ULift.ext (Discrete.ext (Discrete.eq_of_hom c₂.iso.hom))).symm
          rw [h1, h2, hfst_eq]
        have hc_hom : c₁ ⟶ c₂ :=
          { fst := eqToHom hfst_eq
            snd := eqToHom hsnd_eq
            w := by cases ((q i).app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c₂.iso.hom; cases c₁.iso.hom ≫ eqToHom hsnd_eq; rfl }
        have := R₀.isEquivalence b
        exact Discrete.eq_of_hom ((R₀.equiv b).preimage hc_hom)
      · intro h
        let c : Limits.CategoricalPullback (((q i).app ⟨b⟩).toFunctor)
            (((Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor).app ⟨b⟩).toFunctor) :=
          { fst := show (schemeStack (U i)).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨h⟩⟩
            snd := show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨h ≫ g i⟩⟩
            iso := eqToIso (hq_apply i h) }
        have := R₀.isEquivalence b
        let r_obj := (R₀.equiv b).objPreimage c
        refine ⟨r_obj.down.as, ?_⟩
        have hα := ((R₀.equiv b).objObjPreimageIso c).hom.fst
        exact Discrete.eq_of_hom hα
    let a : π₀.U ⟶ U i := yoneda.preimage (π₀.a ≫ toU)
    have ha_yon : yoneda.map a = π₀.a ≫ toU := yoneda.map_preimage _
    have hpb : IsPullback (𝟙 (yoneda.obj π₀.U)) (yoneda.map a) π₀.a (inv toU) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      rw [Category.id_comp, ha_yon, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have ha_surj : Surjective a :=
      π₀.isEtaleAtlas.surjective.property (inv toU) (𝟙 _) a hpb
    have hcomp : a ≫ g i = yoneda.preimage (π₀.a ≫ R₀.toBase) := by
      apply yoneda.map_injective
      rw [Functor.map_comp, ha_yon, Category.assoc, htoU_base, yoneda.map_preimage]
    exact ⟨π₀.U, a, ha_surj, hcomp ▸ hπ₀⟩
  choose W a ha_surj ha_et using hEtChart
  -- Step 3: `{a i ≫ g i : W i ⟶ T}` is jointly surjective on `T`.
  have hjoint_W : ∀ t : T, ∃ (i : I) (w : W i), (a i ≫ g i) w = t := by
    intro t
    obtain ⟨i, R', y, hy⟩ := hq_joint t
    obtain ⟨pt, rfl⟩ := Points.exists_rep y
    let c := (R'.equiv (op pt.S)).obj (show ULift.{u + 1} (Discrete (R'.space.obj (op pt.S))) from ⟨⟨pt.x⟩⟩)
    let u : pt.S ⟶ U i := c.fst.down.as
    let rbase : pt.S ⟶ T := R'.toBase.app (op pt.S) pt.x
    have hu_eq : u ≫ g i = rbase := by
      have hiso : ((q i).app ⟨op pt.S⟩).toFunctor.obj c.fst = c.snd :=
        ULift.ext (Discrete.ext (Discrete.eq_of_hom c.iso.hom))
      have hfst := hq_apply i u
      exact congrArg (fun z => z.down.as) (hfst.symm.trans hiso)
    have hgt : g i (u (Classical.choice (hFieldSub pt.isSpecOfField).2)) = t := by
      have h1 := congrArg evalPt hy
      rw [heval_scheme, Points.map_mk] at h1
      dsimp only [evalPt] at h1
      rw [Points.lift_mk] at h1
      change rbase (Classical.choice (hFieldSub pt.isSpecOfField).2) = t at h1
      rw [← hu_eq, Scheme.Hom.comp_apply] at h1
      exact h1
    obtain ⟨w, hw⟩ := (ha_surj i).surj (u (Classical.choice (hFieldSub pt.isSpecOfField).2))
    refine ⟨i, w, ?_⟩
    rw [Scheme.Hom.comp_apply, hw, hgt]
  -- Step 4: Pull back `{a i ≫ g i : W i ⟶ T}` along `xHom : S ⟶ T`.
  let xHom : S ⟶ T := x.down.as
  let V : I → Scheme.{u} := fun i => Limits.pullback (a i ≫ g i) xHom
  let p : ∀ i : I, V i ⟶ S := fun i => Limits.pullback.snd (a i ≫ g i) xHom
  refine ⟨I, V, p, ?_, ?_⟩
  · have hp_et : ∀ i : I, Etale (p i) := fun i => by
      have : Etale (a i ≫ g i) := ha_et i
      exact inferInstance
    have hp_surj : ∀ s : S, ∃ (i : I) (v : V i), p i v = s := by
      intro s
      obtain ⟨i, w, hw⟩ := hjoint_W (xHom s)
      obtain ⟨v, -, hvs⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback w s hw
      exact ⟨i, v, hvs⟩
    have hcov : Presieve.ofArrows V p ∈ Scheme.fppfPrecoverage S := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨hp_surj, fun i => ?_⟩
      have : Etale (p i) := hp_et i
      exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hcov
  · intro i
    refine ⟨i, ⟨⟨Limits.pullback.fst (a i ≫ g i) xHom ≫ a i⟩⟩, ?_⟩
    rw [hq_apply i]
    apply ULift.ext
    apply Discrete.ext
    change (Limits.pullback.fst (a i ≫ g i) xHom ≫ a i) ≫ g i =
      Limits.pullback.snd (a i ≫ g i) xHom ≫ xHom
    rw [Category.assoc, Limits.pullback.condition]

end HodgeAtoms.Stack
