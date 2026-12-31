module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If every point of `T` lifts to a represented chart pullback and each chart has an étale
presentation over every test scheme, then `t` is trivialized by an étale fppf cover of `T`. -/
@[blueprint "local_smallness_charts_etale_cover"]
theorem etale_trivializingCover_of_joint
    {X : StackInGroupoids.{u}} {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X)
    (hpointwise : ∀ (x : T), ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
      Points.map R.toBase y = schemePoint T x) :
    ∃ (J : Type u) (U : J → Scheme.{u}) (f : ∀ j, U j ⟶ T),
      (∀ j, Etale (f j)) ∧
      Sieve.ofArrows U f ∈ Scheme.fppfTopology T ∧
      ∀ (j : J), ∃ (i : I)
        (w : ((schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op (U j)⟩),
        Nonempty ((((liftStrongTrans t).app ⟨op (U j)⟩).toFunctor.obj
            (⟨⟨f j⟩⟩ :
              ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op (U j)))))) ≅
          ((liftStrongTrans (v i)).app ⟨op (U j)⟩).toFunctor.obj w) := by
  classical
  -- Evaluating a point of `h_T` at a point of its field spectrum recovers the point of `T`.
  have hFieldSub : ∀ {K : Scheme.{u}}, IsSpecOfField K → Subsingleton K ∧ Nonempty K := by
    intro K hK
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hK
    let _ := hK₀.toField
    let e : K ≅ Spec (CommRingCat.of K₀) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum K₀))⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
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
  have heval_scheme : ∀ t₀ : T, evalPt (schemePoint T t₀) = t₀ := by
    intro t₀
    dsimp only [evalPt, schemePoint]
    rw [Points.lift_mk]
    exact T.fromSpecResidueField_apply t₀ _
  -- Over the scheme of an étale presentation of a chart pullback, `t` is trivialized.
  have htriv : ∀ (i : I) (R' : SpaceRep (v i) t) (π : EtalePresentation R'.space),
      ∃ w : ((schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op π.U⟩,
        Nonempty ((((liftStrongTrans t).app ⟨op π.U⟩).toFunctor.obj
            (⟨⟨yoneda.preimage (π.a ≫ R'.toBase)⟩⟩ :
              ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op π.U))))) ≅
          ((liftStrongTrans (v i)).app ⟨op π.U⟩).toFunctor.obj w) := by
    intro i R' π
    set f : π.U ⟶ T := yoneda.preimage (π.a ≫ R'.toBase) with hf_def
    set sU : R'.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U) with hsU_def
    set c := R'.objOf sU with hc_def
    refine ⟨c.fst, ⟨?_⟩⟩
    have h2 : R'.toBase.app (op π.U) sU = f := by
      have hmapf : yoneda.map f = π.a ≫ R'.toBase := by
        rw [hf_def]
        exact yoneda.map_preimage _
      have happ := congrArg
        (fun φ : yoneda.obj π.U ⟶ yoneda.obj T => φ.app (op π.U) (𝟙 π.U)) hmapf
      simpa [hsU_def] using happ.symm
    have hsnd : c.snd = (⟨⟨f⟩⟩ :
        ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op π.U)))) := by
      apply ULift.ext
      apply Discrete.ext
      show c.snd.down.as = f
      have h1 := SpaceRep.toBase_app R' (op π.U) sU
      rw [← hc_def, h2] at h1
      exact h1.symm
    have isoT := c.iso.symm
    rw [hsnd] at isoT
    refine ⟨⟨isoT.hom⟩, ⟨isoT.inv⟩, ?_, ?_⟩
    · apply ULift.ext
      exact isoT.hom_inv_id
    · apply ULift.ext
      exact isoT.inv_hom_id
  -- For each point of `T`, choose an étale chart presentation hitting it and trivializing `t`.
  have key : ∀ x : T, ∃ (i : I) (U : Scheme.{u}) (f : U ⟶ T) (R' : SpaceRep (v i) t)
      (π : EtalePresentation R'.space),
      Etale f ∧ (∃ u : U, f u = x) ∧
      ∃ w : ((schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op U⟩,
        Nonempty ((((liftStrongTrans t).app ⟨op U⟩).toFunctor.obj
            (⟨⟨f⟩⟩ : ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op U))))) ≅
          ((liftStrongTrans (v i)).app ⟨op U⟩).toFunctor.obj w) := by
    intro x
    obtain ⟨i, R, y, hy⟩ := hpointwise x
    obtain ⟨R', π, hπ⟩ := (hv_etale i).2.2 T t
    set f : π.U ⟶ T := yoneda.preimage (π.a ≫ R'.toBase) with hf_def
    obtain ⟨pt₀, rfl⟩ := Points.exists_rep y
    -- Transport the point of `R.space` across the equivalence to a point of `R'.space`.
    set c := R.objOf pt₀.x with hc_def
    haveI : (R'.equiv (op pt₀.S)).IsEquivalence := R'.isEquivalence (op pt₀.S)
    set a' := (R'.equiv (op pt₀.S)).objPreimage c with ha'_def
    set s' : R'.space.obj (op pt₀.S) := a'.down.as with hs'_def
    set y' : Points R'.space := Points.mk ⟨pt₀.S, pt₀.isSpecOfField, s'⟩ with hy'_def
    have hbase : R'.toBase.app (op pt₀.S) s' = R.toBase.app (op pt₀.S) pt₀.x := by
      rw [SpaceRep.toBase_app, SpaceRep.toBase_app, ← hc_def]
      have hiso := (R'.equiv (op pt₀.S)).objObjPreimageIso c
      have hobj' : R'.objOf s' = (R'.equiv (op pt₀.S)).obj a' := rfl
      rw [hobj']
      exact Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom.snd
    have hy' : Points.map R'.toBase y' = schemePoint T x := by
      rw [hy'_def, Points.map_mk, hbase]
      rwa [Points.map_mk] at hy
    -- Lift the transported point through the étale atlas.
    obtain ⟨u, hu⟩ := etaleAtlas_points_surjective π.a π.isEtaleAtlas y'
    have hu' : Points.map π.a (schemePoint π.U u) = y' := hu
    have hfu : f u = x := by
      have hcomp : Points.map (π.a ≫ R'.toBase) (schemePoint π.U u) = schemePoint T x := by
        rw [pointsMap_comp, hu']
        exact hy'
      have hmapf : yoneda.map f = π.a ≫ R'.toBase := by
        rw [hf_def]
        exact yoneda.map_preimage _
      have hsp : schemePoint T (f u) = schemePoint T x := by
        rw [← schemePoint_map f u, hmapf]
        exact hcomp
      have hev := congrArg evalPt hsp
      rwa [heval_scheme, heval_scheme] at hev
    obtain ⟨w, hw⟩ := htriv i R' π
    exact ⟨i, π.U, f, R', π, hπ, ⟨u, hfu⟩, w, hw⟩
  choose i U f R' π hf_et hf_pt hf_triv using key
  refine ⟨↥T, U, f, hf_et, ?_, fun j => ?_⟩
  · -- The family is jointly surjective and étale, hence an fppf covering family.
    have hmem : Presieve.ofArrows U f ∈ Scheme.fppfPrecoverage T := by
      show Presieve.ofArrows U f ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun j => ?_⟩
      · obtain ⟨u, hu⟩ := hf_pt x
        exact ⟨x, u, hu⟩
      · haveI := hf_et j
        exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hmem
  · obtain ⟨w, hw⟩ := hf_triv j
    exact ⟨i j, w, hw⟩

end HodgeAtoms.Stack
