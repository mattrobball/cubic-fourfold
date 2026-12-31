module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A representable closed immersion of presheaves of sets on schemes identifies the source
point space homeomorphically with the range of its map on points. -/
@[blueprint "algspace_closed_immersion_points_homeomorph_image"]
theorem closedImmersionPoints_homeomorphRange
    {F G : SchemePresheaf.{u}} (f : F ⟶ G)
    (hf : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f) :
    ∃ e : Points F ≃ₜ Set.range (Points.map f),
      ∀ z, ((e z : Set.range (Points.map f)) : Points G) = Points.map f z := by
  classical
  -- Field-point subsingleton (same as in chart_rational_pullback_generic_map).
  have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun y₁ y₂ => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e y₁, ← Scheme.hom_inv_apply e y₂,
      Subsingleton.elim (e.hom y₁) (e.hom y₂)]
  have hRelTrans : ∀ {P : SchemePresheaf.{u}} {a b c : FieldPoint P},
      Points.Rel a b → Points.Rel b c → Points.Rel a c := by
    intro P a b c hab hbc
    obtain ⟨L1, hL1, i1, j1, e1⟩ := hab
    obtain ⟨L2, hL2, i2, j2, e2⟩ := hbc
    let pt1 : L1 := Classical.choice (hFieldSub hL1).2
    let pt2 : L2 := Classical.choice (hFieldSub hL2).2
    have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
    let Q := Limits.pullback j1 i2
    let t1 : Spec (Q.residueField z) ⟶ L1 := Q.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
    let s1 : Spec (Q.residueField z) ⟶ L2 := Q.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
    have hcomp : t1 ≫ j1 = s1 ≫ i2 := by
      simp [t1, s1, Category.assoc, Limits.pullback.condition]
    refine ⟨Spec (Q.residueField z), ⟨Q.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      t1 ≫ i1, s1 ≫ j2, ?_⟩
    calc P.map (t1 ≫ i1).op a.x
        = P.map t1.op (P.map i1.op a.x) := by simp [op_comp, Functor.map_comp]
      _ = P.map t1.op (P.map j1.op b.x) := by rw [e1]
      _ = P.map (t1 ≫ j1).op b.x := by simp [op_comp, Functor.map_comp]
      _ = P.map (s1 ≫ i2).op b.x := by rw [hcomp]
      _ = P.map s1.op (P.map i2.op b.x) := by simp [op_comp, Functor.map_comp]
      _ = P.map s1.op (P.map j2.op c.x) := by rw [e2]
      _ = P.map (s1 ≫ j2).op c.x := by simp [op_comp, Functor.map_comp]
  have hMkEq : ∀ {P : SchemePresheaf.{u}} {a b : FieldPoint P},
      (Points.mk a : Points P) = Points.mk b → Points.Rel a b := by
    intro P a b h
    have hEq : Equivalence (fun x y : FieldPoint P => Points.Rel x y) :=
      { refl := fun x => ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, rfl⟩
        symm := fun {x y} ⟨L, hL, i, j, e⟩ => ⟨L, hL, j, i, e.symm⟩
        trans := hRelTrans }
    exact hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h)
  -- Levelwise injectivity of f at every scheme.
  have hLevel : ∀ (T : Scheme.{u}) (x y : F.obj (op T)),
      f.app (op T) x = f.app (op T) y → x = y := by
    intro T x y hxy
    have hu1 : (yonedaEquiv.symm x : yoneda.obj T ⟶ F) ≫ f =
        (yonedaEquiv.symm y : yoneda.obj T ⟶ F) ≫ f := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, hxy]
    haveI : AlgebraicGeometry.IsClosedImmersion (hf.rep.snd (yonedaEquiv.symm x ≫ f)) :=
      hf.property_snd (yonedaEquiv.symm x ≫ f)
    haveI : CategoryTheory.Mono (hf.rep.snd (yonedaEquiv.symm x ≫ f)) :=
      SurjectiveOnStalks.mono_of_injective
        (hf.rep.snd (yonedaEquiv.symm x ≫ f)).isClosedEmbedding.isEmbedding.injective
    have hi1 : ((yonedaEquiv.symm x : yoneda.obj T ⟶ F) ≫ f) =
        yoneda.map (𝟙 T) ≫ (yonedaEquiv.symm x ≫ f) := by simp
    have hi2 : ((yonedaEquiv.symm y : yoneda.obj T ⟶ F) ≫ f) =
        yoneda.map (𝟙 T) ≫ (yonedaEquiv.symm x ≫ f) := by
      rw [← hu1]; simp
    let c1 : T ⟶ hf.rep.pullback (yonedaEquiv.symm x ≫ f) :=
      (hf.rep).lift (yonedaEquiv.symm x) (𝟙 T) hi1
    let c2 : T ⟶ hf.rep.pullback (yonedaEquiv.symm x ≫ f) :=
      (hf.rep).lift (yonedaEquiv.symm y) (𝟙 T) hi2
    have hc1 : c1 ≫ hf.rep.snd (yonedaEquiv.symm x ≫ f) = 𝟙 T :=
      (hf.rep).lift_snd (yonedaEquiv.symm x) (𝟙 T) hi1
    have hc2 : c2 ≫ hf.rep.snd (yonedaEquiv.symm x ≫ f) = 𝟙 T :=
      (hf.rep).lift_snd (yonedaEquiv.symm y) (𝟙 T) hi2
    have hf1 : yoneda.map c1 ≫ hf.rep.fst (yonedaEquiv.symm x ≫ f) =
        yonedaEquiv.symm x := (hf.rep).lift_fst (yonedaEquiv.symm x) (𝟙 T) hi1
    have hf2 : yoneda.map c2 ≫ hf.rep.fst (yonedaEquiv.symm x ≫ f) =
        yonedaEquiv.symm y := (hf.rep).lift_fst (yonedaEquiv.symm y) (𝟙 T) hi2
    have hc : c1 = c2 :=
      (CategoryTheory.cancel_mono (hf.rep.snd (yonedaEquiv.symm x ≫ f))).mp
        (hc1.trans hc2.symm)
    have hu : (yonedaEquiv.symm x : yoneda.obj T ⟶ F) = yonedaEquiv.symm y := by
      calc (yonedaEquiv.symm x : yoneda.obj T ⟶ F)
          = yoneda.map c1 ≫ hf.rep.fst (yonedaEquiv.symm x ≫ f) := hf1.symm
        _ = yoneda.map c2 ≫ hf.rep.fst (yonedaEquiv.symm x ≫ f) := by rw [hc]
        _ = yonedaEquiv.symm y := hf2
    have := congrArg yonedaEquiv hu
    simpa only [Equiv.apply_symm_apply] using this
  -- Injectivity on points.
  have hInj : Function.Injective (Points.map f) := by
    intro p q hpq
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    obtain ⟨b, rfl⟩ := Points.exists_rep q
    rw [Points.map_mk, Points.map_mk] at hpq
    have hRelG : Points.Rel
        ⟨a.S, a.isSpecOfField, f.app (op a.S) a.x⟩
        ⟨b.S, b.isSpecOfField, f.app (op b.S) b.x⟩ := hMkEq hpq
    obtain ⟨L, hL, i, j, hEqG⟩ := hRelG
    have hEqF : f.app (op L) (F.map i.op a.x) = f.app (op L) (F.map j.op b.x) := by
      have h1 := f.naturality_apply i.op a.x
      have h2 := f.naturality_apply j.op b.x
      rw [← h1, ← h2] at hEqG
      exact hEqG
    have hEq : F.map i.op a.x = F.map j.op b.x := hLevel L _ _ hEqF
    exact Points.sound ⟨L, hL, i, j, hEq⟩
  -- Continuity.
  have hCont : Continuous (Points.map f) := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have h : (Points.map f ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ f) (schemePoint U y) :=
      funext fun y => (pointsMap_comp u f (schemePoint U y)).symm
    rw [h]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ f) continuous_coinduced_rng)
  -- Preimage of range under a scheme map into G is the range of the base-changed closed immersion.
  have hPre : ∀ (V : Scheme.{u}) (v : yoneda.obj V ⟶ G),
      (fun y => Points.map v (schemePoint V y)) ⁻¹' Set.range (Points.map f) =
        Set.range (hf.rep.snd v) := by
    intro V v
    ext y
    constructor
    · rintro ⟨q, hq⟩
      revert hq
      refine Points.ind ?_ q
      intro a hq
      let xy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
      obtain ⟨L, hL, i, k, he⟩ := hMkEq
        (a := ⟨a.S, a.isSpecOfField, f.app (op a.S) a.x⟩)
        (b := ⟨Spec (V.residueField y),
          ⟨V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, v.app _ xy⟩)
        (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
      have hEq : f.app (op L) (F.map i.op a.x) = v.app (op L) ((yoneda.obj V).map k.op xy) := by
        calc f.app (op L) (F.map i.op a.x)
            = G.map i.op (f.app (op a.S) a.x) := f.naturality_apply i.op a.x
          _ = G.map k.op (v.app _ xy) := he
          _ = v.app (op L) ((yoneda.obj V).map k.op xy) :=
              (v.naturality_apply k.op xy).symm
      have hnat : (yonedaEquiv.symm (F.map i.op a.x) : yoneda.obj L ⟶ F) ≫ f =
          yoneda.map (k ≫ xy) ≫ v := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        simpa using hEq
      let ℓ : L ⟶ hf.rep.pullback v :=
        (hf.rep).lift (yonedaEquiv.symm (F.map i.op a.x)) (k ≫ xy) hnat
      let pL : L := Classical.choice (hFieldSub hL).2
      refine ⟨ℓ pL, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hf.rep.snd v),
        (hf.rep).lift_snd (yonedaEquiv.symm (F.map i.op a.x)) (k ≫ xy) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (k pL)
    · rintro ⟨z, rfl⟩
      refine ⟨Points.map (hf.rep.fst v) (schemePoint (hf.rep.pullback v) z), ?_⟩
      have hw : (hf.rep.fst v) ≫ f = yoneda.map (hf.rep.snd v) ≫ v := (hf.rep).w v
      rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
  -- Closed map.
  have hGen : ∀ (P : SchemePresheaf.{u}) (Z : Scheme.{u})
      (u : yoneda.obj Z ⟶ P), Continuous (fun z => Points.map u (schemePoint Z z)) := by
    intro P Z u
    exact continuous_iSup_rng (i := Z)
      (continuous_iSup_rng (i := u) continuous_coinduced_rng)
  have hClosed : IsClosedMap (Points.map f) := by
    intro C hC
    rw [Points.instTopologicalSpace, isClosed_iSup_iff]
    intro V
    rw [isClosed_iSup_iff]
    intro v
    rw [isClosed_coinduced]
    have hEq : (fun y => Points.map v (schemePoint V y)) ⁻¹' (Points.map f '' C) =
        (hf.rep.snd v) '' ((fun z => Points.map (hf.rep.fst v)
          (schemePoint (hf.rep.pullback v) z)) ⁻¹' C) := by
      ext y
      constructor
      · intro hy
        obtain ⟨p, hpC, hEqP⟩ := hy
        have hyR : y ∈ Set.range (hf.rep.snd v) := by
          rw [← hPre V v]
          exact ⟨p, hEqP⟩
        obtain ⟨z, hz⟩ := hyR
        refine ⟨z, ?_, hz⟩
        have hw : (hf.rep.fst v) ≫ f = yoneda.map (hf.rep.snd v) ≫ v := (hf.rep).w v
        have hComp : Points.map f (Points.map (hf.rep.fst v)
              (schemePoint (hf.rep.pullback v) z)) =
            Points.map v (schemePoint V y) := by
          calc Points.map f (Points.map (hf.rep.fst v)
                (schemePoint (hf.rep.pullback v) z))
              = Points.map ((hf.rep.fst v) ≫ f)
                  (schemePoint (hf.rep.pullback v) z) :=
                (pointsMap_comp (hf.rep.fst v) f _).symm
            _ = Points.map (yoneda.map (hf.rep.snd v) ≫ v)
                  (schemePoint (hf.rep.pullback v) z) := by rw [hw]
            _ = Points.map v (Points.map (yoneda.map (hf.rep.snd v))
                  (schemePoint (hf.rep.pullback v) z)) :=
                pointsMap_comp (yoneda.map (hf.rep.snd v)) v _
            _ = Points.map v (schemePoint V (hf.rep.snd v z)) := by
                rw [schemePoint_map]
            _ = Points.map v (schemePoint V y) := by rw [hz]
        have hEqZ : Points.map (hf.rep.fst v) (schemePoint (hf.rep.pullback v) z) = p :=
          hInj (hComp.trans hEqP.symm)
        simp only [Set.mem_preimage]
        rw [hEqZ]
        exact hpC
      · rintro ⟨z, hzC, hzEq⟩
        refine ⟨Points.map (hf.rep.fst v) (schemePoint (hf.rep.pullback v) z), hzC, ?_⟩
        have hw : (hf.rep.fst v) ≫ f = yoneda.map (hf.rep.snd v) ≫ v := (hf.rep).w v
        calc Points.map f (Points.map (hf.rep.fst v)
              (schemePoint (hf.rep.pullback v) z))
            = Points.map ((hf.rep.fst v) ≫ f)
                (schemePoint (hf.rep.pullback v) z) :=
              (pointsMap_comp (hf.rep.fst v) f _).symm
          _ = Points.map (yoneda.map (hf.rep.snd v) ≫ v)
                (schemePoint (hf.rep.pullback v) z) := by rw [hw]
          _ = Points.map v (Points.map (yoneda.map (hf.rep.snd v))
                (schemePoint (hf.rep.pullback v) z)) :=
              pointsMap_comp (yoneda.map (hf.rep.snd v)) v _
          _ = Points.map v (schemePoint V (hf.rep.snd v z)) := by
              rw [schemePoint_map]
          _ = Points.map v (schemePoint V y) := by rw [hzEq]
    rw [hEq]
    haveI : AlgebraicGeometry.IsClosedImmersion (hf.rep.snd v) := hf.property_snd v
    have hPreZ : IsClosed ((fun z => Points.map (hf.rep.fst v)
        (schemePoint (hf.rep.pullback v) z)) ⁻¹' C) :=
      IsClosed.preimage (hGen F (hf.rep.pullback v) (hf.rep.fst v)) hC
    exact (hf.rep.snd v).isClosedEmbedding.isClosedMap _ hPreZ
  have hEmb : Topology.IsClosedEmbedding (Points.map f) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hCont hInj hClosed
  exact ⟨hEmb.isEmbedding.toHomeomorph, fun _ => rfl⟩

end HodgeAtoms.Stack
