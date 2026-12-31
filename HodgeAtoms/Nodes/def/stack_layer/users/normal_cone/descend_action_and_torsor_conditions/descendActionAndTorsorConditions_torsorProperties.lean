module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- On a site `(C, J)`, let `R` be a covering sieve on `U`, let `A` be a sheaf of abelian groups,
and let `carrier` be a sheaf of sets on `C/U`. Suppose its restriction along every arrow in `R`
is identified with the underlying sheaf of a torsor under the restricted sheaf `A`. Suppose the
comparison isomorphisms between these local torsors over common refinements are equivariant and
compatible with the carrier identifications. Then every restriction-compatible unital associative
action of `A` on `carrier` making those identifications equivariant is free, locally transitive,
and locally nonempty. -/
@[blueprint "def.stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descended_action_torsor_properties"]
theorem descendActionAndTorsorConditions_torsorProperties
    (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (hR : R ∈ J U)
    (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (localTorsor i₁).sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (localTorsor i₂).sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : (localTorsor i₁).sheaf.obj.obj (op ((Over.map f₁).obj W))),
        (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
              (Multiplicative.ofAdd a) • p) =
          @HSMul.hSMul _ ((localTorsor i₂).sheaf.obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
            (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
              (Multiplicative.ofAdd a))
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier)) :

    ∀ act : ∀ W : Over U,
        (A.over U).obj.obj (op W) → carrier.obj.obj (op W) → carrier.obj.obj (op W),
      ((∀ {W W' : Over U} (g : W ⟶ W')
          (a : (A.over U).obj.obj (op W')) (p : carrier.obj.obj (op W')),
        carrier.obj.map g.op (act W' a p) =
          act W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p)) ∧
       (∀ (W : Over U) (p : carrier.obj.obj (op W)), act W 0 p = p) ∧
       (∀ (W : Over U) (a b : (A.over U).obj.obj (op W)) (p : carrier.obj.obj (op W)),
        act W (a + b) p = act W a (act W b p)) ∧
       (∀ (f : R.arrows.category) (W : Over f.obj.left)
          (a : (A.over f.obj.left).obj.obj (op W))
          (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
        (carrierIso f).hom.hom.app (op W) (act ((Over.map f.obj.hom).obj W) a p) =
          abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a) •
            (carrierIso f).hom.hom.app (op W) p)) →
      (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
          (p : carrier.obj.obj (op W)), act W a p = p → a = 0) ∧
      (∀ (W : Over U) (p q : carrier.obj.obj (op W)),
        ∃ S : Sieve W, S ∈ (J.over U) W ∧
          ∀ ⦃W' : Over U⦄ (g : W' ⟶ W), S g →
            ∃ a : (A.over U).obj.obj (op W'),
              act W' a (carrier.obj.map g.op p) = carrier.obj.map g.op q) ∧
      (∀ W : Over U,
        ∃ S : Sieve W, S ∈ (J.over U) W ∧
          ∀ ⦃W' : Over U⦄ (g : W' ⟶ W), S g →
            Nonempty (carrier.obj.obj (op W')))
:= by
  classical
  intro act hact
  obtain ⟨hmap, hzero, hadd, hequiv⟩ := hact
  have hCover : ∀ W : Over U,
      Sieve.ofObjects (fun x : R.arrows.category => Over.mk x.obj.hom) W ∈ (J.over U) W := by
    intro W
    rw [GrothendieckTopology.mem_over_iff]
    show Sieve.overEquiv W (Sieve.ofObjects (fun (x : R.arrows.category) => Over.mk x.obj.hom) W) ∈
      J W.left
    refine J.superset_covering ?_ (J.pullback_stable W.hom hR)
    rintro T g hg
    rw [Sieve.pullback_apply] at hg
    rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    refine ⟨⟨Over.mk (g ≫ W.hom), hg⟩, ⟨𝟙 T, ?_, ?_⟩⟩
    · exact 𝟙 _
    · simp
  have hFreeLoc : ∀ (f : R.arrows.category) (W : Over f.obj.left)
      (a : (A.over f.obj.left).obj.obj (op W))
      (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
      act ((Over.map f.obj.hom).obj W) a p = p → a = 0 := by
    intro f W a p hp
    have he := hequiv f W a p
    rw [hp] at he
    have h1 : abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
          (Multiplicative.ofAdd a) = 1 :=
      (localTorsor f).smul_left_injective _ (by simpa using he.symm)
    have h2 : Multiplicative.ofAdd a = 1 := by
      have h3 := congrArg (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)).symm h1
      simpa using h3
    have h4 : Multiplicative.ofAdd a = Multiplicative.ofAdd 0 :=
      h2.trans ofAdd_zero.symm
    have h5 := congrArg Multiplicative.toAdd h4
    simpa using h5
  have hTransLoc : ∀ (f : R.arrows.category) (W : Over f.obj.left)
      (p q : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
      ∃ a : (A.over f.obj.left).obj.obj (op W),
        act ((Over.map f.obj.hom).obj W) a p = q := by
    intro f W p q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)).obj.obj (op W))
      ((carrierIso f).hom.hom.app (op W) p) ((carrierIso f).hom.hom.app (op W) q)
    refine ⟨Multiplicative.toAdd ((abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)).symm g),
      ?_⟩
    have he := hequiv f W
      (Multiplicative.toAdd ((abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)).symm g)) p
    have harg : abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
          (Multiplicative.ofAdd (Multiplicative.toAdd
            ((abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)).symm g))) = g := by
      rw [ofAdd_toAdd]
      exact (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)).apply_symm_apply g
    rw [harg] at he
    rw [hg] at he
    have hbij : Function.Bijective ((carrierIso f).hom.hom.app (op W)) :=
      (isIso_iff_bijective _).mp (((NatTrans.isIso_iff_isIso_app _).mp
        ((ObjectProperty.isIso_hom_iff (carrierIso f).hom).mpr
          (Iso.isIso_hom (carrierIso f)))) (op W))
    exact hbij.injective he
  have hNeLoc : ∀ (f : R.arrows.category) (W : Over f.obj.left),
      Nonempty ((localTorsor f).sheaf.obj.obj (op W)) →
        Nonempty (((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)) := by
    intro f W h
    obtain ⟨s⟩ := h
    exact ⟨(carrierIso f).inv.hom.app (op W) s⟩
  refine ⟨?_, ?_, ?_⟩
  · intro W a p hp
    have hsep := Sheaf.isSeparated (A.over U)
    refine hsep W (Sieve.ofObjects (fun x : R.arrows.category => Over.mk x.obj.hom) W) (hCover W) a 0 ?_
    intro Y f hf
    rw [Sieve.mem_ofObjects_iff] at hf
    obtain ⟨x, ⟨h⟩⟩ := hf
    let e : Y ⟶ (Over.map x.obj.hom).obj (Over.mk h.left) :=
      Over.homMk (𝟙 Y.left) (by simpa using Over.w h)
    let e' : (Over.map x.obj.hom).obj (Over.mk h.left) ⟶ Y :=
      Over.homMk (𝟙 Y.left) (by simpa using (Over.w h).symm)
    have ecomp : e ≫ e' = 𝟙 Y := by
      ext
      simp [e, e']
    have key : act ((Over.map x.obj.hom).obj (Over.mk h.left))
        ((A.over U).obj.map (e' ≫ f).op a) (carrier.obj.map (e' ≫ f).op p) =
        carrier.obj.map (e' ≫ f).op p := by
      have hh := hmap (e' ≫ f) a p
      rw [hp] at hh
      exact hh.symm
    have hz := hFreeLoc x (Over.mk h.left) ((A.over U).obj.map (e' ≫ f).op a)
      (carrier.obj.map (e' ≫ f).op p) key
    have hz' : (A.over U).obj.map (e' ≫ f).op a = 0 := hz
    have hf' : f = e ≫ (e' ≫ f) := by
      rw [← Category.assoc, ecomp, Category.id_comp]
    have happ : (A.over U).obj.map (e ≫ (e' ≫ f)).op a = (A.over U).obj.map f.op a := by
      rw [← hf']
    calc (A.over U).obj.map f.op a
        = (A.over U).obj.map e.op (((A.over U).obj.map (e' ≫ f).op) a) := by
          rw [← happ, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      _ = 0 := by rw [hz', map_zero]
      _ = (A.over U).obj.map f.op 0 := by simp
  · intro W p q
    refine ⟨Sieve.ofObjects (fun x : R.arrows.category => Over.mk x.obj.hom) W, hCover W, ?_⟩
    intro Y f hf
    rw [Sieve.mem_ofObjects_iff] at hf
    obtain ⟨x, ⟨h⟩⟩ := hf
    let e : Y ⟶ (Over.map x.obj.hom).obj (Over.mk h.left) :=
      Over.homMk (𝟙 Y.left) (by simpa using Over.w h)
    let e' : (Over.map x.obj.hom).obj (Over.mk h.left) ⟶ Y :=
      Over.homMk (𝟙 Y.left) (by simpa using (Over.w h).symm)
    have ecomp : e ≫ e' = 𝟙 Y := by
      ext
      simp [e, e']
    obtain ⟨a'', ha''⟩ := hTransLoc x (Over.mk h.left)
      (carrier.obj.map (e' ≫ f).op p) (carrier.obj.map (e' ≫ f).op q)
    refine ⟨(A.over U).obj.map e.op a'', ?_⟩
    have hf2 : f = e ≫ (e' ≫ f) := by
      rw [← Category.assoc, ecomp, Category.id_comp]
    have hq : carrier.obj.map e.op (carrier.obj.map (e' ≫ f).op q) =
        carrier.obj.map f.op q := by
      calc carrier.obj.map e.op (carrier.obj.map (e' ≫ f).op q)
          = carrier.obj.map (e ≫ (e' ≫ f)).op q := by
            rw [show (e ≫ (e' ≫ f)).op = (e' ≫ f).op ≫ e.op from op_comp,
              Functor.map_comp, ConcreteCategory.comp_apply]
        _ = carrier.obj.map f.op q := by rw [← hf2]
    have hp' : carrier.obj.map e.op (carrier.obj.map (e' ≫ f).op p) =
        carrier.obj.map f.op p := by
      calc carrier.obj.map e.op (carrier.obj.map (e' ≫ f).op p)
          = carrier.obj.map (e ≫ (e' ≫ f)).op p := by
            rw [show (e ≫ (e' ≫ f)).op = (e' ≫ f).op ≫ e.op from op_comp,
              Functor.map_comp, ConcreteCategory.comp_apply]
        _ = carrier.obj.map f.op p := by rw [← hf2]
    have hh := hmap e a'' (carrier.obj.map (e' ≫ f).op p)
    rw [ha'', hq, hp'] at hh
    exact hh.symm
  · intro W
    refine ⟨Sieve.ofObjects
      (fun j : (x : R.arrows.category) × (T : C) ×
        {t : T ⟶ x.obj.left // Nonempty ((localTorsor x).sheaf.obj.obj (op (Over.mk t)))} =>
        Over.mk (j.2.2.1 ≫ j.1.obj.hom)) W, ?_, ?_⟩
    · rw [GrothendieckTopology.mem_over_iff]
      show Sieve.overEquiv W (Sieve.ofObjects
        (fun j : (x : R.arrows.category) × (T : C) ×
          {t : T ⟶ x.obj.left // Nonempty ((localTorsor x).sheaf.obj.obj (op (Over.mk t)))} =>
          Over.mk (j.2.2.1 ≫ j.1.obj.hom)) W) ∈ J W.left
      refine J.transitive (J.pullback_stable W.hom hR) _ ?_
      intro T t ht
      rw [Sieve.pullback_apply] at ht
      let x : R.arrows.category := ⟨Over.mk (t ≫ W.hom), ht⟩
      have hcov := (localTorsor x).coversTop (Over.mk (𝟙 T))
      have hsmall : Sieve.overEquiv (Over.mk (𝟙 T))
          (Sieve.ofObjects (fun Y : {Y : Over x.obj.left //
            Nonempty ((localTorsor x).sheaf.obj.obj (op Y))} => Y.val)
            (Over.mk (𝟙 T))) ∈ J T :=
        (J.mem_over_iff _).mp hcov
      refine J.superset_covering ?_ hsmall
      intro Z b hb
      rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hb
      obtain ⟨⟨YY, secYY⟩, ⟨m⟩⟩ := hb
      rw [Sieve.pullback_apply, Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
      exact ⟨⟨x, YY.left, YY.hom, secYY⟩,
        ⟨Over.homMk m.left (by
          have hw : m.left ≫ YY.hom = b := by simpa using Over.w m
          have hx : x.obj.hom = t ≫ W.hom := rfl
          calc m.left ≫ (YY.hom ≫ x.obj.hom)
              = (m.left ≫ YY.hom) ≫ x.obj.hom := (Category.assoc _ _ _).symm
            _ = b ≫ x.obj.hom := by rw [hw]
            _ = b ≫ (t ≫ W.hom) := by rw [hx]
            _ = (b ≫ t) ≫ W.hom := (Category.assoc _ _ _).symm)⟩⟩
    · intro Y f hf
      rw [Sieve.mem_ofObjects_iff] at hf
      obtain ⟨⟨x, T, t, sec⟩, ⟨h⟩⟩ := hf
      obtain ⟨s⟩ := sec
      let e : Y ⟶ (Over.map x.obj.hom).obj (Over.mk (h.left ≫ t)) :=
        Over.homMk (𝟙 Y.left) (by simpa [Category.assoc] using Over.w h)
      exact ⟨carrier.obj.map e.op ((carrierIso x).inv.hom.app (op (Over.mk (h.left ≫ t)))
        ((localTorsor x).sheaf.obj.map
          (Over.homMk (U := Over.mk (h.left ≫ t)) (V := Over.mk t) h.left rfl).op s))⟩

end HodgeAtoms.Stack
