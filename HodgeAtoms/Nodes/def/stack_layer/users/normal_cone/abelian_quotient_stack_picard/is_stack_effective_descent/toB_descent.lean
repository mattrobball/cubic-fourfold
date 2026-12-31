module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# Descending the map to `B`

Given a descended torsor with local identifications to the torsors underlying a descent datum of quotient objects, the local maps to `B` glue to a global map, natural and equivariant and locally equal to the given maps.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The map to `B` for a descended torsor: given identifications to the torsors underlying a
descent datum that are equivariant for the given action on `P`, and comparison isomorphisms that
are the underlying torsor isomorphisms of the descent datum's transition isomorphisms, there is a
natural equivariant map to `B_S` locally equal to the given maps along the identifications. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.effective_descent.toB_descent"]
theorem abelianQuotientStack_essSurj_toBDescent
    {S : C} (R : Sieve S) (hR : R ∈ J S)
    (D : (abelianQuotientStack J A B d).DescentData
      (fun f : R.arrows.category => f.obj.hom))
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over S)).obj (A.over S)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj P.sheaf ≅ (D.obj f).torsor.sheaf)
    (carrierIso_equivariant :
      ∀ (f : R.arrows.category) (W : Over f.obj.left)
          (a : (A.over f.obj.left).obj.obj (op W))
          (p : (Torsor.pullback J A f.obj.hom P).sheaf.obj.obj (op W)),
        (carrierIso f).hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
              (Multiplicative.ofAdd a) • p) =
          abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
              (Multiplicative.ofAdd a) •
            (carrierIso f).hom.hom.app (op W) p)
    (comparison : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (D.obj i₁).torsor.sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (D.obj i₂).torsor.sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : ((D.obj i₁).torsor.sheaf).obj.obj (op ((Over.map f₁).obj W))),
      (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
            (Multiplicative.ofAdd a) • p) =
        @HSMul.hSMul _ (((D.obj i₂).torsor.sheaf).obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
            (Multiplicative.ofAdd a))
          ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).inv ≫
          (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
          ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).hom =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf))
    (comparison_eq_Dhom :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
          (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
          (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (comparison q f₁ f₂ hf₁ hf₂).hom =
          (D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom) :
    ∃ (toB : ∀ (W : Over S), P.sheaf.obj.obj (op W) → (B.over S).obj.obj (op W)),
    (∀ {W W' : Over S} (g : W' ⟶ W)
          (p : P.sheaf.obj.obj (op W)),
      (B.over S).obj.map g.op (toB W p) = toB W' (P.sheaf.obj.map g.op p)) ∧
    (∀ (W : Over S) (a : (A.over S).obj.obj (op W))
          (p : P.sheaf.obj.obj (op W)),
        toB W (abelianSheafToGrpSheafObjEquiv (A.over S) (op W) (Multiplicative.ofAdd a) • p) =
          ((J.overPullback AddCommGrpCat S).map d).hom.app (op W) a + toB W p) ∧
    (∀ (f : R.arrows.category) (W : Over f.obj.left)
          (p : ((J.overMapPullback (Type w) f.obj.hom).obj P.sheaf).obj.obj (op W)),
        toB ((Over.map f.obj.hom).obj W) p =
          (D.obj f).toB W ((carrierIso f).hom.hom.app (op W) p)) := by
  classical
  -- Port of TauCeti `CategoryTheory.Sheaf.torsorPseudofunctor.full_toDescentData`
  -- (Torsor/Stack.lean): the local maps glue, by the sheaf condition in `B_S`, since
  -- they agree on overlaps by `carrierIso_compatible` and `comparison_eq_Dhom`.
  -- The pullback covering sieve on `W : Over S` attached to `R`.
  have hCov : ∀ W : Over S, ((Sieve.overEquiv W).symm (R.pullback W.hom)) ∈ (J.over S) W := by
    intro W
    exact J.overEquiv_symm_mem_over W (R.pullback W.hom) (J.pullback_stable W.hom hR)
  have hMem : ∀ {W T : Over S} (k : T ⟶ W),
      ((Sieve.overEquiv W).symm (R.pullback W.hom)) k ↔ R.arrows T.hom := by
    intro W T k
    rw [Sieve.overEquiv_symm_iff]
    constructor
    · intro h
      have h' : R.arrows (k.left ≫ W.hom) := h
      rwa [Over.w k] at h'
    · intro h
      rw [← Over.w k] at h
      exact h
  -- The canonical isomorphism from the pullback of `Over.mk (𝟙 T.left)` along `T.hom` to `T`.
  let si : ∀ T : Over S, (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T :=
    fun T => Over.isoMk (Iso.refl _) rfl
  -- The map to `B` of a quotient object as a morphism of sheaves of sets.
  let toBMor : ∀ {U : C} (x : sliceQuotientObjects J A B d U),
      x.torsor.sheaf ⟶ (sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B.over U) :=
    fun {U} x => { hom :=
      { app := fun W => TypeCat.ofHom (x.toB W.unop)
        naturality := by
          intro X Y f
          ext p
          simp
          exact (x.toB_natural f.unop p).symm } }
  have toBMor_apply : ∀ {U : C} (x : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)), (toBMor x).hom.app (op W) p = x.toB W p :=
    fun x W p => rfl
  -- Pullbacks of the maps to `B` are compatible with the descent transitions.
  have hθ : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
      (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
      (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      (J.overMapPullback (Type w) f₁).map (toBMor (D.obj i₁)) =
        (D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom ≫
          (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂)) := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    ext W p
    show (D.obj i₁).toB ((Over.map f₁).obj W.unop) p =
      (D.obj i₂).toB ((Over.map f₂).obj W.unop)
        ((D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom.hom.app W p)
    exact ((D.hom q f₁ f₂ hf₁ hf₂).compatible W.unop p).symm
  -- The compatibility of the carrier identifications, rewritten with the local maps to `B`:
  -- postcomposing `carrierIso_compatible` with the map of `D.obj i₂` and cancelling the
  -- identification of `D.obj i₂`.
  have hmor : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
      (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
      (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂)) =
        (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom) ≫
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf) ≫
          (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
          (J.overMapPullback (Type w) f₂).map ((carrierIso i₂).hom ≫ toBMor (D.obj i₂)) := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    have hcompat := carrierIso_compatible q f₁ f₂ hf₁ hf₂
    calc (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂))
        = (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom) ≫
            ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).inv) ≫
              (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
              (comparison q f₁ f₂ hf₁ hf₂).hom ≫
              (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
              (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).hom)) ≫
            (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂)) := by
          simp [Category.assoc, ← Functor.map_comp]
    _ = (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom) ≫
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf) ≫
          (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂)) := by
          rw [hcompat]
    _ = (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom) ≫
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf) ≫
          (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
          (J.overMapPullback (Type w) f₂).map ((carrierIso i₂).hom ≫ toBMor (D.obj i₂)) := by
          simp [Category.assoc, ← Functor.map_comp]
  -- The pullback map on elements is the sheaf map at the pulled-back object.
  have PBmap : ∀ {V S : C} (g : V ⟶ S) {F G : Sheaf (J.over S) (Type w)} (φ : F ⟶ G)
      (W : Over V) (p : ((J.overMapPullback (Type w) g).obj F).obj.obj (op W)),
      (((J.overMapPullback (Type w) g).map φ).hom.app (op W) p) =
        φ.hom.app (op ((Over.map g).obj W)) p := by
    intro V S g F G φ W p
    rfl
  -- The local values via two indices of an overlap agree: this is the `hmor` identity
  -- transported along the descent isomorphism, whose underlying map is `comparison`.
  have hgen : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
      (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
      (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) (W : Over Y)
      (p : P.sheaf.obj.obj (op ((Over.map i₁.obj.hom).obj ((Over.map f₁).obj W)))),
      (D.obj i₁).toB ((Over.map f₁).obj W)
          ((carrierIso i₁).hom.hom.app (op ((Over.map f₁).obj W)) p) =
        (D.obj i₂).toB ((Over.map f₂).obj W)
          ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
            (P.sheaf.obj.map
              ((Over.mapComp f₂ i₂.obj.hom).inv.app W ≫
                (Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                  (hf₁.trans hf₂.symm)).inv.app W ≫
                (Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)) := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂ W p
    have happ := congrArg (fun φ => φ.hom.app (op W) p) (hmor q f₁ f₂ hf₁ hf₂)
    have happ2 : (D.obj i₂).toB ((Over.map f₂).obj W)
          ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
            ((carrierIso i₁).hom.hom.app (op ((Over.map f₁).obj W)) p)) =
        (D.obj i₂).toB ((Over.map f₂).obj W)
          ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
            (P.sheaf.obj.map
              ((Over.mapComp f₂ i₂.obj.hom).inv.app W ≫
                (Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                  (hf₁.trans hf₂.symm)).inv.app W ≫
                (Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)) := by
      have step1 : ((J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (toBMor (D.obj i₂))).hom.app (op W) p =
          (D.obj i₂).toB ((Over.map f₂).obj W)
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
              ((carrierIso i₁).hom.hom.app (op ((Over.map f₁).obj W)) p)) := rfl
      have step2 : ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom ≫
              ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf) ≫
              (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
              (J.overMapPullback (Type w) f₂).map ((carrierIso i₂).hom ≫ toBMor (D.obj i₂))).hom.app
            (op W) p) =
          (D.obj i₂).toB ((Over.map f₂).obj W)
            ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
              (P.sheaf.obj.map
                ((Over.mapComp f₂ i₂.obj.hom).inv.app W ≫
                  (Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                    (hf₁.trans hf₂.symm)).inv.app W ≫
                  (Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)) := by
        have sA : ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app P.sheaf).hom ≫
                ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf) ≫
                (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app P.sheaf).inv) ≫
                (J.overMapPullback (Type w) f₂).map ((carrierIso i₂).hom ≫ toBMor (D.obj i₂))).hom.app
              (op W) p)
            = (toBMor (D.obj i₂)).hom.app (op ((Over.map f₂).obj W))
                ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
                  ((((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).inv.app P.sheaf).hom.app (op W))
                    ((((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf).hom.app (op W))
                      ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).hom.app P.sheaf).hom.app (op W)) p)))) := rfl
        have sB : (toBMor (D.obj i₂)).hom.app (op ((Over.map f₂).obj W))
                ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
                  ((((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).inv.app P.sheaf).hom.app (op W))
                    ((((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app P.sheaf).hom.app (op W))
                      ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).hom.app P.sheaf).hom.app (op W)) p)))) =
            (toBMor (D.obj i₂)).hom.app (op ((Over.map f₂).obj W))
              ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
                (P.sheaf.obj.map ((Over.mapComp f₂ i₂.obj.hom).inv.app W).op
                  (P.sheaf.obj.map
                    ((Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                      (hf₁.trans hf₂.symm)).inv.app W).op
                    (P.sheaf.obj.map ((Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)))) := by
              rw [GrothendieckTopology.overMapPullbackComp_hom_app_hom_app,
                GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app,
                GrothendieckTopology.overMapPullbackComp_inv_app_hom_app]
              simp only [Quiver.Hom.unop_op] <;> exact rfl
        have sC : (toBMor (D.obj i₂)).hom.app (op ((Over.map f₂).obj W))
              ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
                (P.sheaf.obj.map ((Over.mapComp f₂ i₂.obj.hom).inv.app W).op
                  (P.sheaf.obj.map
                    ((Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                      (hf₁.trans hf₂.symm)).inv.app W).op
                    (P.sheaf.obj.map ((Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)))) =
            (D.obj i₂).toB ((Over.map f₂).obj W)
              ((carrierIso i₂).hom.hom.app (op ((Over.map f₂).obj W))
                (P.sheaf.obj.map
                  ((Over.mapComp f₂ i₂.obj.hom).inv.app W ≫
                    (Over.mapCongr (f₁ ≫ i₁.obj.hom) (f₂ ≫ i₂.obj.hom)
                      (hf₁.trans hf₂.symm)).inv.app W ≫
                    (Over.mapComp f₁ i₁.obj.hom).hom.app W).op p)) := by
              show (D.obj i₂).toB ((Over.map f₂).obj W) _ = _
              congr 1
              congr 1
              simp only [CategoryTheory.op_comp, Functor.map_comp,
                CategoryTheory.types_comp_apply] <;> exact rfl
        exact sA.trans (sB.trans sC)
      exact step1.symm.trans (happ.trans step2)
    have h1 : (D.obj i₁).toB ((Over.map f₁).obj W)
            ((carrierIso i₁).hom.hom.app (op ((Over.map f₁).obj W)) p)
        = (D.obj i₂).toB ((Over.map f₂).obj W)
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
              ((carrierIso i₁).hom.hom.app (op ((Over.map f₁).obj W)) p)) := by
          rw [comparison_eq_Dhom q f₁ f₂ hf₁ hf₂]
          exact ((D.hom q f₁ f₂ hf₁ hf₂).compatible W _).symm
    exact h1.trans happ2
  -- The locally forced value at a covering object `T`.
  let forced : ∀ {T : Over S} (hT : R.arrows T.hom) (p : P.sheaf.obj.obj (op T)),
      (B.over S).obj.obj (op T) :=
    fun {T} hT p => (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
      ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
        (P.sheaf.obj.map (si T).hom.op p))
  -- Forced values are compatible with restriction.
  have hforced_map : ∀ {T Z : Over S} (u : Z ⟶ T) (hT : R.arrows T.hom) (hZ : R.arrows Z.hom)
      (p : P.sheaf.obj.obj (op T)),
      (B.over S).obj.map u.op (forced hT p) = forced hZ (P.sheaf.obj.map u.op p) := by
    intro T Z u hT hZ p
    let κ : (Over.map u.left).obj (Over.mk (𝟙 Z.left)) ⟶ Over.mk (𝟙 T.left) :=
      Over.homMk u.left (by simp)
    let pin : P.sheaf.obj.obj
        (op ((Over.map T.hom).obj ((Over.map u.left).obj (Over.mk (𝟙 Z.left))))) :=
      P.sheaf.obj.map ((Over.map T.hom).map κ).op (P.sheaf.obj.map (si T).hom.op p)
    have h1 := hgen (i₁ := R.arrows.categoryMk T.hom hT) (i₂ := R.arrows.categoryMk Z.hom hZ)
      Z.hom u.left (𝟙 Z.left) (Over.w u) (by simp) (Over.mk (𝟙 Z.left)) pin
    have hL : (D.obj (R.arrows.categoryMk T.hom hT)).toB
          ((Over.map u.left).obj (Over.mk (𝟙 Z.left)))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z.left)))) pin) =
        (B.over S).obj.map u.op (forced hT p) := by
      have hnat : (carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
            (op ((Over.map u.left).obj (Over.mk (𝟙 Z.left)))) pin =
          (D.obj (R.arrows.categoryMk T.hom hT)).torsor.sheaf.obj.map κ.op
            ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
              (op (Over.mk (𝟙 T.left))) (P.sheaf.obj.map (si T).hom.op p)) :=
        NatTrans.naturality_apply (carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom κ.op
          (P.sheaf.obj.map (si T).hom.op p)
      have htoBnat := (D.obj (R.arrows.categoryMk T.hom hT)).toB_natural κ
        ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
          (op (Over.mk (𝟙 T.left))) (P.sheaf.obj.map (si T).hom.op p))
      rw [hnat]
      exact htoBnat.symm
    have hR : (D.obj (R.arrows.categoryMk Z.hom hZ)).toB
          ((Over.map (𝟙 Z.left)).obj (Over.mk (𝟙 Z.left)))
          ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map (𝟙 Z.left)).obj (Over.mk (𝟙 Z.left))))
            (P.sheaf.obj.map
              ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                  ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app
                  (Over.mk (𝟙 Z.left)) ≫
                (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))).op pin)) =
        forced hZ (P.sheaf.obj.map u.op p) := by
      let ι0 : (Over.map (𝟙 Z.left)).obj (Over.mk (𝟙 Z.left)) ⟶ Over.mk (𝟙 Z.left) :=
        Over.homMk (𝟙 Z.left) (by simp)
      have hκ : κ.left = u.left := rfl
      have hι0 : ι0.left = 𝟙 Z.left := rfl
      have hΨ : ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
            (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
              ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
            (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))) ≫
          ((Over.map T.hom).map κ) ≫ (si T).hom =
        ((Over.map Z.hom).map ι0) ≫ (si Z).hom ≫ u := by
        ext
        have hsiT : (si T).hom.left = 𝟙 T.left := rfl
        have hsiZ : (si Z).hom.left = 𝟙 Z.left := rfl
        simp [hκ, hι0, hsiT, hsiZ]
      have he2 : P.sheaf.obj.map
            ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
              (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
              (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))).op pin =
          P.sheaf.obj.map ((Over.map Z.hom).map ι0).op
            (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p)) := by
        have e1 : P.sheaf.obj.map
              ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                  ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))).op pin =
            P.sheaf.obj.map
              ((((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                  ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))) ≫
                ((Over.map T.hom).map κ) ≫ (si T).hom)).op p := by
          show P.sheaf.obj.map _ (P.sheaf.obj.map ((Over.map T.hom).map κ).op
              (P.sheaf.obj.map (si T).hom.op p)) = _
          simp only [CategoryTheory.op_comp, Functor.map_comp,
            CategoryTheory.types_comp_apply] <;> exact rfl
        have e2 : P.sheaf.obj.map ((Over.map Z.hom).map ι0).op
              (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p)) =
            P.sheaf.obj.map
              ((((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                  ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))) ≫
                ((Over.map T.hom).map κ) ≫ (si T).hom)).op p := by
          rw [hΨ]
          simp only [CategoryTheory.op_comp, Functor.map_comp,
            CategoryTheory.types_comp_apply] <;> exact rfl
        exact e1.trans e2.symm
      have hnat2 : (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
            (op ((Over.map (𝟙 Z.left)).obj (Over.mk (𝟙 Z.left))))
            (P.sheaf.obj.map
              ((Over.mapComp (𝟙 Z.left) Z.hom).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapCongr (u.left ≫ T.hom) ((𝟙 Z.left) ≫ Z.hom)
                  ((Over.w u).trans (Category.id_comp Z.hom).symm)).inv.app (Over.mk (𝟙 Z.left)) ≫
                (Over.mapComp u.left T.hom).hom.app (Over.mk (𝟙 Z.left))).op pin) =
          (D.obj (R.arrows.categoryMk Z.hom hZ)).torsor.sheaf.obj.map ι0.op
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
              (op (Over.mk (𝟙 Z.left)))
              (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p))) := by
        rw [he2]
        exact NatTrans.naturality_apply (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom ι0.op
          (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p))
      have htoBnat2 := (D.obj (R.arrows.categoryMk Z.hom hZ)).toB_natural ι0
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op (Over.mk (𝟙 Z.left)))
          (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p)))
      have hBid : (B.over Z.left).obj.map ι0.op
            ((D.obj (R.arrows.categoryMk Z.hom hZ)).toB (Over.mk (𝟙 Z.left))
              ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
                (op (Over.mk (𝟙 Z.left)))
                (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p)))) =
          (D.obj (R.arrows.categoryMk Z.hom hZ)).toB (Over.mk (𝟙 Z.left))
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
              (op (Over.mk (𝟙 Z.left)))
              (P.sheaf.obj.map (si Z).hom.op (P.sheaf.obj.map u.op p))) := by
        show B.obj.map (𝟙 Z.left).op _ = _
        simp only [CategoryTheory.op_id, B.obj.map_id] <;> exact rfl
      rw [hnat2]
      exact htoBnat2.symm.trans hBid
    exact hL.symm.trans (h1.trans hR)
  -- Glue the forced values in the sheaf `B_S`.
  have hGlue : ∀ (W : Over S) (p : P.sheaf.obj.obj (op W)), ∃ t : (B.over S).obj.obj (op W),
      ∀ ⦃T : Over S⦄ (k : T ⟶ W) (hk : ((Sieve.overEquiv W).symm (R.pullback W.hom)) k),
        (B.over S).obj.map k.op t = forced ((hMem k).mp hk) (P.sheaf.obj.map k.op p) := by
    intro W p
    set SW := (Sieve.overEquiv W).symm (R.pullback W.hom) with hSW
    have hcompat : Presieve.FamilyOfElements.Compatible
        (P := ((sheafCompose (J.over S) (forget AddCommGrpCat.{w})).obj (B.over S)).obj)
        (R := (SW : Presieve W))
        (fun {T} (k : T ⟶ W) (hk : SW k) =>
          forced ((hMem k).mp hk) (P.sheaf.obj.map k.op p)) := by
      intro Y₁ Y₂ T u₁ u₂ f₁ f₂ h₁ h₂ heq
      have e1 := hforced_map u₁ ((hMem f₁).mp h₁)
        ((hMem (u₁ ≫ f₁)).mp (SW.downward_closed h₁ u₁)) (P.sheaf.obj.map f₁.op p)
      have e2 := hforced_map u₂ ((hMem f₂).mp h₂)
        ((hMem (u₂ ≫ f₂)).mp (SW.downward_closed h₂ u₂)) (P.sheaf.obj.map f₂.op p)
      show (B.over S).obj.map u₁.op (forced ((hMem f₁).mp h₁) (P.sheaf.obj.map f₁.op p)) =
        (B.over S).obj.map u₂.op (forced ((hMem f₂).mp h₂) (P.sheaf.obj.map f₂.op p))
      rw [e1, e2]
      have ep1 : P.sheaf.obj.map u₁.op (P.sheaf.obj.map f₁.op p) =
          P.sheaf.obj.map (u₁ ≫ f₁).op p := by
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      have ep2 : P.sheaf.obj.map u₂.op (P.sheaf.obj.map f₂.op p) =
          P.sheaf.obj.map (u₂ ≫ f₂).op p := by
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      rw [ep1, ep2]
      exact congrArg (forced ((hMem (u₂ ≫ f₂)).mp (SW.downward_closed h₂ u₂))) (by rw [heq])
    obtain ⟨t, ht, -⟩ :=
      (((sheafCompose (J.over S) (forget AddCommGrpCat.{w})).obj (B.over S)).property.isSheafFor
        SW (hCov W)) _ hcompat
    exact ⟨t, ht⟩
  choose toB hToB using hGlue
  -- Two sections of `B_S` agreeing on the pullback cover are equal.
  have eqOfRestrict : ∀ {W : Over S} {x y : (B.over S).obj.obj (op W)},
      (∀ ⦃T : Over S⦄ (k : T ⟶ W), ((Sieve.overEquiv W).symm (R.pullback W.hom)) k →
        (B.over S).obj.map k.op x = (B.over S).obj.map k.op y) → x = y := by
    intro W x y h
    have hcompat : Presieve.FamilyOfElements.Compatible
        (P := ((sheafCompose (J.over S) (forget AddCommGrpCat.{w})).obj (B.over S)).obj)
        (R := (((Sieve.overEquiv W).symm (R.pullback W.hom)) : Presieve W))
        (fun {T} (k : T ⟶ W) (_ : ((Sieve.overEquiv W).symm (R.pullback W.hom)) k) =>
          (B.over S).obj.map k.op x) := by
      intro Y₁ Y₂ T u₁ u₂ f₁ f₂ h₁ h₂ heq
      show (B.over S).obj.map u₁.op ((B.over S).obj.map f₁.op x) =
        (B.over S).obj.map u₂.op ((B.over S).obj.map f₂.op x)
      have e1 : (B.over S).obj.map u₁.op ((B.over S).obj.map f₁.op x) =
          (B.over S).obj.map (u₁ ≫ f₁).op x := by
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      have e2 : (B.over S).obj.map u₂.op ((B.over S).obj.map f₂.op x) =
          (B.over S).obj.map (u₂ ≫ f₂).op x := by
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      rw [e1, e2, heq]
    obtain ⟨t, ht, huniq⟩ :=
      (((sheafCompose (J.over S) (forget AddCommGrpCat.{w})).obj (B.over S)).property.isSheafFor
        _ (hCov W)) _ hcompat
    exact (huniq x (fun {T} k hk => rfl)).trans (huniq y (fun {T} k hk => (h k hk).symm)).symm
  -- The glued map is natural.
  have hnat : ∀ {W W' : Over S} (g : W' ⟶ W) (p : P.sheaf.obj.obj (op W)),
      (B.over S).obj.map g.op (toB W p) = toB W' (P.sheaf.obj.map g.op p) := by
    intro W W' g p
    apply eqOfRestrict
    intro T k hk
    have e1 : (B.over S).obj.map k.op ((B.over S).obj.map g.op (toB W p)) =
        forced ((hMem (k ≫ g)).mp ((hMem (k ≫ g)).mpr ((hMem k).mp hk)))
          (P.sheaf.obj.map (k ≫ g).op p) := by
      have hh := hToB W p (k ≫ g) ((hMem (k ≫ g)).mpr ((hMem k).mp hk))
      simpa only [CategoryTheory.op_comp, Functor.map_comp,
        CategoryTheory.comp_apply] using hh
    have e2 : (B.over S).obj.map k.op (toB W' (P.sheaf.obj.map g.op p)) =
        forced ((hMem k).mp hk) (P.sheaf.obj.map k.op (P.sheaf.obj.map g.op p)) :=
      hToB W' _ k hk
    rw [e1, e2]
    simp only [CategoryTheory.op_comp, Functor.map_comp,
      CategoryTheory.types_comp_apply] <;> exact rfl
  -- The glued map agrees with the local maps along `R`.
  have hlocal : ∀ (f : R.arrows.category) (W : Over f.obj.left)
      (p : ((J.overMapPullback (Type w) f.obj.hom).obj P.sheaf).obj.obj (op W)),
      toB ((Over.map f.obj.hom).obj W) p =
        (D.obj f).toB W ((carrierIso f).hom.hom.app (op W) p) := by
    intro f W p
    apply eqOfRestrict
    intro T k hk
    have hT : R.arrows T.hom := (hMem k).mp hk
    have hf1 : (k.left ≫ W.hom) ≫ f.obj.hom = T.hom := by
      rw [Category.assoc]
      exact Over.w k
    let κf : (Over.map (k.left ≫ W.hom)).obj (Over.mk (𝟙 T.left)) ⟶ W :=
      Over.homMk k.left (by simp)
    let pin3 : P.sheaf.obj.obj
        (op ((Over.map f.obj.hom).obj ((Over.map (k.left ≫ W.hom)).obj (Over.mk (𝟙 T.left))))) :=
      P.sheaf.obj.map ((Over.map f.obj.hom).map κf).op p
    have hgen' := hgen (i₁ := f) (i₂ := R.arrows.categoryMk T.hom hT)
      T.hom (k.left ≫ W.hom) (𝟙 T.left) hf1 (Category.id_comp T.hom) (Over.mk (𝟙 T.left)) pin3
    have hA : (B.over S).obj.map k.op ((D.obj f).toB W ((carrierIso f).hom.hom.app (op W) p)) =
        (D.obj f).toB ((Over.map (k.left ≫ W.hom)).obj (Over.mk (𝟙 T.left)))
          ((carrierIso f).hom.hom.app
            (op ((Over.map (k.left ≫ W.hom)).obj (Over.mk (𝟙 T.left)))) pin3) := by
      have hnatf : (carrierIso f).hom.hom.app
            (op ((Over.map (k.left ≫ W.hom)).obj (Over.mk (𝟙 T.left)))) pin3 =
          (D.obj f).torsor.sheaf.obj.map κf.op ((carrierIso f).hom.hom.app (op W) p) :=
        NatTrans.naturality_apply (carrierIso f).hom.hom κf.op p
      have htoBnatf := (D.obj f).toB_natural κf ((carrierIso f).hom.hom.app (op W) p)
      rw [hnatf]
      exact htoBnatf
    let ι0T : (Over.map (𝟙 T.left)).obj (Over.mk (𝟙 T.left)) ⟶ Over.mk (𝟙 T.left) :=
      Over.homMk (𝟙 T.left) (by simp)
    have hκf : κf.left = k.left := rfl
    have hι0T : ι0T.left = 𝟙 T.left := rfl
    have hΨ3 : ((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
          (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
            (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
          (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))) ≫
        ((Over.map f.obj.hom).map κf) =
      ((Over.map T.hom).map ι0T) ≫ (si T).hom ≫ k := by
      ext
      have hsiT : (si T).hom.left = 𝟙 T.left := rfl
      simp [hκf, hι0T, hsiT]
    have he3 : P.sheaf.obj.map
          ((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
            (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
              (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
            (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))).op pin3 =
        P.sheaf.obj.map ((Over.map T.hom).map ι0T).op
          (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)) := by
      have e1 : P.sheaf.obj.map
            ((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
                (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))).op pin3 =
          P.sheaf.obj.map
            ((((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
                (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))) ≫
              ((Over.map f.obj.hom).map κf))).op p := by
        show P.sheaf.obj.map _ (P.sheaf.obj.map ((Over.map f.obj.hom).map κf).op p) = _
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      have e2 : P.sheaf.obj.map ((Over.map T.hom).map ι0T).op
            (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)) =
          P.sheaf.obj.map
            ((((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
                (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))) ≫
              ((Over.map f.obj.hom).map κf))).op p := by
        rw [hΨ3]
        simp only [CategoryTheory.op_comp, Functor.map_comp,
          CategoryTheory.types_comp_apply] <;> exact rfl
      exact e1.trans e2.symm
    have hnatT : (carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
          (op ((Over.map (𝟙 T.left)).obj (Over.mk (𝟙 T.left))))
          (P.sheaf.obj.map
            ((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
                (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
              (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))).op pin3) =
        (D.obj (R.arrows.categoryMk T.hom hT)).torsor.sheaf.obj.map ι0T.op
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
            (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p))) := by
      rw [he3]
      exact NatTrans.naturality_apply (carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom ι0T.op
        (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p))
    have htoBnatT := (D.obj (R.arrows.categoryMk T.hom hT)).toB_natural ι0T
      ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
        (op (Over.mk (𝟙 T.left)))
        (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)))
    have hBidT : (B.over T.left).obj.map ι0T.op
          ((D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
            ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
              (op (Over.mk (𝟙 T.left)))
              (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)))) =
        (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
            (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p))) := by
      show B.obj.map (𝟙 T.left).op _ = _
      simp only [CategoryTheory.op_id, B.obj.map_id] <;> exact rfl
    have hB : (D.obj (R.arrows.categoryMk T.hom hT)).toB
          ((Over.map (𝟙 T.left)).obj (Over.mk (𝟙 T.left)))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app
            (op ((Over.map (𝟙 T.left)).obj (Over.mk (𝟙 T.left))))
            (P.sheaf.obj.map
              ((Over.mapComp (𝟙 T.left) T.hom).inv.app (Over.mk (𝟙 T.left)) ≫
                (Over.mapCongr ((k.left ≫ W.hom) ≫ f.obj.hom) ((𝟙 T.left) ≫ T.hom)
                  (hf1.trans (Category.id_comp T.hom).symm)).inv.app (Over.mk (𝟙 T.left)) ≫
                (Over.mapComp (k.left ≫ W.hom) f.obj.hom).hom.app (Over.mk (𝟙 T.left))).op pin3)) =
        forced hT (P.sheaf.obj.map k.op p) := by
      rw [hnatT]
      exact htoBnatT.symm.trans hBidT
    rw [hToB ((Over.map f.obj.hom).obj W) p k hk]
    exact hB.symm.trans (hgen'.symm.trans hA.symm)
  -- The glued map at a covering object, in local terms.
  have htoBT : ∀ {T : Over S} (hT : R.arrows T.hom) (x : P.sheaf.obj.obj (op T)),
      toB T x = (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
        ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
          (P.sheaf.obj.map (si T).hom.op x)) := by
    intro T hT x
    have h1 : toB T x = (B.over S).obj.map (si T).inv.op
        (toB ((Over.map T.hom).obj (Over.mk (𝟙 T.left))) (P.sheaf.obj.map (si T).hom.op x)) := by
      have hh := hnat (si T).inv (P.sheaf.obj.map (si T).hom.op x)
      have hxx : P.sheaf.obj.map (si T).inv.op (P.sheaf.obj.map (si T).hom.op x) = x := by
        simp only [← CategoryTheory.types_comp_apply, ← Functor.map_comp,
          ← CategoryTheory.op_comp, Iso.inv_hom_id, CategoryTheory.op_id]
        rw [P.sheaf.obj.map_id]
        exact rfl
      rw [hxx] at hh
      exact hh.symm
    have h2 : toB ((Over.map T.hom).obj (Over.mk (𝟙 T.left))) (P.sheaf.obj.map (si T).hom.op x) =
        (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op x)) :=
      hlocal (R.arrows.categoryMk T.hom hT) (Over.mk (𝟙 T.left)) (P.sheaf.obj.map (si T).hom.op x)
    have h3 : (B.over S).obj.map (si T).inv.op
          ((D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
            ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
              (P.sheaf.obj.map (si T).hom.op x))) =
        (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op x)) := by
      show B.obj.map (𝟙 T.left).op _ = _
      simp only [CategoryTheory.op_id, B.obj.map_id] <;> exact rfl
    exact h1.trans ((congrArg ((B.over S).obj.map (si T).inv.op) h2).trans h3)
  -- The glued map is equivariant.
  have hequiv : ∀ (W : Over S) (a : (A.over S).obj.obj (op W)) (p : P.sheaf.obj.obj (op W)),
      toB W (abelianSheafToGrpSheafObjEquiv (A.over S) (op W) (Multiplicative.ofAdd a) • p) =
        ((J.overPullback AddCommGrpCat S).map d).hom.app (op W) a + toB W p := by
    intro W a p
    apply eqOfRestrict
    intro T k hk
    have hT : R.arrows T.hom := (hMem k).mp hk
    let aT : (A.over S).obj.obj (op T) := (A.over S).obj.map k.op a
    have hL1 : (B.over S).obj.map k.op
          (toB W (abelianSheafToGrpSheafObjEquiv (A.over S) (op W) (Multiplicative.ofAdd a) • p)) =
        (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op
              (abelianSheafToGrpSheafObjEquiv (A.over S) (op T) (Multiplicative.ofAdd aT) •
                (P.sheaf.obj.map k.op p)))) := by
      rw [hnat k]
      have hsmul : P.sheaf.obj.map k.op
            (abelianSheafToGrpSheafObjEquiv (A.over S) (op W) (Multiplicative.ofAdd a) • p) =
          abelianSheafToGrpSheafObjEquiv (A.over S) (op T) (Multiplicative.ofAdd aT) •
            (P.sheaf.obj.map k.op p) := by
        rw [P.map_smul, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        exact rfl
      rw [hsmul]
      exact htoBT hT _
    have hL2 : P.sheaf.obj.map (si T).hom.op
          (abelianSheafToGrpSheafObjEquiv (A.over S) (op T) (Multiplicative.ofAdd aT) •
            (P.sheaf.obj.map k.op p)) =
        abelianSheafToGrpSheafObjEquiv (A.over S)
            (op ((Over.map T.hom).obj (Over.mk (𝟙 T.left)))) (Multiplicative.ofAdd aT) •
          (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)) := by
      rw [P.map_smul]
      have hga : ((abelianSheafToGrpSheaf (J.over S)).obj (A.over S)).obj.map (si T).hom.op
            (abelianSheafToGrpSheafObjEquiv (A.over S) (op T) (Multiplicative.ofAdd aT)) =
          abelianSheafToGrpSheafObjEquiv (A.over S)
            (op ((Over.map T.hom).obj (Over.mk (𝟙 T.left)))) (Multiplicative.ofAdd aT) := by
        rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        congr 2
        show A.obj.map (𝟙 T.left).op aT = aT
        simp only [CategoryTheory.op_id, A.obj.map_id] <;> exact rfl
      rw [hga]
    have hL3 : (carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
          (P.sheaf.obj.map (si T).hom.op
            (abelianSheafToGrpSheafObjEquiv (A.over S) (op T) (Multiplicative.ofAdd aT) •
              (P.sheaf.obj.map k.op p))) =
        abelianSheafToGrpSheafObjEquiv (A.over T.left) (op (Over.mk (𝟙 T.left)))
            (Multiplicative.ofAdd aT) •
          ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
            (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p))) := by
      rw [hL2]
      exact carrierIso_equivariant (R.arrows.categoryMk T.hom hT) (Over.mk (𝟙 T.left)) aT _
    have hL4 : (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
          (abelianSheafToGrpSheafObjEquiv (A.over T.left) (op (Over.mk (𝟙 T.left)))
              (Multiplicative.ofAdd aT) •
            ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
              (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p)))) =
        ((J.overPullback AddCommGrpCat (R.arrows.categoryMk T.hom hT).obj.left).map d).hom.app
            (op (Over.mk (𝟙 T.left))) aT +
          (D.obj (R.arrows.categoryMk T.hom hT)).toB (Over.mk (𝟙 T.left))
            ((carrierIso (R.arrows.categoryMk T.hom hT)).hom.hom.app (op (Over.mk (𝟙 T.left)))
              (P.sheaf.obj.map (si T).hom.op (P.sheaf.obj.map k.op p))) :=
      (D.obj (R.arrows.categoryMk T.hom hT)).equivariant (Over.mk (𝟙 T.left)) aT _
    have hR1 : (B.over S).obj.map k.op
          (((J.overPullback AddCommGrpCat S).map d).hom.app (op W) a + toB W p) =
        ((J.overPullback AddCommGrpCat S).map d).hom.app (op T) aT +
          toB T (P.sheaf.obj.map k.op p) := by
      rw [map_add]
      congr 1
      · show B.obj.map k.left.op (d.hom.app (op W.left) a) = d.hom.app (op T.left) aT
        exact (NatTrans.naturality_apply d.hom k.left.op a).symm
      · exact hnat k p
    rw [hR1, hL1, hL3, hL4, htoBT hT (P.sheaf.obj.map k.op p)] <;> exact rfl
  exact ⟨toB, hnat, hequiv, hlocal⟩

end HodgeAtoms.Stack
