module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_functor
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api

public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A compatible diagram of pointed pieces glues to a morphism into
the stable stack in the sum class. Its total functor is the ordered
gluing on objects and arrows, up to an isomorphism over the base. -/
theorem bigJFixed_star_projection (Y : SmoothProjectiveComplexVariety)
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (B : ∀ x : X.CoGrothendieck, ∀ i, MarkedMapObject Y.structureMap x.base.hom (m i))
    (d : Fin (n+1) → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (st : ∀ x i, (B x i).of.obj.IsStableMap)
    (deg : ∀ (x : X.CoGrothendieck) i, markedMapDescendedDegreeOpen Y.structureMap (m i) x.base (B x i) (d i) = ⊤)
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (he : ∀ x w, (B x 0).of.obj.ev (u w) = (B x w.succ).of.obj.ev (v w))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) :
    let A := fun x i => (B x i).of.obj
    let P := degreeStableMapProperty Y k (∑ i, d i)
    letI := degreeStableMapProperty_isClosed Y k (∑ i, d i)
    ∀ (r : ∀ {x y : X.CoGrothendieck}, (x ⟶ y) → ∀ i, (A x i).curve.total ⟶ (A y i).curve.total),
    (∀ x i, r (𝟙 x) i = 𝟙 _) →
    (∀ {x y z} (h : x ⟶ y) (l : y ⟶ z) i, r (h ≫ l) i = r h i ≫ r l i) →
    (∀ {x y} (h : x ⟶ y) i, IsPullback (r h i) (A x i).curve.toBase
      (A y i).curve.toBase h.base.left) →
    (∀ {x y} (h : x ⟶ y) i t, (A x i).curve.marking t ≫ r h i =
      h.base.left ≫ (A y i).curve.marking t) →
    (∀ {x y} (h : x ⟶ y) i, r h i ≫ (A y i).map ≫ pullback.fst _ _ =
      (A x i).map ≫ pullback.fst _ _) →
    ∃ (α : X ⟶ P.fullsubcategory)
      (M : ∀ x : X.CoGrothendieck, P.fullsubcategory.obj ⟨op x.base⟩),
    let G := fun x => (M x).obj.of.obj
    let H := fun x : X.CoGrothendieck => (⟨x.base,M x⟩ : P.fullsubcategory.CoGrothendieck)
    ∃ (b : ∀ x i, (A x i).curve.total ⟶ (G x).curve.total)
      (t : ∀ {x y : X.CoGrothendieck}, (x ⟶ y) → (H x ⟶ H y))
      (tid : ∀ x, t (𝟙 x) = 𝟙 _)
      (tc : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), t (h ≫ l) = t h ≫ t l)
      (e : Pseudofunctor.CoGrothendieck.map α ≅
        ({ obj := H, map := fun h => t h, map_id := tid, map_comp := tc } : X.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)),
      (∀ x : X.CoGrothendieck, (e.hom.app x).base = 𝟙 x.base) ∧
      (∀ {x y} (h : x ⟶ y), (t h).base = h.base ∧ ∀ i,
        b x i ≫ markedMapTotalCurveMap P (t h) = r h i ≫ b y i) ∧
      ∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).map = (A x i).map) ∧
        (∀ w, (A x 0).curve.marking (u w) ≫ b x 0 =
          (A x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (A x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (A x i).curve.total ⟶ Z),
        (∀ w, (A x 0).curve.marking (u w) ≫ f 0 =
          (A x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i := by
  intro A P r rid rcomp hr hm hf
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y k (∑ i, d i)
  choose M b cl maps nodes marks _ glue bc using fun x : X.CoGrothendieck =>
    bigJFixed_star_object Y x.base (B x) d (st x) (deg x) u v (he x) c a ha hu hv full
  let G := fun x => (M x).obj.of.obj
  let H := fun x : X.CoGrothendieck => (⟨x.base,M x⟩ : P.fullsubcategory.CoGrothendieck)
  have hb (x i) : b x i ≫ (G x).curve.toBase = (A x i).curve.toBase := by
    rw [← (G x).w,← Category.assoc,maps]
    exact (A x i).w
  have ht {x y : X.CoGrothendieck} (h : x ⟶ y) (i) :
      r h i ≫ b y i ≫ (G y).map ≫ pullback.fst _ _ =
        b x i ≫ (G x).map ≫ pullback.fst _ _ := by
    rw [← Category.assoc (b y i),maps,← Category.assoc (b x i),maps,hf]
  obtain ⟨t,tid,tc,compat⟩ := bigJFixed_star_functor (C := X.CoGrothendieck) P H (fun {x y} (h : x ⟶ y) => h.base)
    (fun _ => rfl) (fun _ _ => rfl) u v c a (fun x i => (A x i).curve)
    r rid rcomp hr hm b hb nodes marks ht glue bc
  let L : X.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck :=
    { obj := H, map := fun h => t h, map_id := tid, map_comp := tc }
  let o : L ⋙ Pseudofunctor.CoGrothendieck.forget P.fullsubcategory ≅
      Pseudofunctor.CoGrothendieck.forget X :=
    NatIso.ofComponents (fun x : X.CoGrothendieck => Iso.refl x.base) (by
      intro x y h
      change (t h).base ≫ 𝟙 _ = 𝟙 _ ≫ h.base
      rw [Category.comp_id,Category.id_comp,(compat h).1])
  have hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨U⟩) :=
    HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k (∑ i, d i)
  refine ⟨strongTransOfFibredFunctor hg L o,M,b,t,tid,tc,
    strongTransOfFibredFunctorIso hg L o,?_,compat,
    fun x => ⟨cl x,maps x,nodes x,marks x,glue x⟩⟩
  intro x
  exact (Category.comp_id _).symm.trans (strongTransOfFibredFunctorIso_base hg L o x)
end HodgeAtoms
