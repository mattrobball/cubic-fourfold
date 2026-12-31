module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_action
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  (A : FrameTransportSystem.{u,w} F) {G : Over S} [GrpObj G] (D : FrameBasisAction A G)

/-- Contravariant transport of frames on the total category, with its comparison to fibrewise transport and compatibility with change of basis. -/
structure FrameTotalTransport where
  res : ∀ {x y : F.CoGrothendieck}, (x ⟶ y) → A.Fr y.base y.fiber → A.Fr x.base x.fiber
  spec : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) v, A.push f.fiber (res f v) = A.pull f.base v
  id : ∀ {x : F.CoGrothendieck} v, res (𝟙 x) v = v
  comp : ∀ {x y z : F.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z) v, res (f ≫ g) v = res f (res g v)
  act : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) (g : y.base ⟶ G) v, res f (D.act g v) = D.act (f.base ≫ g) (res f v)

/-- Pulling a frame back along the base and then transporting by the inverse fibre arrow defines transport on the total category. The identity law follows from simple transitivity and idempotence. -/
theorem frameTransportOnTotal (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩)) :
    Nonempty (FrameTotalTransport A D) := by
  let R {x y : F.CoGrothendieck} (f : x ⟶ y) (v : A.Fr y.base y.fiber) : A.Fr x.base x.fiber :=
    have := hG (op x.base)
    A.push (inv f.fiber) (A.pull f.base v)
  have spec {x y : F.CoGrothendieck} (f : x ⟶ y) v :
      A.push f.fiber (R f v) = A.pull f.base v := by
    have := hG (op x.base)
    dsimp only [R]
    rw [← A.push_comp, IsIso.inv_hom_id, A.push_id]
  have inj {x y : F.CoGrothendieck} (f : x ⟶ y) : Function.Injective (A.push f.fiber) := by
    have := hG (op x.base)
    intro v w h
    have e := congrArg (A.push (inv f.fiber)) h
    rwa [← A.push_comp, ← A.push_comp, IsIso.hom_inv_id, A.push_id, A.push_id] at e
  have comp {x y z : F.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z) v :
      R (f ≫ g) v = R f (R g v) := by
    apply inj (f ≫ g)
    rw [spec]
    change A.pull (f.base ≫ g.base) v = A.push (f.fiber ≫
      (F.map f.base.op.toLoc).toFunctor.map g.fiber ≫
      (F.mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app z.fiber) _
    erw [A.push_comp, spec, A.push_comp, ← A.pull_push, spec, ← A.pull_comp]
  have act {x y : F.CoGrothendieck} (f : x ⟶ y) (g : y.base ⟶ G) v :
      R f (D.act g v) = D.act (f.base ≫ g) (R f v) := by
    apply inj f
    rw [spec, D.pull, D.push, spec]
  refine ⟨⟨R, spec, ?_, comp, act⟩⟩
  intro x v
  obtain ⟨g, hg, -⟩ := D.torsor v (R (𝟙 x) v)
  have e := act (𝟙 x) g (R (𝟙 x) v)
  change R (𝟙 x) _ = D.act (𝟙 x.base ≫ g) _ at e
  rwa [hg, ← comp, Category.id_comp, Category.id_comp, hg] at e

variable (R : FrameTotalTransport A D)
open Pseudofunctor.CoGrothendieck (cartesianLift domainCartesianLift)

set_option backward.isDefEq.respectTransparency false in
/-- The readout of a tautological frame on a test scheme agrees with total transport along the factorization through the cartesian projection. -/
theorem frameTotalFactor (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩)) {T U E : Over S} (π : E ⟶ U) (y : F.obj ⟨op U⟩)
    (τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj y)) (x : F.obj ⟨op T⟩)
    (t : T ⟶ U) (f : x ⟶ (F.map t.op.toLoc).toFunctor.obj y) (v : A.Fr T x)
    (l : T ⟶ E) (h : l ≫ π = t) :
    A.push ((F.mapComp' π.op.toLoc l.op.toLoc t.op.toLoc (by subst h; rfl)).inv.toNatTrans.app y)
        (A.pull l τ) = A.push f v ↔
      ∃ k : (⟨T,x⟩ : F.CoGrothendieck) ⟶ domainCartesianLift y π,
        k.base = l ∧ k ≫ cartesianLift y π = (⟨t,f⟩ : _ ⟶ (⟨U,y⟩ : F.CoGrothendieck)) ∧
        R.res k τ = v := by
  subst h
  let e := (Cat.Hom.toNatIso (F.mapComp π.op.toLoc l.op.toLoc)).app y
  have key : F.mapComp' π.op.toLoc l.op.toLoc (l ≫ π).op.toLoc rfl =
      F.mapComp π.op.toLoc l.op.toLoc := F.mapComp'_eq_mapComp _ _
  erw [key]
  change A.push e.inv (A.pull l τ) = A.push f v ↔ _
  constructor
  · intro he
    let k : (⟨T,x⟩ : F.CoGrothendieck) ⟶ domainCartesianLift y π := ⟨l, f ≫ e.hom⟩
    refine ⟨k, rfl, ?_, ?_⟩
    · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      refine Eq.trans ?_ (Category.comp_id _).symm
      change (f ≫ e.hom) ≫ (F.map l.op.toLoc).toFunctor.map (𝟙 _) ≫ e.inv = f
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    · have eq := R.spec k τ
      change A.push (f ≫ e.hom) (R.res k τ) = A.pull l τ at eq
      have eg := congrArg (A.push e.inv) eq
      erw [← A.push_comp, Category.assoc, e.hom_inv_id, Category.comp_id, he] at eg
      have := hG (op T)
      have eh := congrArg (A.push (inv f)) eg
      rwa [← A.push_comp, ← A.push_comp, IsIso.hom_inv_id, A.push_id, A.push_id] at eh
  · rintro ⟨⟨b,a⟩, hb, hk, rfl⟩
    change b = l at hb
    subst b
    have he := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj hk).2
    change a ≫ (F.map l.op.toLoc).toFunctor.map (𝟙 _) ≫ e.inv = f at he
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at he
    subst f
    erw [A.push_comp]
    exact congrArg (A.push e.inv) (R.spec
      (⟨l,a⟩ : (⟨T,x⟩ : F.CoGrothendieck) ⟶ domainCartesianLift y π) τ).symm

/-- A scheme representing frames on all base changes represents frames on the entire slice of the total category. A test point is uniquely determined by its base arrow and the transported tautological frame. -/
theorem frameTotalRepresent (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    {U E : Over S} (π : E ⟶ U) (y : F.obj ⟨op U⟩)
    (τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj y))
    (rep : ∀ T (t : T ⟶ U) (w : A.Fr T ((F.map t.op.toLoc).toFunctor.obj y)),
      ∃! l : T ⟶ E, ∃ h : l ≫ π = t,
        A.push ((F.mapComp' π.op.toLoc l.op.toLoc t.op.toLoc (by subst h; rfl)).inv.toNatTrans.app y)
          (A.pull l τ) = w)
    (z : F.CoGrothendieck) (a : z ⟶ ⟨U,y⟩) (v : A.Fr z.base z.fiber) :
    ∃! l : z.base ⟶ E, ∃ k : z ⟶ domainCartesianLift y π,
      k.base = l ∧ k ≫ cartesianLift y π = a ∧ R.res k τ = v := by
  obtain ⟨T,x⟩ := z
  obtain ⟨t,f⟩ := a
  obtain ⟨l, ⟨h, hl⟩, hu⟩ := rep T t (A.push f v)
  refine ⟨l, (frameTotalFactor A D R hG π y τ x t f v l h).mp hl, ?_⟩
  rintro b ⟨k, rfl, hk, hv⟩
  have hb : k.base ≫ π = t := congrArg Pseudofunctor.CoGrothendieck.Hom.base hk
  exact hu _ ⟨hb, (frameTotalFactor A D R hG π y τ x t f v k.base hb).mpr ⟨k, rfl, hk, hv⟩⟩

end HodgeAtoms
