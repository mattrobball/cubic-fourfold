module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.CategoryTheory.Conj

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `Y` be a stack in groupoids and `d` assign to every scheme `T` and object `y` of `Y` over
`T` a function `T → ℕ`, such that the pullback of `y` to every geometric point `g : Spec K ⟶ T`
has a finite automorphism group with `d T y (g default)` elements. Then `d` descends to the
points of `Y`: there is `c : |Y| → ℕ` with `c` of the point of `s` given by `y` equal to
`d T y s`, and every object `w` of `Y` over `Spec K` (`K` algebraically closed) has a finite
automorphism group with `c` of its point many elements. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.descend_count"]
theorem exists_descended_count (Y : StackInGroupoids.{u})
    (d : ∀ T : Scheme.{u}, Y.toSchPseudofunctor.obj ⟨op T⟩ → T → ℕ)
    (hd : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩)
      (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
        Finite (Aut ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ∧
          Nat.card (Aut ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) =
            d T y (g default)) :
    ∃ c : StackPoints Y → ℕ,
      (∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩) (s : T),
        c (StackPoints.ofObj y s) = d T y s) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (w : Y.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
        Finite (Aut w) ∧
          Nat.card (Aut w) =
            c (Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩) := by
  classical
  -- pullback along a composite, along the identity, and isomorphic objects
  have hcomp : ∀ {M L S : Scheme.{u}} (h : M ⟶ L) (i : L ⟶ S)
      (x : Y.toSchPseudofunctor.obj ⟨op S⟩),
      Nonempty ((Y.toSchPseudofunctor.map (h ≫ i).op.toLoc).toFunctor.obj x ≅
        (Y.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x)) :=
    fun h i x => ⟨(Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp i.op.toLoc h.op.toLoc)).app x⟩
  have hid : ∀ {S : Scheme.{u}} (x : Y.toSchPseudofunctor.obj ⟨op S⟩),
      Nonempty ((Y.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj x ≅ x) :=
    fun {S} x => ⟨(Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app x⟩
  have hiso : ∀ {M : Scheme.{u}} {a b : Y.toSchPseudofunctor.obj ⟨op M⟩}, (a ≅ b) →
      Nat.card (Aut a) = Nat.card (Aut b) ∧ (Finite (Aut a) → Finite (Aut b)) :=
    fun e => ⟨Nat.card_congr e.conjAut.toEquiv, fun _ => Finite.of_equiv _ e.conjAut.toEquiv⟩
  -- the spectrum of a field has one point and a geometric point
  have hsub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S := by
    rintro S ⟨k, hk, ⟨e⟩⟩
    let _ := hk.toField
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact ⟨fun a b => e.hom.isOpenEmbedding.injective (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  have hgeo : ∀ {S : Scheme.{u}}, IsSpecOfField S →
      ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K), Nonempty (Spec (.of K) ⟶ S) := by
    rintro S ⟨k, hk, ⟨e⟩⟩
    let _ := hk.toField
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ e.inv⟩⟩
  have hpt : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    intro S hS
    obtain ⟨K, _, _, ⟨g⟩⟩ := hgeo hS
    exact ⟨g default⟩
  -- the count on field points
  let f : (StackFieldPoint Y.toSchPseudofunctor) → ℕ :=
    fun a => d a.S a.x (Classical.choice (hpt a.isSpecOfField))
  have hval : ∀ (S : Scheme.{u}) (hS : IsSpecOfField S) (x : Y.toSchPseudofunctor.obj ⟨op S⟩)
      (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      Nat.card (Aut ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) = f ⟨S, hS, x⟩ := by
    intro S hS x K _ _ g
    have := hsub hS
    exact (hd S x K g).2.trans (congrArg _ (Subsingleton.elim _ _))
  have hresp : ∀ a b, (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
        (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) → f a = f b := by
    rintro ⟨S, hS, x⟩ ⟨S', hS', x'⟩ ⟨L, hL, i, j, ⟨e⟩⟩
    obtain ⟨K, _, _, ⟨g⟩⟩ := hgeo hL
    obtain ⟨e₁⟩ := hcomp g i x
    obtain ⟨e₂⟩ := hcomp g j x'
    rw [← hval S hS x K (g ≫ i), ← hval S' hS' x' K (g ≫ j), (hiso e₁).1, (hiso e₂).1]
    exact (hiso ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e)).1
  let c : StackPoints Y → ℕ := Quot.lift f hresp
  refine ⟨c, ?_, ?_⟩
  · intro T y s
    have hS : IsSpecOfField (Spec (T.residueField s)) :=
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    obtain ⟨K, _, _, ⟨g⟩⟩ := hgeo hS
    obtain ⟨e⟩ := hcomp g (T.fromSpecResidueField s) y
    change f ⟨Spec (T.residueField s), hS, _⟩ = _
    rw [← hval _ hS _ K g, ← (hiso e).1, (hd T y K (g ≫ T.fromSpecResidueField s)).2]
    congr 1
    simp [Scheme.fromSpecResidueField_apply]
  · intro K _ _ w
    have hS : IsSpecOfField (Spec (.of K)) := ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
    obtain ⟨e⟩ := hid w
    refine ⟨(hiso e).2 (hd _ w K (𝟙 _)).1, ?_⟩
    change _ = f ⟨Spec (.of K), hS, w⟩
    rw [← hval _ hS w K (𝟙 _), (hiso e).1]

end HodgeAtoms.Stack
