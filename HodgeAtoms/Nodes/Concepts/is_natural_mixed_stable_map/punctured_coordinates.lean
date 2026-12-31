module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.punctured_line
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_sections.api
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldGlobalSectionVanishing
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A function is invertible exactly when it avoids zero on every field test. -/
theorem isUnit_iff_fieldTests (T : Scheme.{0}) (a : Γ(T, ⊤)) :
    IsUnit a ↔ ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ T), f.appTop.hom a ≠ 0 := by
  constructor
  · intro ha K _ f h
    have hu := (ha.map f.appTop.hom).map (Scheme.ΓSpecIso (.of K)).hom.hom
    rw [h, map_zero] at hu
    exact hu.ne_zero rfl
  · intro h
    have le : (⊤ : T.Opens) ≤ T.basicOpen a := by
      intro x _
      by_contra hx
      exact h _ (T.fromSpecResidueField x)
        ((Stacks.AlgebraicGeometry.Scheme.appTop_fromSpecResidueField_eq_zero_iff T x a).mpr hx)
    have hu := T.isUnit_res_of_le_basicOpen a le
    change IsUnit ((T.presheaf.map (𝟙 (op ⊤))).hom a) at hu
    have e1 : (T.presheaf.map (𝟙 (op (⊤ : T.Opens)))).hom a = a := by
      rw [CategoryTheory.Functor.map_id]; rfl
    exact e1 ▸ hu

/-- On the open complement of the zero section the coordinate takes
values in units and gives all units, naturally over the base stack. -/
theorem unitLine_punctured_coordinates
    (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
    (b : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 1 (stackFiniteLocallyFree_unit X.X)) :
    ∃ (U : StackOver S) (p : StackOver.Hom U X)
      (hU : IsSeparatedDMFiniteType U) (hp : IsFlatMorphismDMStacks p.left)
      (dp : IsPureRelativeDimensionDMStacks p.left 1),
      (∀ k : ℤ, Function.Bijective (rationalChowFlatPullback hU hX p hp 1 dp k)) ∧
      let F := U.X.toSchPseudofunctor
      let P := fun T : Scheme.{0} => (p.left.app ⟨op T⟩).toFunctor
      ∃ c : ∀ T : Scheme.{0}, F.obj ⟨op T⟩ → Γ(T, ⊤)ˣ,
        (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (y : F.obj ⟨op T⟩),
          c T' ((F.map f.op.toLoc).toFunctor.obj y) =
            Units.map f.appTop.hom.toMonoidHom (c T y)) ∧
        (∀ T (y z : F.obj ⟨op T⟩), (y ⟶ z) → c T y = c T z) ∧
        (∀ T (y z : F.obj ⟨op T⟩), c T y = c T z →
          Function.Bijective ((P T).map (X := y) (Y := z))) ∧
        (∀ T (x : X.X.toSchPseudofunctor.obj ⟨op T⟩) (a : Γ(T, ⊤)ˣ),
          ∃ y, (P T).obj y = x ∧ c T y = a) := by
  let V := bundleTotalSpace (W := X) hX.1 b
  obtain ⟨Z, hz, hU, hp, dp, bij⟩ := unitLine_punctured_chow_bijective X hX b
  let U := (Z.openComplement V).1
  let j := (Z.openComplement V).2
  let p := bundleProj (W := X) hX.1 b
  let q : StackOver.Hom U X :=
    Over.homMk (j.left ≫ p.left) (by rw [Category.assoc, Over.w p, Over.w j])
  obtain ⟨c, nat, hom, ff, surj, zero⟩ := unitLine_coordinates X.X
  have mem (T : Scheme.{0}) (y : V.X.toSchPseudofunctor.obj ⟨op T⟩) :
      (Z.openComplementObjects V.X).prop ⟨op T⟩ y ↔ IsUnit (c T y) := by
    rw [isUnit_iff_fieldTests]
    constructor
    · intro hy K _ f h
      exact hy K f ((hz _ _).mpr ((zero _ _).mp ((nat f y).trans h)))
    · intro hy K _ f h
      exact hy K f ((nat f y).symm.trans ((zero _ _).mpr ((hz _ _).mp h)))
  refine ⟨U, q, hU, hp, dp, bij, ?_⟩
  intro F P
  let d : ∀ T : Scheme.{0}, F.obj ⟨op T⟩ → Γ(T, ⊤)ˣ :=
    fun T y => ((mem T y.obj).mp y.property).unit
  refine ⟨d, fun f y => Units.ext (nat f y.obj),
    fun T y z g => Units.ext (hom T y.obj z.obj g.hom), ?_, ?_⟩
  · intro T y z h
    have h' : c T y.obj = c T z.obj := congrArg Units.val h
    obtain ⟨inj, onto⟩ := ff T y.obj z.obj h'
    exact ⟨fun _ _ eq => ObjectProperty.hom_ext _ (inj eq), fun g => by
      obtain ⟨f, hf⟩ := onto g
      exact ⟨ObjectProperty.homMk f, hf⟩⟩
  · intro T x a
    obtain ⟨y, hy, ha⟩ := surj T x a.val
    have hu : IsUnit (c T y) := ha.symm ▸ a.isUnit
    exact ⟨⟨y, (mem T y).mpr hu⟩, hy, Units.ext ha⟩

end HodgeAtoms.Stack
