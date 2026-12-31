module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.pieces

/-! # Splitting a family of stable maps over an algebraically closed field at a node -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation "Fam(" p "," n ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p n)

/-- **Splitting a family of stable maps at a node.** A family `D` of genus-zero stable maps over the spectrum of an
algebraically closed field, with a non-smooth point `x` of its curve, is glued at `x` from two families of stable maps.
The marks of `D` are distributed over the two pieces by a set `J`; the two pieces can be taken in either order and
their marks numbered in any way. -/
theorem exists_split_of_family {S Y : Scheme.{0}} {sY : Y ⟶ S} [LocallyOfFiniteType sY] {k : ℕ} (D : Fam(sY,k))
    {K : Type} [Field K] [IsAlgClosed K] (hK : D.base.left = Spec (.of K))
    (st : (stableMapObjectProperty sY k).prop ⟨op D.base⟩ D.fiber) (x : D.fiber.of.obj.curve.total)
    (hx : x ∉ D.fiber.of.obj.curve.toBase.smoothLocus) :
    ∃ J : Set (Fin k), ∀ J' : Set (Fin k), J' = J ∨ J' = Jᶜ → ∀ {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
      (e : OneNodeMarks i₁ i₂ ≃ Fin k), (∀ j, e (.inl j) ∈ J') → (∀ j, e (.inr j) ∉ J') →
      ∃ (P₁ : Fam(sY,n₁)) (P₂ : Fam(sY,n₂)) (gl : OneNodeGlued i₁ i₂ e P₁ P₂ D),
        (stableMapObjectProperty sY n₁).prop ⟨op P₁.base⟩ P₁.fiber ∧
        (stableMapObjectProperty sY n₂).prop ⟨op P₂.base⟩ P₂.fiber ∧
        ∀ z, (gl.baseLeft.inv.left ≫ P₁.fiber.of.obj.curve.marking i₁ ≫ gl.left) z = x := by
  obtain ⟨⟨L, _, r⟩, ⟨F, hg⟩⟩ := D
  dsimp only at hK
  subst hK
  obtain ⟨J, hJ⟩ := exists_split_of_stable F st hg x hx
  refine ⟨J, fun J' h n₁ n₂ i₁ i₂ e h₁ h₂ => ?_⟩
  obtain ⟨A, B, hA, hB, sA, sB, a, b, hp, ⟨ha, hb⟩, ⟨ma, mb⟩, ka, kb, hz⟩ := hJ J' h i₁ i₂ e h₁ h₂
  let R : Over S := ⟨Spec (.of K), _, r⟩
  have hp' : ∀ u v : Spec (.of K) ⟶ Spec (.of K), u = 𝟙 _ → v = 𝟙 _ →
      IsPushout (u ≫ A.curve.marking i₁) (v ≫ B.curve.marking i₂) a b := by
    rintro _ _ rfl rfl
    rwa [Category.id_comp, Category.id_comp]
  exact ⟨⟨R, ⟨⟨A, hA⟩⟩⟩, ⟨R, ⟨⟨B, hB⟩⟩⟩,
    { baseLeft := Iso.refl _
      baseRight := Iso.refl _
      left := a
      right := b
      isPushout := hp' _ _ rfl rfl
      left_base := ha.trans (Category.comp_id _).symm
      right_base := hb.trans (Category.comp_id _).symm
      left_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY r) ma)
      right_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY r) mb)
      left_mark := fun t => (ka t).trans (Category.id_comp _).symm
      right_mark := fun t => (kb t).trans (Category.id_comp _).symm }, sA, sB,
    fun z => (congrArg (fun f : Spec (.of K) ⟶ F.curve.total => f z) (Category.id_comp _)).trans (hz z)⟩

end HodgeAtoms
