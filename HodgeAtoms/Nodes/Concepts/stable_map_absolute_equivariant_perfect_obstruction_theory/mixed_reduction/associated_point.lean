module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor

public section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The two evaluations obtained by lifting the same associated-bundle
point along sections related by a group element differ by that element. -/
theorem associatedChartPointTransport {S : Scheme.{0}} {G U X B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] γ[G,X] π Y cover)
    {W : Over S} (g : W ⟶ G) (u : W ⟶ U) (x : W ⟶ X)
    (j k : W.left ⟶ (U ⊗ X).left)
    (hu : j ≫ (fst U X).left = u.left) (hx : j ≫ (snd U X).left = x.left)
    (hv : k ≫ (fst U X).left = (g • u).left) (he : k ≫ cover.left = j ≫ cover.left) :
    k ≫ (snd U X).left = (g • x).left := by
  obtain ⟨hp, hi⟩ := (isAlgebraicAssociatedBundle_iff ..).mp h
  let a : W ⟶ U ⊗ X := Over.homMk j (by rw [← (fst U X).w, ← Category.assoc, hu, u.w])
  let b : W ⟶ U ⊗ X := Over.homMk k (by rw [← (fst U X).w, ← Category.assoc, hv, Over.w])
  have ha : a ≫ fst U X = u := by ext; exact hu
  have hb : a ≫ snd U X = x := by ext; exact hx
  have eq : b = lift g a ≫ lift (G ◁ fst U X ≫ γ[G,U]) (G ◁ snd U X ≫ γ[G,X]) := by
    apply hp.hom_ext
    · rw [Category.assoc, hi, ← Category.assoc, lift_snd]
      ext
      exact he
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_whiskerLeft, ha]
      ext
      exact hv
  change (b ≫ snd U X).left = _
  rw [eq, Category.assoc, lift_snd, ← Category.assoc, lift_whiskerLeft, hb]
  rfl

end HodgeAtoms
