module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Inversion in a groupoid object in schemes is an involution: composing the inversion of G
with itself gives the identity morphism of the arrow scheme R. -/
@[blueprint "finite_groupoid_inverse_involution"]
theorem finite_groupoid_inverse_involution
    {V R : Scheme.{u}}
    (G : AffineSchemeGroupoid V R) :
    G.inverse ≫ G.inverse = 𝟙 R := by
  let k : R ⟶ R := G.inverse ≫ G.inverse
  have hfg : (𝟙 R) ≫ G.target = G.inverse ≫ G.source := by
    simp [G.inverse_source]
  have hgh : G.inverse ≫ G.target = k ≫ G.source := by
    dsimp only [k]
    simp [Category.assoc, G.inverse_source, G.inverse_target]
  have hassoc := G.associativity (𝟙 R) G.inverse k hfg hgh
  have hleft_inner :
      pullback.lift (𝟙 R) G.inverse hfg ≫ G.composition =
        G.source ≫ G.unit := by
    have h := G.left_inverse (𝟙 R)
    simpa [Category.id_comp] using h
  have hright_inner :
      pullback.lift G.inverse k hgh ≫ G.composition =
        G.target ≫ G.unit := by
    have h := G.left_inverse G.inverse
    have h2 : G.inverse ≫ G.source ≫ G.unit = G.target ≫ G.unit := by
      rw [← Category.assoc, G.inverse_source]
    dsimp only [k] at h ⊢
    rw [h2] at h
    exact h
  have hdouble_source : k ≫ G.source = G.source := by
    dsimp only [k]
    calc
      (G.inverse ≫ G.inverse) ≫ G.source =
          G.inverse ≫ (G.inverse ≫ G.source) := by rw [Category.assoc]
      _ = G.inverse ≫ G.target := by rw [G.inverse_source]
      _ = G.source := by rw [G.inverse_target]
  have hdouble_unit : k ≫ G.source ≫ G.unit = G.source ≫ G.unit := by
    simpa only [Category.assoc] using
      congrArg (fun g => g ≫ G.unit) hdouble_source
  have hleft_outer :
      pullback.lift (G.source ≫ G.unit) k
          (by simp [Category.assoc, G.unit_target, hdouble_source]) ≫
          G.composition = k := by
    simpa only [hdouble_unit] using G.left_unit k
  have hright_outer :
      pullback.lift (𝟙 R) (G.target ≫ G.unit)
          (by simp [Category.assoc, G.unit_source]) ≫ G.composition = 𝟙 R := by
    have h := G.right_unit (𝟙 R)
    simpa [Category.id_comp] using h
  simp only [hleft_inner, hright_inner, hleft_outer, hright_outer] at hassoc
  simpa [k] using hassoc

end HodgeAtoms.Stack
