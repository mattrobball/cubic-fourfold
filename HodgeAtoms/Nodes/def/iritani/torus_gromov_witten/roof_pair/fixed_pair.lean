module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_fixed

public section

open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

universe u

/-- Solve a pair of coupled fixed unit equations by eliminating the first variable. -/
theorem existsUnique_fixedUnitPair_of_field_constancy
    {B : Scheme.{u}}
    (g : ∀ U : Scheme.{u}, (U ⟶ B) → Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ → Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)
    (nat : ∀ {U V : Scheme.{u}} (f : V ⟶ U) (b : U ⟶ B) (t : Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ),
      let m := Units.map f.appTop.hom.toMonoidHom
      g V (f ≫ b) (m t.1, m t.2) = (m (g U b t).1, m (g U b t).2))
    (field : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ B) t,
      g _ b t = g _ b 1) :
    ∃! t, g B (𝟙 B) t = t := by
  have first (U : Scheme.{u}) (b : U ⟶ B) (y : Γ(U, ⊤)ˣ) :
      ∃! x, (g U b (x, y)).1 = x := by
    have h := existsUnique_fixedUnit_of_field_constancy (B := U)
      (fun V a x => (g V (a ≫ b) (x, Units.map a.appTop.hom.toMonoidHom y)).1)
      (by
        intro V W f a x
        rw [Category.assoc]
        have he : Units.map (f ≫ a).appTop.hom.toMonoidHom y =
            Units.map f.appTop.hom.toMonoidHom (Units.map a.appTop.hom.toMonoidHom y) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
          apply Units.ext
          rfl
        rw [he]
        exact congrArg Prod.fst (nat f (a ≫ b) (x, Units.map a.appTop.hom.toMonoidHom y)))
      (by
        intro K inst a t
        exact congrArg Prod.fst ((field K (a ≫ b) _).trans (field K (a ≫ b) _).symm))
    simpa using h
  choose X hX huniq using fun U b y => show ∃ x, (g U b (x, y)).1 = x ∧ ∀ z, (g U b (z, y)).1 = z → z = x from first U b y
  have hn {U V : Scheme.{u}} (f : V ⟶ U) (b : U ⟶ B) (y : Γ(U, ⊤)ˣ) :
      X V (f ≫ b) (Units.map f.appTop.hom.toMonoidHom y) =
        Units.map f.appTop.hom.toMonoidHom (X U b y) := by
    symm
    apply huniq
    simpa only [hX] using congrArg Prod.fst (nat f b (X U b y, y))
  obtain ⟨y, hy, hu⟩ := existsUnique_fixedUnit_of_field_constancy (B := B)
    (fun U b t => (g U b (X U b t, t)).2)
    (by
      intro U V f b t
      rw [hn]
      exact congrArg Prod.snd (nat f b (X U b t, t)))
    (by
      intro K inst b t
      exact congrArg Prod.snd ((field K b _).trans (field K b _).symm))
  refine ⟨(X B (𝟙 B) y, y), Prod.ext (hX _ _ _) hy, ?_⟩
  rintro ⟨a, b⟩ h
  have ha := huniq B (𝟙 B) b a (congrArg Prod.fst h)
  subst a
  exact congrArg (fun t => (X B (𝟙 B) t, t)) (hu b (congrArg Prod.snd h))

end HodgeAtoms
