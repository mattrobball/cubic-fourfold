module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A map to a product over the thickening restricts to an isomorphism over
the section if its projection to the original factor is an isomorphism there. -/
theorem seidelRedProjection {X D S P : Scheme.{0}}
    (σ : D ⟶ S) (r : S ⟶ D) (hr : r ≫ σ = 𝟙 S)
    (p : P ⟶ S) (q : X ⟶ D) (f : X ⟶ pullback σ p)
    (hf : f ≫ pullback.fst σ p = q)
    (hi : IsIso (pullback.fst q r ≫ f ≫ pullback.snd σ p)) :
    IsIso (pullback.map q r (pullback.fst σ p) r f (𝟙 _) (𝟙 _)
      (by rw [hf, Category.comp_id]) (by simp)) := by
  let g := pullback.map q r (pullback.fst σ p) r f (𝟙 _) (𝟙 _)
      (by rw [hf, Category.comp_id]) (by simp)
  let a := pullback.fst (pullback.fst σ p) r ≫ pullback.snd σ p
  have sq := (IsPullback.of_hasPullback (pullback.fst σ p) r).paste_horiz
    (IsPullback.of_hasPullback σ p).flip
  rw [hr] at sq
  have ha : IsIso a := sq.isIso_fst_of_isIso inferInstance
  have hg : g ≫ a = pullback.fst q r ≫ f ≫ pullback.snd σ p := by
    simp [g, a]
  have hga : IsIso (g ≫ a) := by rw [hg]; exact hi
  change IsIso g
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
    (inferInstance : IsIso ((g ≫ a) ≫ inv a))

end HodgeAtoms
