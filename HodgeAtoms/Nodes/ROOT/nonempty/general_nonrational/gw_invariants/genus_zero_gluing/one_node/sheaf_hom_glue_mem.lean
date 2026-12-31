module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- Pulling a covering family of `T` back along the map to `T` determined
by a section of `F` over `W` gives a covering family of `W`. -/
theorem sheafHomGlue_mem_cover {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    {F : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T) (W : Scheme.{u})
    (x : F.obj (op W)) :
    Sieve.ofArrows (fun i => pullback (πF.app (op W) x) (f i))
      (fun i => pullback.fst (πF.app (op W) x) (f i)) ∈ Scheme.fppfTopology W := by
  have heq : Sieve.ofArrows (fun i => pullback (πF.app (op W) x) (f i))
      (fun i => pullback.fst (πF.app (op W) x) (f i)) =
    (Sieve.ofArrows U f).pullback (πF.app (op W) x) := by
    ext Y g
    simp only [Sieve.mem_ofArrows_iff, Sieve.pullback_apply]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨i, h ≫ pullback.snd (πF.app (op W) x) (f i),
        by rw [Category.assoc, pullback.condition, ← Category.assoc]⟩
    · rintro ⟨i, h, hh⟩
      exact ⟨i, pullback.lift g h hh, (pullback.lift_fst _ _ _).symm⟩
  rw [heq]
  exact Scheme.fppfTopology.pullback_stable _ hcover

end HodgeAtoms
