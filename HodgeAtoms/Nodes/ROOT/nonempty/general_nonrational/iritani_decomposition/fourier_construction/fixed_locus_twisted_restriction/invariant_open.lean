module
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Algebra.Group.Units.Hom
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Intersect the translates of an affine neighbourhood of a fixed
point, and restrict the group action to the resulting affine scheme. -/
theorem bigJFixed_invariant_open {S : Scheme.{0}} (Y : Over S) [Y.left.IsSeparated]
    {G : Type} [Group G] [Finite G] (σ : G →* Aut Y)
    (y : Y.left) (hy : ∀ g, (σ g).asIso.hom.left y = y) :
    ∃ (U : Y.left.Opens) (ρ : G →* Aut U.toScheme), IsAffineOpen U ∧ y ∈ U ∧
      ∀ g, (ρ g).asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom.left := by
  obtain ⟨_,⟨V,hV,rfl⟩,hv,_⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  let a := fun g => (σ g).asIso.hom.left
  have mul (g h : G) : a (g*h) = a h ≫ a g := by
    unfold a
    rw [map_mul]
    rfl
  let U := ⨅ g : G, a g ⁻¹ᵁ V
  have aff : IsAffineOpen U := by
    refine IsAffineOpen.iInf fun g => ?_
    have : IsIso (a g) := ((Over.forget S).mapIso (σ g).asIso).isIso_hom
    exact hV.preimage (a g)
  have mem (z : Y.left) : z ∈ U ↔ ∀ g, a g z ∈ V := by
    change z ∈ (U : Set Y.left) ↔ _
    unfold U
    rw [TopologicalSpace.Opens.coe_iInf,Set.mem_iInter]
    rfl
  have stab (g : G) : Set.range (U.ι ≫ a g) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : U.ι x ∈ U := by
      change U.ι x ∈ (U : Set Y.left)
      rw [← U.range_ι]
      exact ⟨x,rfl⟩
    apply (mem _).mpr
    intro h
    have h' := (mem _).mp hx (h*g)
    rw [mul] at h'
    exact h'
  let b := fun g => IsOpenImmersion.lift U.ι (U.ι ≫ a g) (stab g)
  have fac (g : G) : b g ≫ U.ι = U.ι ≫ a g := IsOpenImmersion.lift_fac _ _ _
  let τ : G →* End U.toScheme :=
    { toFun := fun g => End.of (b g)
      map_one' := by
        apply End.ext
        apply (cancel_mono U.ι).mp
        change b 1 ≫ U.ι = 𝟙 _ ≫ U.ι
        have one : a 1 = 𝟙 _ := by unfold a; rw [map_one]; rfl
        rw [fac,one,Category.comp_id,Category.id_comp]
      map_mul' := by
        intro g h
        apply End.ext
        apply (cancel_mono U.ι).mp
        change b (g*h) ≫ U.ι = (b h ≫ b g) ≫ U.ι
        rw [fac,mul,Category.assoc,fac,← Category.assoc (b h),fac,Category.assoc] }
  refine ⟨(U),(Aut.unitsEndEquivAut _).toMonoidHom.comp τ.toHomUnits,aff,(mem y).mpr ?_,fac⟩
  intro g
  unfold a
  rwa [hy]
end HodgeAtoms
