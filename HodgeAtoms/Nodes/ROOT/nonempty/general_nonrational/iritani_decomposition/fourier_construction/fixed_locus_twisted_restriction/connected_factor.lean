module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Topology.Connected.Clopen
public section
open AlgebraicGeometry CategoryTheory Limits
namespace HodgeAtoms

/-- On a preconnected scheme, factorization through a closed immersion
is global if its inverse image is nonempty and there is a local lift
around every point of that inverse image. -/
theorem bigJFixed_connected_factor {X Y F : Scheme.{0}} [PreconnectedSpace X]
    (i : F ⟶ Y) [IsClosedImmersion i] (f : X ⟶ Y)
    (hit : (f ⁻¹' Set.range i).Nonempty)
    (lift : ∀ x, f x ∈ Set.range i →
      ∃ (V : Scheme.{0}) (u : V ⟶ X), IsOpenImmersion u ∧ x ∈ Set.range u ∧
        ∃ t : V ⟶ F, t ≫ i = u ≫ f) :
    ∃ t : X ⟶ F, t ≫ i = f := by
  have ho : IsOpen (f ⁻¹' Set.range i) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V,u,hu,mem,t,eq⟩ := lift x hx
    refine ⟨Set.range u,?_,u.isOpenEmbedding.isOpen_range,mem⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨t z, congrArg (fun m : V ⟶ Y => m z) eq⟩
  have hc : IsClopen (f ⁻¹' Set.range i) :=
    ⟨i.isClosedEmbedding.isClosed_range.preimage f.continuous,ho⟩
  have all (x : X) : f x ∈ Set.range i := by
    change x ∈ f ⁻¹' Set.range i
    rw [hc.eq_univ hit]
    trivial
  choose V u hu mem t ht using fun x => lift x (all x)
  let C : X.OpenCover := Scheme.Cover.mkOfCovers X V u (fun x => ⟨x,mem x⟩) hu
  let g : ∀ x : C.I₀, C.X x ⟶ F := t
  have hg (x : C.I₀) : g x ≫ i = C.f x ≫ f := ht x
  have eq (x y : C.I₀) :
      pullback.fst (C.f x) (C.f y) ≫ g x = pullback.snd _ _ ≫ g y := by
    apply (cancel_mono i).mp
    rw [Category.assoc,Category.assoc,hg,hg]
    exact pullback.condition_assoc f
  refine ⟨C.glueMorphisms g eq,C.hom_ext _ _ ?_⟩
  intro x
  rw [← Category.assoc,C.ι_glueMorphisms]
  exact hg x
end HodgeAtoms
