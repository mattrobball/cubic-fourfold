module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.BigJAssembly

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- A morphism factored into distinguished triangles whose listed fibres
are all zero is an isomorphism. -/
theorem TrianglePath.isIso_of_isZero {L : List C} {X Y : C} {f : X ⟶ Y}
    (h : TrianglePath L f) (hL : ∀ A ∈ L, IsZero A) : IsIso f := by
  induction h with
  | nil e => infer_instance
  | @cons L L₀ X Y Z l s d r tri tail ih =>
    have h1 : IsIso s :=
      (Triangle.isZero₁_iff_isIso₂ _ tri).1 (hL L (List.mem_cons_self))
    have h2 : IsIso r := ih fun A hA => hL A (List.mem_cons_of_mem _ hA)
    infer_instance

end HodgeAtoms.BigJAssembly
