module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import StacksFrontier.AlgebraicGeometry.Spaces.Coproduct
public import StacksFrontier.CategoryTheory.Sites.CoproductUniversality

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The legs of a coproduct cocone of sheaves of sets on the fppf site of schemes are
monomorphisms: the site has the clopen classifier `⊤ ⊔ ⊤`, and the fibre of the constant
right injection along the left injection is empty. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_mono.algspace_coproduct_mono_sheaf"]
theorem affineSlice_sheafCoproduct_mono {n : ℕ}
    {G : Fin n → Sheaf Scheme.fppfTopology.{u} (Type u)}
    {P : Sheaf Scheme.fppfTopology.{u} (Type u)} (leg : ∀ k, G k ⟶ P)
    (hP : IsColimit (Cofan.mk P leg)) (k : Fin n) : Mono (leg k) := by
  have hempty : ∀ W : Scheme.{u}, IsEmpty ↥(pullback
      (terminal.from W ≫ (coprod.inr : ⊤_ Scheme.{u} ⟶ _))
      (coprod.inl : ⊤_ Scheme.{u} ⟶ _)) := by
    intro W
    refine ⟨fun z => ?_⟩
    have hcond := pullback.condition
      (f := terminal.from W ≫ (coprod.inr : ⊤_ Scheme.{u} ⟶ _))
      (g := (coprod.inl : ⊤_ Scheme.{u} ⟶ _))
    have hz := congrArg (fun m => m z) hcond
    simp only [Scheme.Hom.comp_apply] at hz
    exact Stacks.AlgebraicGeometry.ne_of_isColimit_binaryCofan (coprodIsCoprod _ _)
      (pullback.snd (terminal.from W ≫ (coprod.inr : ⊤_ Scheme.{u} ⟶ _))
        (coprod.inl : ⊤_ Scheme.{u} ⟶ _) z)
      ((terminal.from W) (pullback.fst
        (terminal.from W ≫ (coprod.inr : ⊤_ Scheme.{u} ⟶ _))
        (coprod.inl : ⊤_ Scheme.{u} ⟶ _) z)) hz.symm
  refine Stacks.CategoryTheory.Sheaf.mono_cofan_inj Scheme.fppfTopology.{u}
    (coprod.inl : ⊤_ Scheme.{u} ⟶ _) (𝟙 _) (coprod.inr : ⊤_ Scheme.{u} ⟶ _)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    (fun W => by
      haveI := hempty W
      exact Scheme.bot_mem_grothendieckTopology _) leg hP k

end HodgeAtoms.Stack
