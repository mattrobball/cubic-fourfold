module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_trace_tensor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api

public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Compare the actual obstruction arrows of two curves over the same base using
the projection-compatible comparison of their tensor pushforwards. -/
theorem universalCotangentMorphismComposite_contraction
    {P Q M : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P M)
    (q : StackInGroupoids.Hom Q M) (ρ : StackInGroupoids.Hom P Q)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hM : IsDeligneMumford M)
    (A H W : D[Q]) (A' K W' : D[P]) (B : D[M])
    (d : A ⟶ W) (d' : A' ⟶ W')
    (c : (dmStackDerivedPullback q hM hQ).obj B ⟶ W)
    (c' : (dmStackDerivedPullback p hM hP).obj B ⟶ W')
    [IsIso c] [IsIso c']
    (t : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)).obj H ⟶ 𝟙_ D[M])
    (s : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)).obj K ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[Q])
      (inducedEtaleRingedToposMorphism q hM hQ)).1 H B)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[P])
      (inducedEtaleRingedToposMorphism p hM hP)).1 K B)] :
    let F := dmStackDerivedPullback ρ hQ hP
    let Rq := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)
    let Rp := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)
    let V := (dmStackDerivedPullback q hM hQ).obj B
    let V' := (dmStackDerivedPullback p hM hP).obj B
    let γ := (canonicalProjectionMorphism (Ret[M]) (Ret[Q])
      (inducedEtaleRingedToposMorphism q hM hQ)).1 H B
    let γ' := (canonicalProjectionMorphism (Ret[M]) (Ret[P])
      (inducedEtaleRingedToposMorphism p hM hP)).1 K B
    ∀ (i : A' ≅ F.obj A) (l : F.obj W ⟶ W') (m : F.obj V ⟶ V'),
      i.hom ≫ F.map d ≫ l = d' → F.map c ≫ l = m ≫ c' →
      ∀ (b : Rq.obj H ⟶ Rp.obj K), b ≫ s = t →
      ∀ (δ : ∀ Z : D[Q], Rq.obj (H ⊗ Z) ⟶ Rp.obj (K ⊗ F.obj Z)),
        (∀ {Z Z' : D[Q]} (f : Z ⟶ Z'),
          Rq.map (H ◁ f) ≫ δ Z' = δ Z ≫ Rp.map (K ◁ F.map f)) →
        γ ≫ δ V ≫ Rp.map (K ◁ m) = (b ▷ B) ≫ γ' → IsIso (δ A) →
        ∃ j : Rq.obj (A ⊗ H) ≅ Rp.obj (A' ⊗ K),
          j.hom ≫ universalCotangentMorphismComposite p hP hM A' K W' B d' c' s =
            universalCotangentMorphismComposite q hQ hM A H W B d c t := by
  intro F Rq Rp V V' γ γ' i l m hd hc b ht δ nat proj hδ
  obtain ⟨j, hj⟩ := traceTensorComparison_contraction F Rq Rp B d d' c c'
    i l m hd hc γ γ' t s b ht δ nat proj hδ
  refine ⟨j, ?_⟩
  rw [universalCotangentMorphismComposite_eq p hP hM A' K W' B d' c' s hγ',
    universalCotangentMorphismComposite_eq q hQ hM A H W B d c t hγ]
  exact hj

end HodgeAtoms.Stack
