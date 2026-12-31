module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w

namespace CategoryTheory.Sheaf

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Restriction of scalars along a morphism of ring sheaves on one site detects and preserves
acyclicity of cochain complexes. -/
@[blueprint "pushforward_id_acyclic_iff"]
theorem pushforwardId_acyclic_iff {S T : Sheaf K RingCat.{w}}
    (α : T ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj S)
    [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).PreservesZeroMorphisms]
    (A : CochainComplex (SheafOfModules.{w} S) ℤ) :
    (((SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A).Acyclic ↔ A.Acyclic := by
  let U := SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
  have e : U ⋙ SheafOfModules.toSheaf T ≅ SheafOfModules.toSheaf S :=
    NatIso.ofComponents
      (fun M =>
        { hom := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => by simp; rfl }⟩
          inv := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => by simp; rfl }⟩
          hom_inv_id := by ext; rfl
          inv_hom_id := by ext; rfl })
      (fun _ => by ext; rfl)
  have key : ∀ i, ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).ExactAt i ↔ A.ExactAt i := by
    intro i
    change ((A.sc i).map U).Exact ↔ (A.sc i).Exact
    rw [← ((A.sc i).map U).exact_map_iff_of_faithful (SheafOfModules.toSheaf T),
      ← (A.sc i).exact_map_iff_of_faithful (SheafOfModules.toSheaf S)]
    exact ShortComplex.exact_iff_of_iso ((A.sc i).mapNatIso e)
  exact forall_congr' key

end CategoryTheory.Sheaf
