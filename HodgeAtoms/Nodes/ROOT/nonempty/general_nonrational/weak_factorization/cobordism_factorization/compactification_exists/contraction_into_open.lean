module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
import Hironaka.Scheme.BlowUp.BlowUpMapSquare
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The points of `A × T` lie over the points of `A`: if two morphisms `j` and `z` to `A` cover `A`,
their products with `T` cover `A × T`. -/
theorem range_whiskerRight_union {S : Scheme.{u}} {G Z A : Over S} (T : Over S) (j : G ⟶ A)
    (z : Z ⟶ A) (hcov : Set.range j.left ∪ Set.range z.left = Set.univ) :
    Set.range (j ▷ T).left ∪ Set.range (z ▷ T).left = Set.univ := by
  have key : ∀ {B : Over S} (b : B ⟶ A),
      Set.range (b ▷ T).left = (fst A T).left ⁻¹' Set.range b.left := by
    intro B b
    have hsq : IsPullback (b ▷ T) (fst B T) (fst A T) b :=
      IsPullback.of_isLimit' ⟨(whiskerRight_fst b T)⟩
        (PullbackCone.IsLimit.mk _
          (fun s => lift s.snd (s.fst ≫ snd A T))
          (fun s => by
            ext1
            · simpa using s.condition.symm
            · simp)
          (fun s => by simp)
          (fun s m h1 h2 => by
            ext1
            · simpa using h2
            · simp [← h1]))
    exact range_fst_of_isPullback (hsq.map (Over.forget S))
  rw [key j, key z, ← Set.preimage_union, hcov, Set.preimage_univ]

/-- Let `k : L ⟶ Z` be an equivariant open immersion and let `c : A × L ⟶ Z` extend the action map of
`L` from `G` to `A = G ∪ {0}`, with value at `0` a retraction followed by a section into `L`. Then
`c` has values in `L`. -/
@[blueprint "contraction_into_open"]
theorem exists_contraction_into_open {S : Scheme.{u}} {G A L Z X : Over S} [GrpObj G]
    [ModObj G L] [ModObj G Z] (k : L ⟶ Z) [IsModHom G k] [IsOpenImmersion k.left]
    (j : G ⟶ A) (z : 𝟙_ (Over S) ⟶ A)
    (hcov : Set.range j.left ∪ Set.range z.left = Set.univ) (c : A ⊗ L ⟶ Z)
    (hc : j ▷ L ≫ c = G ◁ k ≫ γ[G, Z]) (p : L ⟶ X) (s : X ⟶ L)
    (h0 : ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ≫ k) :
    ∃ c' : A ⊗ L ⟶ L, c' ≫ k = c ∧ j ▷ L ≫ c' = γ[G, L] ∧
      ((λ_ L).inv ≫ z ▷ L) ≫ c' = p ≫ s := by
  have hk : γ[G, L] ≫ k = (G ◁ k) ≫ γ[G, Z] := IsModHom.smul_hom
  have hc' : j ▷ L ≫ c = γ[G, L] ≫ k := by rw [hc, hk]
  have h0' : z ▷ L ≫ c = ((λ_ L).hom ≫ p ≫ s) ≫ k := by
    rw [Category.assoc, Category.assoc, ← h0, Category.assoc, Iso.hom_inv_id_assoc]
  have hrange : Set.range c.left ⊆ Set.range k.left := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Set.range (j ▷ L).left ∪ Set.range (z ▷ L).left := by
      rw [range_whiskerRight_union L j z hcov]; trivial
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(γ[G, L]).left y,
        (congrArg (fun q : G ⊗ L ⟶ Z => q.left y) hc').symm⟩
    · exact ⟨((λ_ L).hom ≫ p ≫ s).left y,
        (congrArg (fun q : 𝟙_ (Over S) ⊗ L ⟶ Z => q.left y) h0').symm⟩
  let c' : A ⊗ L ⟶ L := Over.homMk (IsOpenImmersion.lift k.left c.left hrange) (by
    rw [← Over.w k, IsOpenImmersion.lift_fac_assoc, Over.w c])
  have h : c' ≫ k = c := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hm : ∀ {T : Over S} (a b : T ⟶ L), a ≫ k = b ≫ k → a = b := by
    intro T a b hab
    apply Over.OverMorphism.ext
    rw [← cancel_mono k.left]
    exact congrArg CommaMorphism.left hab
  refine ⟨c', h, hm _ _ ?_, hm _ _ ?_⟩
  · rw [Category.assoc, h, hc']
  · rw [Category.assoc, h, h0, Category.assoc]

end HodgeAtoms
