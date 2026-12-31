module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_square

public section
open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] smallEtaleHasDerivedCategory

open DerivedCategory.HomologySequence

/-- The commuting absolute obstruction square is distinguished for a two-term
source when the shifted base cotangent has vanishing degree minus two. -/
theorem distinguishedSquare_of_absolute
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF))
    (abs : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    (hz : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj (trans.pullback⟦(1 : ℤ)⟧)))
    (hk : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
      abs.homotopyFiber.fiber)) :
    ∃ d : rel.presentation.cotangentObject hX hB ⟶ abs.homotopyFiber.fiber⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift abs.homotopyFiber.inclusion abs.morphism)
        (biprod.desc rel.morphism
          (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS))) d ∈ distTriang _ := by
  let r := relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
  obtain ⟨V, v, d, hv⟩ := distinguished_cocone_triangle₁ (biprod.desc rel.morphism (-r))
  let i := v ≫ biprod.fst
  let a := v ≫ biprod.snd
  have hv' : biprod.lift i a = v := by ext <;> simp [i, a]
  have hs := hv
  rw [← hv'] at hs
  obtain ⟨A, e, he, _, ha, _⟩ :=
    stableMapAbsolute_of_fibreSquare g h f hf hX hB hS rel pF trans i a d hs
  have hzero : biprod.lift abs.homotopyFiber.inclusion abs.morphism ≫
      biprod.desc rel.morphism (-r) = 0 := by
    simp [biprod.lift_desc, r, abs.comm_changeBase]
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ hv _ hzero
  change biprod.lift abs.homotopyFiber.inclusion abs.morphism = t ≫ v at ht
  have hi : t ≫ i = abs.homotopyFiber.inclusion := by
    rw [show i = v ≫ biprod.fst from rfl, ← Category.assoc, ← ht, biprod.lift_fst]
  have hu : t ≫ a = abs.morphism := by
    rw [show a = v ≫ biprod.snd from rfl, ← Category.assoc, ← ht, biprod.lift_snd]
  obtain ⟨k, hk₁, hk₃⟩ := complete_distinguished_triangle_morphism₁ _ _
    abs.homotopyFiber.distinguished A.homotopyFiber.distinguished (𝟙 _) (𝟙 _) (by simp)
  have hki : IsIso k :=
    isIso₁_of_isIso₂₃ (Triangle.homMk _ _ k (𝟙 _) (𝟙 _) hk₁ (by simp) hk₃)
      abs.homotopyFiber.distinguished A.homotopyFiber.distinguished
      (by change IsIso (𝟙 (DerivedCategory.Q.obj rel.resolution)); infer_instance)
      (by change IsIso (𝟙 (trans.pullback⟦(1 : ℤ)⟧)); infer_instance)
  change abs.homotopyFiber.inclusion ≫ 𝟙 _ = k ≫ A.homotopyFiber.inclusion at hk₁
  rw [Category.comp_id] at hk₁
  have hiso : IsIso t := by
    apply (DerivedCategory.isIso_iff _ t).mpr
    intro n
    by_cases h : n = 0
    · subst n
      have := abs.isoH0
      have : IsIso ((DerivedCategory.homologyFunctor _ 0).map t ≫
          (DerivedCategory.homologyFunctor _ 0).map a) := by
        rw [← Functor.map_comp, hu]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctor _ 0).map a)
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) n
    have eq : H.map t = H.map (k ≫ e.inv) := by
      by_cases hn : n = -1
      · have hm : Mono (H.map i) := by
          rw [← he, H.map_comp]
          have hm' : Mono (H.map A.homotopyFiber.inclusion) := by
            dsimp only [H]
            rw [hn]
            exact (mono_homologyMap_mor₁_iff _ A.homotopyFiber.distinguished (-2) (-1)).2
              ((epi_homologyMap_mor₂_iff _ A.homotopyFiber.distinguished (-2) (-1)).1
                (hz.epi _))
          infer_instance
        rw [← cancel_mono (H.map i), ← H.map_comp, ← H.map_comp, hi, hk₁, ← he,
          Category.assoc, Iso.inv_hom_id_assoc]
      exact (hk n hn h).eq_of_src _ _
    change IsIso (H.map t)
    rw [eq]
    infer_instance
  refine ⟨d ≫ (inv t)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hv _ ?_⟩
  refine Triangle.isoMk _ _ (asIso t) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simpa using ht
  · simp [r]
  · simp

end HodgeAtoms.Stack
