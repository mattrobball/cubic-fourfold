module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public noncomputable section

open CategoryTheory Pretriangulated Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Triangulated uniqueness of homotopy-fiber absolute obstruction theories in a derived category:
given two homotopy-fiber triangles `Fᵢ → Eᵢ → Pᵢ → Fᵢ[1]` with morphisms `φᵢ : Fᵢ → Lᵢ` to
transitivity triangles `Rᵢ → Pᵢ → Lᵢ[1] → Rᵢ[1]` (where the third arrow of the second transitivity
triangle is `-c₂[1]`), comparison isomorphisms `eE, eP, eR, eL` intertwining the relative arrows
and transitivity maps, `H⁰(φ₁)` and `H⁰(φ₂)` isomorphisms, `H⁻²(P₂) = 0`, and `H^k(F₁) = H^k(F₂) = 0`
for `k ∉ {-1, 0}`, there exists an isomorphism `θ : F₁ ≅ F₂` intertwining `φ₁, φ₂` and `i₁, i₂`. -/
theorem derivedCategory_homotopyFiber_iso_of_transitivity
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {F₁ F₂ E₁ E₂ P₁ P₂ R₁ R₂ L₁ L₂ : DerivedCategory C}
    {i₁ : F₁ ⟶ E₁} {r₁ : E₁ ⟶ R₁} {t₁ : R₁ ⟶ P₁} {o₁ : P₁ ⟶ F₁⟦(1 : ℤ)⟧}
    {c₁ : L₁ ⟶ R₁} {φ₁ : F₁ ⟶ L₁}
    {i₂ : F₂ ⟶ E₂} {r₂ : E₂ ⟶ R₂} {t₂ : R₂ ⟶ P₂} {o₂ : P₂ ⟶ F₂⟦(1 : ℤ)⟧}
    {m₂ : P₂ ⟶ L₂⟦(1 : ℤ)⟧} {b₂ : L₂⟦(1 : ℤ)⟧ ⟶ R₂⟦(1 : ℤ)⟧} {c₂ : L₂ ⟶ R₂}
    {φ₂ : F₂ ⟶ L₂}
    (hT₁ : Triangle.mk i₁ (r₁ ≫ t₁) o₁ ∈ distTriang (DerivedCategory C))
    (hT₂ : Triangle.mk i₂ (r₂ ≫ t₂) o₂ ∈ distTriang (DerivedCategory C))
    (hS₂ : Triangle.mk t₂ m₂ b₂ ∈ distTriang (DerivedCategory C))
    (hb₂ : b₂ = -((shiftFunctor (DerivedCategory C) (1 : ℤ)).map c₂))
    (hφ₁c : φ₁ ≫ c₁ = i₁ ≫ r₁)
    (hφ₂c : φ₂ ≫ c₂ = i₂ ≫ r₂)
    (hφ₂o : o₂ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map φ₂ = m₂)
    (hIso₁ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ₁))
    (hIso₂ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ₂))
    (eE : E₁ ≅ E₂) (eP : P₁ ≅ P₂) (eR : R₁ ≅ R₂) (eL : L₁ ≅ L₂)
    (hr : r₁ ≫ eR.hom = eE.hom ≫ r₂)
    (ht : t₁ ≫ eP.hom = eR.hom ≫ t₂)
    (hc : c₁ ≫ eR.hom = eL.hom ≫ c₂)
    (hP2 : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj P₂))
    (hF1_out : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C k).obj F₁))
    (hF2_out : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C k).obj F₂)) :
    ∃ θ : F₁ ≅ F₂, θ.hom ≫ φ₂ = φ₁ ≫ eL.hom ∧ θ.hom ≫ i₂ = i₁ ≫ eE.hom := by
  let T₁ : Triangle (DerivedCategory C) := Triangle.mk i₁ (r₁ ≫ t₁) o₁
  let T₂ : Triangle (DerivedCategory C) := Triangle.mk i₂ (r₂ ≫ t₂) o₂
  let S₂ : Triangle (DerivedCategory C) := Triangle.mk t₂ m₂ b₂
  have hcomm₂ : T₁.mor₂ ≫ eP.hom = eE.hom ≫ T₂.mor₂ := by
    change (r₁ ≫ t₁) ≫ eP.hom = eE.hom ≫ (r₂ ≫ t₂)
    rw [Category.assoc, ht, ← Category.assoc, hr, Category.assoc]
  obtain ⟨ψ₀, hψ₁, hψ₃⟩ :=
    Pretriangulated.complete_distinguished_triangle_morphism₁ T₁ T₂ hT₁ hT₂ eE.hom eP.hom hcomm₂
  let ψ : F₁ ⟶ F₂ := ψ₀
  have hψ₁' : i₁ ≫ eE.hom = ψ ≫ i₂ := hψ₁
  let Φ : T₁ ⟶ T₂ :=
    { hom₁ := ψ
      hom₂ := eE.hom
      hom₃ := eP.hom
      comm₁ := hψ₁
      comm₂ := hcomm₂
      comm₃ := hψ₃ }
  have hψIso : IsIso ψ :=
    Pretriangulated.isIso₁_of_isIso₂₃ Φ hT₁ hT₂ inferInstance inferInstance
  -- Measure the error `δ : F₁ ⟶ L₂` and lift `δ[1]` through the second transitivity triangle `S₂`.
  let δ : F₁ ⟶ L₂ := φ₁ ≫ eL.hom - ψ ≫ φ₂
  have hδc : δ ≫ c₂ = 0 := by
    dsimp only [δ]
    rw [Preadditive.sub_comp, Category.assoc, ← hc, ← Category.assoc, hφ₁c, Category.assoc, hr,
      ← Category.assoc, hψ₁', Category.assoc, ← hφ₂c, Category.assoc, sub_self]
  have hδb : (shiftFunctor (DerivedCategory C) (1 : ℤ)).map δ ≫ b₂ = 0 := by
    rw [hb₂, Preadditive.comp_neg, ← Functor.map_comp, hδc, Functor.map_zero, neg_zero]
  obtain ⟨γ, hγ⟩ :=
    Pretriangulated.Triangle.coyoneda_exact₃ S₂ hS₂
      ((shiftFunctor (DerivedCategory C) (1 : ℤ)).map δ) hδb
  -- Pull `γ ≫ o₂ : F₁[1] ⟶ F₂[1]` back along `shiftFunctor _ 1`.
  let β : F₁ ⟶ F₂ := (shiftFunctor (DerivedCategory C) (1 : ℤ)).preimage (γ ≫ o₂)
  have hβ_map : (shiftFunctor (DerivedCategory C) (1 : ℤ)).map β = γ ≫ o₂ :=
    Functor.map_preimage _ _
  have hβφ : β ≫ φ₂ = δ := by
    apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
    rw [Functor.map_comp, hβ_map, Category.assoc, hφ₂o]
    exact hγ.symm
  have hβi : β ≫ i₂ = 0 := by
    apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
    rw [Functor.map_comp, hβ_map, Category.assoc, Functor.map_zero]
    have hzero : o₂ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map i₂ = 0 :=
      Pretriangulated.comp_distTriang_mor_zero₃₁ T₂ hT₂
    rw [hzero, Limits.comp_zero]
  let θ : F₁ ⟶ F₂ := ψ + β
  have hθφ : θ ≫ φ₂ = φ₁ ≫ eL.hom := by
    dsimp only [θ]
    rw [Preadditive.add_comp, hβφ]
    dsimp only [δ]
    exact add_sub_cancel _ _
  have hθi : θ ≫ i₂ = i₁ ≫ eE.hom := by
    dsimp only [θ]
    rw [Preadditive.add_comp, hβi, add_zero, ← hψ₁']
  have hθIso : IsIso θ := by
    rw [DerivedCategory.isIso_iff]
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := congrArg (DerivedCategory.homologyFunctor C 0).map hθφ
      simp only [Functor.map_comp] at h0
      have heq : (DerivedCategory.homologyFunctor C 0).map θ =
          (DerivedCategory.homologyFunctor C 0).map φ₁ ≫
            (DerivedCategory.homologyFunctor C 0).map eL.hom ≫
            inv ((DerivedCategory.homologyFunctor C 0).map φ₂) := by
        rw [← Category.assoc, ← h0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [heq]
      infer_instance
    · by_cases hk1 : k = -1
      · subst hk1
        have hex := DerivedCategory.HomologySequence.exact₁ T₂ hT₂ (-2) (-1) (by omega)
        have hδ0 : DerivedCategory.HomologySequence.δ T₂ (-2) (-1) (by omega) = 0 :=
          hP2.eq_of_src _ _
        have hmono : Mono ((DerivedCategory.homologyFunctor C (-1)).map i₂) :=
          hex.mono_g_iff.mpr hδ0
        have hcomp : (DerivedCategory.homologyFunctor C (-1)).map θ ≫
              (DerivedCategory.homologyFunctor C (-1)).map i₂ =
            (DerivedCategory.homologyFunctor C (-1)).map ψ ≫
              (DerivedCategory.homologyFunctor C (-1)).map i₂ := by
          rw [← Functor.map_comp, ← Functor.map_comp, hθi, hψ₁']
        have heq : (DerivedCategory.homologyFunctor C (-1)).map θ =
            (DerivedCategory.homologyFunctor C (-1)).map ψ :=
          (cancel_mono ((DerivedCategory.homologyFunctor C (-1)).map i₂)).mp hcomp
        rw [heq]
        infer_instance
      · have hz1 := hF1_out k hk0 hk1
        have hz2 := hF2_out k hk0 hk1
        have heq : (DerivedCategory.homologyFunctor C k).map θ = (hz1.iso hz2).hom :=
          hz1.eq_of_src _ _
        rw [heq]
        infer_instance
  exact ⟨asIso θ, hθφ, hθi⟩

/-- The global two-term resolution of a `RelativePerfectObstructionTheory` has vanishing homology
outside degrees `-1` and `0`. -/
theorem RelativePerfectObstructionTheory.isZero_homology_of_ne
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY)
    (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor _ k).obj (DerivedCategory.Q.obj E.resolution)) := by
  have := E.boundedBelow
  have := E.boundedAbove
  have hX0 : IsZero (E.resolution.X k) := by
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact E.resolution.isZero_of_isStrictlyGE (-1) k hlt
    · exact E.resolution.isZero_of_isStrictlyLE 0 k (by omega)
  have hex : E.resolution.ExactAt k :=
    ShortComplex.exact_of_isZero_X₂ _ hX0
  have hhom0 : IsZero (E.resolution.homology k) := hex.isZero_homology
  exact IsZero.of_iso hhom0 ((DerivedCategory.homologyFunctorFactors _ k).app E.resolution)

/-- Uniqueness of `StableMapAbsoluteObstructionTheory`: given two absolute obstruction theories
for the same composite `f = g ≫ h`, comparison isomorphisms between their relative obstruction
theories and cotangent-transitivity data, `H⁻¹(trans₂.pullback) = 0`, and vanishing homology of
both homotopy fibers outside `{-1, 0}`, there exists an isomorphism between their homotopy fibers
intertwining both their absolute obstruction arrows and their inclusions into the relative
obstruction theories. -/
theorem stableMapAbsoluteObstructionTheory_iso
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel₁ rel₂ : RelativePerfectObstructionTheory g hX hB)
    (pF₁ pF₂ : RelativeDmCotangentPresentation f)
    (trans₁ : StackCotangentTransitivityForComposite g h hX hB hS rel₁.presentation (hf ▸ pF₁))
    (trans₂ : StackCotangentTransitivityForComposite g h hX hB hS rel₂.presentation (hf ▸ pF₂))
    (abs₁ : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel₁ pF₁ trans₁)
    (abs₂ : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel₂ pF₂ trans₂)
    (eRel : DerivedCategory.Q.obj rel₁.resolution ≅ DerivedCategory.Q.obj rel₂.resolution)
    (ePull : trans₁.pullback ≅ trans₂.pullback)
    (eCotG : rel₁.presentation.cotangentObject hX hB ≅ rel₂.presentation.cotangentObject hX hB)
    (eCotF : (hf ▸ pF₁ : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS ≅
      (hf ▸ pF₂ : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (hrel : rel₁.morphism ≫ eCotG.hom = eRel.hom ≫ rel₂.morphism)
    (htrans : trans₁.transitivity ≫ (shiftFunctor _ (1 : ℤ)).map ePull.hom =
      eCotG.hom ≫ trans₂.transitivity)
    (hchange : relativeDmCotangentChangeBaseMap h _ trans₁.chartComparison hX hB hS ≫ eCotG.hom =
      eCotF.hom ≫ relativeDmCotangentChangeBaseMap h _ trans₂.chartComparison hX hB hS)
    (hPull2 : IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj trans₂.pullback))
    (hF1_out : ∀ k : ℤ, k ≠ 0 → k ≠ -1 →
      IsZero ((DerivedCategory.homologyFunctor _ k).obj abs₁.homotopyFiber.fiber))
    (hF2_out : ∀ k : ℤ, k ≠ 0 → k ≠ -1 →
      IsZero ((DerivedCategory.homologyFunctor _ k).obj abs₂.homotopyFiber.fiber)) :
    ∃ θ : abs₁.homotopyFiber.fiber ≅ abs₂.homotopyFiber.fiber,
      θ.hom ≫ abs₂.morphism = abs₁.morphism ≫ eCotF.hom ∧
      θ.hom ≫ abs₂.homotopyFiber.inclusion = abs₁.homotopyFiber.inclusion ≫ eRel.hom := by
  have hP2 : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj (trans₂.pullback⟦(1 : ℤ)⟧)) := by
    let eShift := ((DerivedCategory.homologyFunctor _ 0).shiftIso (1 : ℤ) (-2) (-1)
      (by omega)).app trans₂.pullback
    have he1 : ((DerivedCategory.homologyFunctor _ 0).shift (-2)).obj (trans₂.pullback⟦(1 : ℤ)⟧) =
        (DerivedCategory.homologyFunctor _ (-2)).obj (trans₂.pullback⟦(1 : ℤ)⟧) := by
      rw [DerivedCategory.shift_homologyFunctor]
    have he2 : ((DerivedCategory.homologyFunctor _ 0).shift (-1)).obj trans₂.pullback =
        (DerivedCategory.homologyFunctor _ (-1)).obj trans₂.pullback := by
      rw [DerivedCategory.shift_homologyFunctor]
    exact IsZero.of_iso hPull2 ((eqToIso he1.symm).trans (eShift.trans (eqToIso he2)))
  exact derivedCategory_homotopyFiber_iso_of_transitivity
    abs₁.homotopyFiber.distinguished
    abs₂.homotopyFiber.distinguished
    trans₂.distinguished
    trans₂.boundary_eq
    abs₁.comm_changeBase
    abs₂.comm_changeBase
    abs₂.comm_out
    abs₁.isoH0
    abs₂.isoH0
    eRel
    ((shiftFunctor _ (1 : ℤ)).mapIso ePull)
    eCotG
    eCotF
    hrel
    htrans
    hchange
    hP2
    hF1_out
    hF2_out

end HodgeAtoms.Stack
