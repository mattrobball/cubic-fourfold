module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangleGeneral
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctorialityComp
import StacksFrontier.CategoryTheory.Sites.Modules.ConstantModuleNakayama
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.site_cotangent_acyclicity_transfer
import Mathlib.RingTheory.RingHom.Etale

public section

open CategoryTheory Limits Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms

universe u
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {Q R O P : Sheaf J CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false

private theorem changeRingSquare_comp
    (f : Q ⟶ O) (h : R ⟶ O) (π : P ⟶ O)
    (a : Q ⟶ R) (b : R ⟶ P) (c : Q ⟶ P)
    (ha : f ≫ 𝟙 O = a ≫ h) (hb : h ≫ 𝟙 O = b ≫ π)
    (hc : f ≫ 𝟙 O = c ≫ π) (hab : a ≫ b = c) :
    squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 O) ha) ≫
      squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J b (𝟙 O) hb) =
    squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J c (𝟙 O) hc) := by
  exact (squareCotangentComplexMap_eq_comp_of_id
    (resolutionSquareMap.{u,u,u} J a (𝟙 O) ha)
    (resolutionSquareMap.{u,u,u} J b (𝟙 O) hb)
    (resolutionSquareMap.{u,u,u} J c (𝟙 O) hc)
    (fun n => (resolutionSquareMap_resolution_comp.{u,u,u} J a (𝟙 O) ha b (𝟙 O) hb
      hab (Category.id_comp _) hc n).symm)).symm

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory (targetModules.{u,u,u} J O)]

private theorem through_zero
    {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B]
    {X Y Z W : CochainComplex B ℤ} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ W) (d : W ⟶ Z)
    (he : a ≫ b = c ≫ d) (hz : IsZero (DerivedCategory.Q.obj W))
    (hb : Mono ((DerivedCategory.homologyFunctor B (-1)).map (DerivedCategory.Q.map b))) :
    (DerivedCategory.homologyFunctor B (-1)).map (DerivedCategory.Q.map a) = 0 := by
  apply (cancel_mono ((DerivedCategory.homologyFunctor B (-1)).map (DerivedCategory.Q.map b))).mp
  rw [← Functor.map_comp, ← Functor.map_comp, he, Functor.map_comp,
    hz.eq_of_tgt (DerivedCategory.Q.map c) 0, zero_comp, Functor.map_zero, zero_comp]

private theorem idCotangent_zero (O : Sheaf J CommRingCat.{u}) [HasDerivedCategory (targetModules.{u,u,u} J O)] : IsZero (DerivedCategory.Q.obj (cotangentComplex.{u,u,u} J (𝟙 O))) := by
  apply (Stacks.HomologicalComplex.acyclic_iff_isZero_Q (cotangentComplex.{u,u,u} J (𝟙 O))).mp
  refine Stack.acyclic_cotangentComplex_of_locally_etale J (𝟙 O) (𝟙 O.obj)
      (J.W.id_mem _) (fun T => ⟨⊤, ?_, ?_⟩)
  · rw [Sieve.generate_top]
    exact J.top_mem T
  · intro W f _
    exact RingHom.Etale.of_bijective Function.bijective_id

private theorem towerSecond_factor
    (g : Q ⟶ R) (h : R ⟶ O) (φ : R ⟶ P) (π : P ⟶ O) (σ : O ⟶ P)
    (hφ : φ ≫ π = h) (hσ : σ ≫ π = 𝟙 O) (hg : g ≫ φ = g ≫ h ≫ σ)
    : ∃ (c : cotangentComplex.{u,u,u} J (g ≫ h) ⟶ cotangentComplex.{u,u,u} J (𝟙 O))
        (d : cotangentComplex.{u,u,u} J (𝟙 O) ⟶ cotangentComplex.{u,u,u} J π),
      towerCotangentChangeOfBase.{u,u,u} J g h ≫
        squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J (f := h) (f' := π)
          φ (𝟙 O) (by rw [hφ, Category.comp_id])) = c ≫ d := by
  have hc : (g ≫ h) ≫ 𝟙 O = (g ≫ φ) ≫ π := by rw [Category.comp_id, Category.assoc, hφ]
  have he := changeRingSquare_comp (g ≫ h) h π g φ (g ≫ φ)
    (Category.comp_id _) (by rw [hφ, Category.comp_id]) hc rfl
  have he' := changeRingSquare_comp (g ≫ h) (𝟙 O) π (g ≫ h) σ (g ≫ φ)
    rfl (by rw [hσ, Category.comp_id]) hc ((Category.assoc _ _ _).trans hg.symm)
  have heq := he.trans he'.symm
  exact ⟨
    (squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J
      (f := g ≫ h) (f' := 𝟙 O) (g ≫ h) (𝟙 O) rfl)),
    (squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J
      (f := 𝟙 O) (f' := π) σ (𝟙 O) (by rw [hσ, Category.comp_id])))
    , heq⟩

private theorem towerSecond_zero
    (g : Q ⟶ R) (h : R ⟶ O) (φ : R ⟶ P) (π : P ⟶ O) (σ : O ⟶ P)
    (hφ : φ ≫ π = h) (hσ : σ ≫ π = 𝟙 O) (hg : g ≫ φ = g ≫ h ≫ σ)
    (hmono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (squareCotangentComplexMap
        (resolutionSquareMap.{u,u,u} J (f := h) (f' := π) φ (𝟙 O)
          (by rw [hφ, Category.comp_id])))))) :
    (DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (towerCotangentChangeOfBase.{u,u,u} J g h)) = 0 := by
  let s := squareCotangentComplexMap
    (resolutionSquareMap.{u,u,u} J (f := h) (f' := π) φ (𝟙 O) (by rw [hφ, Category.comp_id]))
  obtain ⟨c,d,heq⟩ := towerSecond_factor g h φ π σ hφ hσ hg
  exact through_zero (B := targetModules.{u,u,u} J O)
    (X := cotangentComplex.{u,u,u} J (g ≫ h)) (Y := cotangentComplex.{u,u,u} J h)
    (Z := cotangentComplex.{u,u,u} J π) (W := cotangentComplex.{u,u,u} J (𝟙 O))
    (towerCotangentChangeOfBase.{u,u,u} J g h) s
    c d
    heq (idCotangent_zero O) hmono

/-- A section of a comparison extension over the ground ring kills the second
arrow of the cotangent triangle in degree minus one whenever the comparison
detects that degree. Thus the first arrow is epic there. -/
theorem towerCotangentBaseChange_epi_of_section
    (g : Q ⟶ R) (h : R ⟶ O) (φ : R ⟶ P) (π : P ⟶ O) (σ : O ⟶ P)
    (hφ : φ ≫ π = h) (hσ : σ ≫ π = 𝟙 O) (hg : g ≫ φ = g ≫ h ≫ σ)
    (hmono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (squareCotangentComplexMap
        (resolutionSquareMap.{u,u,u} J (f := h) (f' := π) φ (𝟙 O)
          (by rw [hφ, Category.comp_id])))))) :
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (towerCotangentBaseChange.{u,u,u} J g h))) := by
  have zero := towerSecond_zero g h φ π σ hφ hσ hg hmono
  obtain ⟨δ, hT⟩ := exists_distTriang_towerCotangent.{u,u,u} J g h
  exact (DerivedCategory.HomologySequence.exact₂ _ hT (-1)).epi_f zero

end HodgeAtoms
