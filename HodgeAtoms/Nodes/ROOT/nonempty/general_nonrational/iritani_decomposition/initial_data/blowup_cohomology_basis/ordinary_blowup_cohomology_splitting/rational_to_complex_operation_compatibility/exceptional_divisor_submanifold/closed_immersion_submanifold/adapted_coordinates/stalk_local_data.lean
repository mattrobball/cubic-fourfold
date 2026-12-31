module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.Defs
public import Hironaka.Algebra.RegularSmooth.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Topology.PureDimension
import Hironaka.Algebra.RegularSmooth.SchemeForms
import Hironaka.Scheme.Smooth.AdaptedCoordinates
import Hironaka.Scheme.Smooth.DifferentialBasis
import Hironaka.Scheme.Smooth.EtaleCoordinates
import Hironaka.Scheme.BlowUpSequence.ClosedImmersionStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Topology.KrullDimension.ClosedCover
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

private lemma stalk_kaehler_basis_of_span_eq_maximalIdeal
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d f] {x : X} (hx : IsClosed ({x} : Set X))
    (v : Fin d → X.presheaf.stalk x)
    (hv : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span (Set.range v)) :
    letI : Algebra ℂ (X.presheaf.stalk x) := f.stalkAlgebra x
    ∃ b : Module.Basis (Fin d) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ],
      ∀ j, b j = KaehlerDifferential.D ℂ (X.presheaf.stalk x) (v j) := by
  let : Algebra ℂ (X.presheaf.stalk x) := f.stalkAlgebra x
  have : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ] :=
    finite_kaehlerDifferential_stalk f d x
  have : Module.Free (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ] := by
    obtain ⟨U, hU, hxU, hstd⟩ := f.exists_affineOpen_isStandardSmoothOfRelativeDimension d x
    let := f.hironaka_sectionsAlgebra U
    let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have := f.isScalarTower_sectionsAlgebra_stalk U hxU
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have : Algebra.IsStandardSmooth ℂ Γ(X, U) :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d (R := ℂ)
    have : IsLocalizedModule (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
        (KaehlerDifferential.map ℂ ℂ Γ(X, U) (X.presheaf.stalk x)) :=
      KaehlerDifferential.isLocalizedModule_map ℂ Γ(X, U) (X.presheaf.stalk x)
        (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    have hbc := IsLocalizedModule.isBaseChange (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (KaehlerDifferential.map ℂ ℂ Γ(X, U) (X.presheaf.stalk x))
    exact Module.Free.of_equiv hbc.equiv
  obtain ⟨bκ, hbκ⟩ :=
    exists_basis_tensor_kaehlerDifferential_of_span_eq_maximalIdeal f d hx v hv
  have hspan : Submodule.span (X.presheaf.stalk x)
      (Set.range fun j => KaehlerDifferential.D ℂ (X.presheaf.stalk x) (v j)) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis _ bκ (fun j => (hbκ j).symm)
  let b₀ := Module.Free.chooseBasis (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ]
  have hfinrank : Module.finrank (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ] = d := by
    rw [Module.finrank_eq_card_basis b₀,
      ← Module.finrank_eq_card_basis
        (b₀.baseChange (IsLocalRing.ResidueField (X.presheaf.stalk x)))]
    exact finrank_residueField_tensor_kaehler_stalk_of_isClosed f d hx
  refine ⟨basisOfTopLeSpanOfCardEqFinrank
    (fun j => KaehlerDifferential.D ℂ (X.presheaf.stalk x) (v j))
    (le_of_eq hspan.symm) (by rw [Fintype.card_fin, hfinrank]), fun j => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

public section

/-- Compatible adapted parameters in the local rings of a closed pair of
schemes smooth over `ℂ`, with `Y` of finite type over `ℂ`: the ambient
differentials form a frame, the final codimension many parameters
generate the immersion ideal, and the remaining differentials induce a frame
on the closed subscheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.stalk_local_data"]
theorem stalk_local_data
    (Y W : Scheme.{0})
    (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ W)
    (hp : p ≫ i ≫ f = 𝟙 _)
    [Smooth f] [FiniteType f]
    [Smooth (i ≫ f)]
    [IsClosedImmersion i]
    (m c : ℕ) (hcm : c ≤ m)
    (hY : TauCeti.IsPureDimensional m Y)
    (hW : TauCeti.IsPureDimensional (m - c) W) :
    let w := p (IsLocalRing.closedPoint ℂ)
    let y := i w
    letI : Algebra ℂ (W.presheaf.stalk w) := (i ≫ f).stalkAlgebra w
    letI : Algebra ℂ (Y.presheaf.stalk y) := f.stalkAlgebra y
    ∃ g : Fin m → Y.presheaf.stalk y,
      (∃ bY : Module.Basis (Fin m) (Y.presheaf.stalk y)
          Ω[Y.presheaf.stalk y⁄ℂ],
        ∀ j, bY j = KaehlerDifferential.D ℂ (Y.presheaf.stalk y) (g j)) ∧
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) y =
        Ideal.span (Set.range fun j : {j : Fin m // m - c ≤ j.val} => g j.1) ∧
      (∃ bW : Module.Basis (Fin (m - c)) (W.presheaf.stalk w)
          Ω[W.presheaf.stalk w⁄ℂ],
        ∀ j, bW j = KaehlerDifferential.D ℂ (W.presheaf.stalk w)
          ((i.stalkMap w) (g (j.castLE (Nat.sub_le m c))))) := by
  intro w y
  let : Algebra ℂ (W.presheaf.stalk w) := (i ≫ f).stalkAlgebra w
  let : Algebra ℂ (Y.presheaf.stalk y) := f.stalkAlgebra y
  have hWtop : topologicalKrullDim W ≤ (m - c : ℕ) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    apply iSup_le
    intro C
    exact (TauCeti.isPureDimensional_iff.mp hW C C.property).le
  have hYtop : topologicalKrullDim Y ≤ m := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    apply iSup_le
    intro C
    exact (TauCeti.isPureDimensional_iff.mp hY C C.property).le
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE (m - c) (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (i ≫ f)).2 hWtop
  let : TauCeti.AlgebraicGeometry.PureRelativeDimension (m - c) (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (i ≫ f)).2
      ⟨inferInstance, hW⟩
  let : SmoothOfRelativeDimension (m - c) (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (i ≫ f)).2 ⟨inferInstance, inferInstance⟩
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE m f :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field f).2 hYtop
  let : TauCeti.AlgebraicGeometry.PureRelativeDimension m f :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field f).2
      ⟨inferInstance, hY⟩
  let : SmoothOfRelativeDimension m f :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      f).2 ⟨inferInstance, inferInstance⟩
  have hwClosed : IsClosed ({w} : Set W) :=
    TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp
  have hyClosed : IsClosed ({y} : Set Y) := by
    have hyEq : (p ≫ i) (IsLocalRing.closedPoint ℂ) = y := rfl
    rw [← hyEq]
    exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (f := f) (s := p ≫ i)
      (by simpa [Category.assoc] using hp)
  have : SmoothOfRelativeDimension (m - c) (i.ker.subschemeι ≫ f) := by
    have hcomp : inv i.toImage ≫ (i ≫ f) = i.ker.subschemeι ≫ f := by
      rw [← Category.assoc]
      exact congrArg (· ≫ f) ((IsIso.inv_comp_eq i.toImage).mpr i.toImage_imageι.symm)
    rw [← hcomp]
    have h0 : SmoothOfRelativeDimension (0 + (m - c)) (inv i.toImage ≫ (i ≫ f)) := inferInstance
    simpa using h0
  have hyZ : y ∈ i.ker.support := by
    have hy_eq : i.ker.subschemeι (i.toImage w) = y := by
      change (i.toImage ≫ i.imageι) w = i w
      rw [Scheme.Hom.toImage_imageι]
    change y ∈ (i.ker.support : Set Y)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨i.toImage w, hy_eq⟩
  obtain ⟨y₀, -, hmax₀, hI₀⟩ :=
    exists_adaptedCoordinates i.ker f m c hcm hyZ hyClosed
  let σ : Fin m → Fin m := fun j =>
    if h : j.val < m - c then ⟨j.val + c, by omega⟩ else ⟨j.val - (m - c), by omega⟩
  have hσ_surj : Function.Surjective σ := by
    intro k
    by_cases hk : k.val < c
    · refine ⟨⟨k.val + (m - c), by omega⟩, ?_⟩
      dsimp [σ]
      split_ifs with h
      · omega
      · ext; dsimp; omega
    · refine ⟨⟨k.val - c, by omega⟩, ?_⟩
      dsimp [σ]
      split_ifs with h
      · ext; dsimp; omega
      · omega
  let g : Fin m → Y.presheaf.stalk y := fun j => y₀ (σ j)
  have hmaxY : IsLocalRing.maximalIdeal (Y.presheaf.stalk y) = Ideal.span (Set.range g) := by
    rw [hmax₀]
    congr 1
    exact (hσ_surj.range_comp y₀).symm
  have hI : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) y =
      Ideal.span (Set.range fun j : {j : Fin m // m - c ≤ j.val} => g j.1) := by
    rw [hI₀]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k.val + (m - c), by omega⟩, by dsimp; omega, ?_⟩
      dsimp [g, σ]
      split_ifs with h
      · omega
      · congr 1; ext; dsimp; omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨σ j, ?_, rfl⟩
      dsimp [σ]
      split_ifs with h
      · omega
      · dsimp; omega
  have hmaxW : IsLocalRing.maximalIdeal (W.presheaf.stalk w) =
      Ideal.span (Set.range fun j : Fin (m - c) =>
        (i.stalkMap w) (g (j.castLE (Nat.sub_le m c)))) := by
    rw [(IsLocalRing.map_maximalIdeal_of_surjective
      (i.stalkMap w).hom (i.stalkMap_surjective w)).symm, hmaxY, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j.val < m - c
      · exact Ideal.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      · have hgmem : g j ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) y := by
          rw [hI]
          exact Ideal.subset_span ⟨⟨j, by omega⟩, rfl⟩
        rw [← ker_stalkMap_of_isClosedImmersion i w, RingHom.mem_ker] at hgmem
        change (i.stalkMap w).hom (g j) ∈ _
        rw [hgmem]
        exact Ideal.zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨g (j.castLE (Nat.sub_le m c)), ⟨_, rfl⟩, rfl⟩
  refine ⟨g, ?_, hI, ?_⟩
  · exact stalk_kaehler_basis_of_span_eq_maximalIdeal f m hyClosed g hmaxY
  · exact stalk_kaehler_basis_of_span_eq_maximalIdeal (i ≫ f) (m - c) hwClosed
      (fun j => (i.stalkMap w) (g (j.castLE (Nat.sub_le m c)))) hmaxW

end

end HodgeAtoms
