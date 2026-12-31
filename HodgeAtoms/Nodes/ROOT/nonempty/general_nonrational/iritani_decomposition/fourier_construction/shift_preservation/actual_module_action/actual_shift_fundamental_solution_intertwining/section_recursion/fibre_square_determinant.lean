module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_determinant_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_exists
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- Along a morphism to the source of a smooth morphism of smooth varieties, the pulled back relative
tangent sheaf has rank the difference of the dimensions, and the pulled back tangent determinant is the
product of its determinant with the pulled back tangent determinant of the target. -/
theorem tangentDeterminant_vertical_sequence {C Y B : Scheme.{0}} [Y.Over Pt] [B.Over Pt]
    (f : Y ⟶ B) [Smooth f] (hf : f ≫ (B ↘ Pt) = Y ↘ Pt) (c : C ⟶ Y) (u : C ⟶ B) (hu : c ≫ f = u)
    (d m : ℕ) [SmoothOfRelativeDimension d (Y ↘ Pt)] [SmoothOfRelativeDimension m (B ↘ Pt)]
    (Tv : FiniteLocallyFreeSheaf Y) (hv : Nonempty (Tv.dual.obj ≅ Stacks.Smooth.cotangentSheaf f))
    (V : FiniteLocallyFreeSheaf C) (e : V.obj ≅ (Scheme.Modules.pullback c).obj Tv.obj) :
    (∀ x, d = V.rank x + m) ∧
      ∀ (r : ℕ) (A : FiniteLocallyFreeSheaf.FixedRank C r), A.obj = V → d = r + m →
        Nonempty ((InvertibleSheaf.pullback c).obj (tangentDeterminant (R := ℂ) (X := Y) d) ≅
          InvertibleSheaf.tensorProduct ((FiniteLocallyFreeSheaf.determinant C r).obj A)
            ((InvertibleSheaf.pullback u).obj (tangentDeterminant (R := ℂ) (X := B) m))) := by
  subst hu
  have : Smooth (B ↘ Pt) := SmoothOfRelativeDimension.smooth m _
  obtain ⟨T, ht, hT, -⟩ := seidelTangentDeterminantComparison ℂ Y d
  obtain ⟨U, hu, hU, -⟩ := seidelTangentDeterminantComparison ℂ B m
  obtain ⟨Sq, hS, ⟨i⟩, ⟨j⟩, ⟨l⟩⟩ := exists_pullback_tangent_shortExact f (B ↘ Pt) c
    Tv T.obj U.obj hv (by rw [hf]; exact ht) hu
  let M := (FiniteLocallyFreeSheaf.FixedRank.pullback c).obj T
  let N := (FiniteLocallyFreeSheaf.FixedRank.pullback (c ≫ f)).obj U
  obtain ⟨a, b, hab, hex⟩ := exists_shortExact_of_iso hS (e ≪≫ i.symm)
    (show M.obj.obj ≅ Sq.X₂ from eqToIso
      ((congrArg ObjectProperty.FullSubcategory.obj
        (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj c T)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj c T.obj)) ≪≫ j.symm)
    (show N.obj.obj ≅ Sq.X₃ from eqToIso
      ((congrArg ObjectProperty.FullSubcategory.obj
        (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj (c ≫ f) U)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj (c ≫ f) U.obj)) ≪≫ l.symm)
  refine ⟨fun x => ?_, fun r A hA hr => ?_⟩
  · have h := FiniteLocallyFreeSheaf.rank_apply_of_shortExact
      (E := V) (F := M.obj) (G := N.obj) hex x
    rwa [(FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp M.property x,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp N.property x] at h
  · subst hA
    obtain ⟨φ⟩ := fixedRankDeterminantShortExactIso hr A M N a b hab hex
    rw [hT, hU]
    exact ⟨(FiniteLocallyFreeSheaf.pullbackDeterminantIso c d).app T ≪≫ φ ≪≫
      InvertibleSheaf.tensorProductCongrRight
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso (c ≫ f) m).app U).symm⟩

/-- A relative tangent sheaf of a smooth morphism pulls back to a relative tangent sheaf of its base
change. -/
theorem pullback_dual_iso_cotangentSheaf {Y B Y' B' : Scheme.{0}} {j : Y' ⟶ Y} {g : Y' ⟶ B'}
    {f : Y ⟶ B} {i : B' ⟶ B} (sq : IsPullback j g f i) (Tv : FiniteLocallyFreeSheaf Y)
    (hv : Nonempty (Tv.dual.obj ≅ Stacks.Smooth.cotangentSheaf f)) :
    Nonempty (((FiniteLocallyFreeSheaf.pullback j).obj Tv).dual.obj ≅
      Stacks.Smooth.cotangentSheaf g) := by
  obtain ⟨e⟩ := hv
  have h := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback
    j g f i sq
  exact ⟨(ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso j Tv).symm ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j Tv.dual) ≪≫
    (Scheme.Modules.pullback j).mapIso
      (e ≪≫ (Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso f).symm) ≪≫
    asIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap j f g i sq.w) ≪≫
    Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso g⟩

/-- In a Cartesian square of smooth varieties with smooth vertical maps, the two tangent determinants of
the total spaces differ from the ones of the bases by the same line bundle. -/
theorem tangentDeterminant_fibre_square {Y B Y' B' : Scheme.{0}}
    [Y.Over Pt] [B.Over Pt] [Y'.Over Pt] [B'.Over Pt] {j : Y' ⟶ Y} {g : Y' ⟶ B'}
    {f : Y ⟶ B} {i : B' ⟶ B} (sq : IsPullback j g f i) [Smooth f]
    (hf : f ≫ (B ↘ Pt) = Y ↘ Pt) (hg : g ≫ (B' ↘ Pt) = Y' ↘ Pt) (x : Y') (d m d' m' : ℕ)
    [SmoothOfRelativeDimension d (Y ↘ Pt)] [SmoothOfRelativeDimension m (B ↘ Pt)]
    [SmoothOfRelativeDimension d' (Y' ↘ Pt)] [SmoothOfRelativeDimension m' (B' ↘ Pt)] :
    d + m' = d' + m ∧ ∃ N : InvertibleSheaf Y',
      Nonempty ((InvertibleSheaf.pullback j).obj (tangentDeterminant (R := ℂ) (X := Y) d) ≅
        InvertibleSheaf.tensorProduct N
          ((InvertibleSheaf.pullback (j ≫ f)).obj (tangentDeterminant (R := ℂ) (X := B) m))) ∧
      Nonempty (tangentDeterminant (R := ℂ) (X := Y') d' ≅
        InvertibleSheaf.tensorProduct N
          ((InvertibleSheaf.pullback g).obj (tangentDeterminant (R := ℂ) (X := B') m'))) := by
  have : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  obtain ⟨Tv, hv⟩ := exists_dual_iso_cotangentSheaf f
  let V := (FiniteLocallyFreeSheaf.pullback j).obj Tv
  have hv' := pullback_dual_iso_cotangentSheaf sq Tv hv
  obtain ⟨h1, h2⟩ := tangentDeterminant_vertical_sequence f hf j (j ≫ f) rfl d m Tv hv V
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j Tv))
  obtain ⟨h3, h4⟩ := tangentDeterminant_vertical_sequence g hg (𝟙 Y') g (Category.id_comp g) d' m'
    V hv' V ((Scheme.Modules.pullbackId Y').app V.obj).symm
  have e1 := h1 x
  have e2 := h3 x
  let A : FiniteLocallyFreeSheaf.FixedRank Y' (V.rank x) := ⟨V,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun y => by have := h1 y; omega⟩
  obtain ⟨φ⟩ := h2 _ A rfl e1
  obtain ⟨ψ⟩ := h4 _ A rfl e2
  exact ⟨by omega, (FiniteLocallyFreeSheaf.determinant Y' _).obj A, ⟨φ⟩,
    ⟨((InvertibleSheaf.pullbackId Y').app _).symm ≪≫ ψ⟩⟩

end HodgeAtoms
