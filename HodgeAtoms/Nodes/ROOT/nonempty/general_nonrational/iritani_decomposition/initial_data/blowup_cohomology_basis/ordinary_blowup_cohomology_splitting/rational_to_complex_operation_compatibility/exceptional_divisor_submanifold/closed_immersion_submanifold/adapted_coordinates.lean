module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.PureDimension
public import Hironaka.Scheme.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.Topology.KrullDimension.ClosedCover
import Hironaka.Algebra.RegularSmooth.SchemeForms
import Hironaka.Scheme.Smooth.DifferentialBasis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.stalk_local_data

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

public section

/-- Adapted coordinates for an actual smooth pair over `ℂ`: at an actual
complex point of the smooth closed subscheme, an affine neighborhood has
regular coordinate functions whose actual relative differentials are a basis
on the ambient scheme and on the subscheme, and whose final `c` functions
generate the actual ideal sheaf. For `c = 0`, the generator index is empty,
so the same equality gives the zero ideal locally. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates"]
theorem adapted_coordinates
    (Y W : Scheme.{0})
    (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ W)
    (hp : p ≫ i ≫ f = 𝟙 _)
    [Smooth f] [FiniteType f]
    [Smooth (i ≫ f)] [FiniteType (i ≫ f)]
    [IsClosedImmersion i]
    (m c : ℕ) (hcm : c ≤ m)
    (hY : TauCeti.IsPureDimensional m Y)
    (hW : TauCeti.IsPureDimensional (m - c) W) :
    ∃ U : Y.affineOpens,
      i (p (IsLocalRing.closedPoint ℂ)) ∈ U.1 ∧
      ∃ F : Fin m → Γ(Y, U.1),
        (∃ bY : Module.Basis (Fin m) Γ(Y, U.1)
            Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), U.1),
          ∀ j, bY j = (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op U.1) (F j)) ∧
        i.ker.ideal U =
          Ideal.span (Set.range fun j : {j : Fin m // m - c ≤ j.val} => F j.1) ∧
        (∃ bW : Module.Basis (Fin (m - c)) Γ(W, i ⁻¹ᵁ U.1)
            Γ((letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).relativeDifferentials ℂ), i ⁻¹ᵁ U.1),
          ∀ j, bW j = (letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).universalDerivation ℂ).d
            (X := op (i ⁻¹ᵁ U.1))
            (W.presheaf.map (homOfLE
              (show i ⁻¹ᵁ U.1 ≤ i ⁻¹ᵁ U.1 from (fun _ hx => hx))).op
              (i.app U.1 (F (j.castLE (Nat.sub_le m c)))))) := by
  classical
  let w : W := p (IsLocalRing.closedPoint ℂ)
  let y : Y := i w
  let n : ℕ := m - c
  letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨i ≫ f⟩
  letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  letI : LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (i ≫ f)
    exact AlgebraicGeometry.FiniteType.toLocallyOfFiniteType
  letI : QuasiCompact (W ↘ Spec (CommRingCat.of ℂ)) := by
    change QuasiCompact (i ≫ f)
    exact AlgebraicGeometry.FiniteType.toQuasiCompact
  letI : LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType f
    exact AlgebraicGeometry.FiniteType.toLocallyOfFiniteType
  letI : QuasiCompact (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change QuasiCompact f
    exact AlgebraicGeometry.FiniteType.toQuasiCompact
  letI : Algebra ℂ (W.presheaf.stalk w) := (i ≫ f).stalkAlgebra w
  letI : Algebra ℂ (Y.presheaf.stalk y) := f.stalkAlgebra y
  letI : Algebra ℂ (W.residueField w) :=
    IsLocalRing.ResidueField.algebra (R₀ := ℂ) (R := W.presheaf.stalk w)
  letI : Algebra ℂ (Y.residueField y) :=
    IsLocalRing.ResidueField.algebra (R₀ := ℂ) (R := Y.presheaf.stalk y)
  have hWtop : topologicalKrullDim W ≤ n := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    apply iSup_le
    intro C
    exact (TauCeti.isPureDimensional_iff.mp hW C C.property).le
  have hYtop : topologicalKrullDim Y ≤ m := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    apply iSup_le
    intro C
    exact (TauCeti.isPureDimensional_iff.mp hY C C.property).le
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE n (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (i ≫ f)).2 hWtop
  letI : TauCeti.AlgebraicGeometry.PureRelativeDimension n (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (i ≫ f)).2
      ⟨inferInstance, hW⟩
  letI : SmoothOfRelativeDimension n (i ≫ f) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (i ≫ f)).2 ⟨inferInstance, inferInstance⟩
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE m f :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field f).2 hYtop
  letI : TauCeti.AlgebraicGeometry.PureRelativeDimension m f :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field f).2
      ⟨inferInstance, hY⟩
  letI : SmoothOfRelativeDimension m f :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      f).2 ⟨inferInstance, inferInstance⟩
  have hwClosed : IsClosed ({w} : Set W) :=
    TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp
  have hn : ringKrullDim (W.presheaf.stalk w) = n :=
    AlgebraicGeometry.Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed
      (i ≫ f) n hwClosed
  have hyClosed : IsClosed ({y} : Set Y) := by
    have hyEq : (p ≫ i) (IsLocalRing.closedPoint ℂ) = y := by
      change (i.base ∘ p.base) (IsLocalRing.closedPoint ℂ) = i (p (IsLocalRing.closedPoint ℂ))
      rfl
    rw [← hyEq]
    exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (f := f) (s := p ≫ i)
      (by simpa [Category.assoc] using hp)
  have hm : ringKrullDim (Y.presheaf.stalk y) = m :=
    AlgebraicGeometry.Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed
      f m hyClosed
  obtain ⟨g, hY', hI', hW'⟩ :=
    HodgeAtoms.stalk_local_data Y W f i p hp m c hcm hY hW
  obtain ⟨U, hwU, F, hF, hBasis, hIdeal, hAffine, hWBasis⟩ :=
    affine_spread Y W f i p hp n m hn hm g hY' hI' hW'
  have hIdeal' : i.ker.ideal U =
      Ideal.span (Set.range fun j : {j : Fin m // m - c ≤ j.val} => F j.1) := by
    simpa [n] using hIdeal
  have hWBasis' : ∃ b : Module.Basis (Fin (m - c)) Γ(W, i ⁻¹ᵁ U.1)
      Γ((letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩;
        (W).relativeDifferentials ℂ), i ⁻¹ᵁ U.1),
      ∀ j, b j = (letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩;
        (W).universalDerivation ℂ).d (X := op (i ⁻¹ᵁ U.1))
        (W.presheaf.map (homOfLE
          (show i ⁻¹ᵁ U.1 ≤ i ⁻¹ᵁ U.1 from fun _ hx => hx)).op
          (i.app U.1 (F (j.castLE (Nat.sub_le m c))))) := by
    simpa [n] using hWBasis
  exact ⟨U, hwU, F, ⟨hBasis, ⟨hIdeal', hWBasis'⟩⟩⟩

end

end HodgeAtoms
