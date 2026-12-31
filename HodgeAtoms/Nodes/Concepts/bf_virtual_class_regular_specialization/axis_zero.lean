module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_zero
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemePower
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- A presentation of the parameter quotient identifies its spectrum
over the affine axis with the zero scheme used in the length formula. -/
theorem regularSpecialization_axisZero {B C D : CommRingCat.{0}} (φ : B ⟶ C)
    (ψ : C ⟶ D) [AlgebraicGeometry.IsClosedImmersion (Spec.map ψ)] (a : B)
    (hk : RingHom.ker ψ.hom = Ideal.span {φ a}) :
    let A := Spec C
    let g := (Spec.map φ).appTop ((Scheme.ΓSpecIso B).inv a)
    ∃ e : Spec D ≅ Zp[A, 𝟙 A, g].subscheme, e.hom ≫ Zp[A, 𝟙 A, g].subschemeι = Spec.map ψ := by
  intro A g
  let L := Stacks.AlgebraicGeometry.Scheme.unitModule A
  have hZ : Zp[A, 𝟙 A, g] = Stacks.Divisors.zeroScheme A L g :=
    Stacks.AlgebraicGeometry.zeroScheme_eq_of_iso
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (𝟙 A))
      ((Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackUnitIso_unit (𝟙 A) g).trans
        (by rw [Scheme.Hom.id_appTop]; rfl))
  have he : Zp[A, 𝟙 A, g].subschemeι.ker = (Spec.map ψ).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hZ, Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,
      hk, Ideal.map_span, Set.image_singleton]
    have heq : (Scheme.ΓSpecIso C).inv.hom (φ a) = g :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a
    rw [heq]
    ext U : 2
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
    refine Stacks.AlgebraicGeometry.zeroScheme_ideal_eq_span_singleton_of_bijective_smul
      A L g U (1 : Γ(A, U.val)) ?_ _ ?_
    · change Function.Bijective (fun c : Γ(A, U.val) => c * 1)
      simp only [mul_one]
      exact Function.bijective_id
    · exact (mul_one ((A.presheaf.map (homOfLE (show U.val ≤ ⊤ from le_top)).op).hom g)).symm
  exact ⟨_, Stacks.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp _ _ he⟩

end HodgeAtoms.Stack
