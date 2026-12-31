module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_kernel
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.MeromorphicGenericPointDecomposition.Local
import TauCeti.Algebra.Regular.SMul

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- A regular affine function gives a regular section and its zero
scheme misses every generic point, including on a nonreduced axis. -/
theorem regularSpecialization_axisRegular (A : Scheme.{0}) [IsAffine A] [IsLocallyNoetherian A]
    (g : A.presheaf.obj (op ⊤)) (hg : g ∈ nonZeroDivisors (A.presheaf.obj (op ⊤))) :
    Stacks.AlgebraicGeometry.IsRegularSection A.sheaf.obj A.ringCatSheaf.property
      (Stacks.PresheafOfModules.sectionOfTop
        (Stacks.AlgebraicGeometry.Scheme.unitModule A).val ((𝟙 A : A ⟶ A).appTop g)) ∧
    ∀ η : A, η ∈ genericPoints A → η ∉ Set.range Zs[A, g].subschemeι.base := by
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
  let L := Stacks.AlgebraicGeometry.Scheme.unitModule A
  let σ := Stacks.PresheafOfModules.sectionOfTop L.val g
  have hev : σ.eval (op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg : Stacks.AlgebraicGeometry.IsRegularSection A.sheaf.obj A.ringCatSheaf.property σ := by
    refine (Stacks.AlgebraicGeometry.isRegularSection_iff_exists_affineOpenCover A σ).mpr
      ⟨Unit, fun _ => ⊤, by simp [IsOpenCover], fun _ => ⟨isAffineOpen_top A, ?_⟩⟩
    change IsSMulRegular (A.presheaf.obj (op ⊤)) (show A.presheaf.obj (op ⊤) from σ.eval (op ⊤))
    rw [hev]
    exact (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mpr hg
  refine ⟨reg, ?_⟩
  have hZ : Zp[A, 𝟙 A, g] = Zs[A, g] :=
    Stacks.AlgebraicGeometry.zeroScheme_eq_of_iso
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (𝟙 A))
      ((Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackUnitIso_unit (𝟙 A) g).trans
        (by rw [Scheme.Hom.id_appTop]; rfl))
  rw [← hZ]
  rintro _ hη ⟨z, rfl⟩
  let j := Zp[A, 𝟙 A, g].subschemeι
  have h := (Stacks.AlgebraicGeometry.isRegularSection_iff_stalk A.toLocallyRingedSpace σ).mp reg (j z)
  have hu := Stacks.AlgebraicGeometry.isUnit_of_mem_nonZeroDivisors_stalk_of_mem_genericPoints hη
    ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mp h)
  have hk := regularSpecialization_strictKernel (𝟙 A) g z
  have hm : A.presheaf.germ ⊤ (j z) trivial g ∈ RingHom.ker (j.stalkMap z).hom := by
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  change IsUnit (A.presheaf.germ ⊤ (j z) trivial (σ.eval (op ⊤))) at hu
  rw [hev] at hu
  exact not_isUnit_zero ((RingHom.mem_ker.mp hm) ▸ hu.map (j.stalkMap z).hom)

end HodgeAtoms.Stack
