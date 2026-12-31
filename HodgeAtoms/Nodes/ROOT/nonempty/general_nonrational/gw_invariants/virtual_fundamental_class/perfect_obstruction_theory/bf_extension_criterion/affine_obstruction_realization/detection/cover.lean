module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.correction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import StacksCore.Algebra.Homology.ShortComplex.ShortExact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "G(" R ", " e ")" =>
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso (Iso.op e)).commRingCatIsoToRingEquiv

/-- An affine faithfully flat cover gives the coefficient sequence for correcting
an obstruction. The first map is the unit of extension of scalars. -/
public theorem affineCover_coefficient_sequence {T U : Scheme.{u}} (f : T ⟶ U)
    [IsAffine T] [IsAffine U] [Flat f] [Surjective f]
    (R B : CommRingCat.{u}) (eU : U ≅ Spec R) (eT : T ≅ Spec B) :
    ∃ ρ : R →+* B, (∀ r, G(B, eT) (ρ r) = f.appTop (G(R, eU) r)) ∧
      ρ.FaithfullyFlat ∧ ∀ J : ModuleCat.{u} R,
        let i := (ModuleCat.extendRestrictScalarsAdj.{u,u,u} ρ).unit.app J
        let E := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
        letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
        E.ShortExact ∧ ((E.map (etaleAssociatedModuleFunctor.{u,u} R U eU)).map
          (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom)).ShortExact := by
  let a := G(R, eU)
  let b := G(B, eT)
  let ρ := b.symm.toRingHom.comp (f.appTop.hom.comp a.toRingHom)
  have ha : a.toRingHom.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective a.bijective
  have hb : b.symm.toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_bijective b.symm.bijective
  have hf : f.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := f)).mp
      ⟨inferInstance, inferInstance⟩
  have hρ : ρ.FaithfullyFlat := (ha.comp hf).comp hb
  refine ⟨ρ, fun r => b.apply_symm_apply (f.appTop (a r)), hρ, fun J => ?_⟩
  letI := ρ.toAlgebra
  haveI : Module.FaithfullyFlat R B := hρ
  let i := (ModuleCat.extendRestrictScalarsAdj.{u,u,u} ρ).unit.app J
  haveI : Mono i := (ModuleCat.mono_iff_injective i).mpr
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) J)
  have h := Stacks.CategoryTheory.ShortComplex.shortExact_mk_cokernel_π i
  exact ⟨h, affineObstruction_coefficients_shortExact R U eU h⟩

end HodgeAtoms.Stack
