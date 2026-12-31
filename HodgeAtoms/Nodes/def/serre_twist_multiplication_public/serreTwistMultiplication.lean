module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u


/-- The canonical multiplication morphism of Serre twisting sheaves on `Proj A`: the
sheafification of Tau Ceti's sectionwise multiplication `Proj.twistingSheaf.tensorPresheafHom`
of local sections, read on the sheaf tensor product. -/
@[blueprint "def.serre_twist_multiplication"]
def serreTwistMultiplication
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n m : ℤ) :
    (let X := Proj 𝒜
     («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf 𝒜 m)).1) ⟶
      Proj.twistingSheaf 𝒜 (n + m) :=
  -- the sheaf tensor product is the sheafification of the sectionwise tensor product
  have hT : (PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := (Proj 𝒜).sheaf.obj)
          (Proj.twistingSheaf 𝒜 n).val (Proj.twistingSheaf 𝒜 m).val) =
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        (Proj 𝒜) (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf 𝒜 m)).1 := by
    have e := TauCeti.SheafOfModules.tensorProduct_val (Proj 𝒜).sheaf
      (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf 𝒜 m)
    change _ = TauCeti.SheafOfModules.tensorProduct (Proj 𝒜).sheaf
      (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf 𝒜 m)
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct (Proj 𝒜).sheaf
      (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf 𝒜 m) = T'
    obtain ⟨_, _⟩ := T'
    intro e
    cases e
    rfl
  eqToHom hT.symm ≫
    (PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj)).map (Proj.twistingSheaf.tensorPresheafHom 𝒜 n m) ≫
    (TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf _).hom

end HodgeAtoms

end
