module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

/-- The tensor product `F ⊗_{O_X} G` of two sheaves of `O_X`-modules, as Tau Ceti's
`SheafOfModules.tensorProduct` (the sheafification of the sectionwise tensor presheaf
`U ↦ F(U) ⊗_{O_X(U)} G(U)`), together with the section map `(s, t) ↦ s ⊗ t` on each open `U`:
the canonical bilinear map into `F(U) ⊗_{O_X(U)} G(U)` followed by the sheafification map,
transported along the defining equality `SheafOfModules.tensorProduct_val`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor"]
noncomputable def «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
    (X : Scheme.{u}) (F G : X.Modules) :
    Σ T : X.Modules, ∀ U : X.Opens, Γ(F, U) → Γ(G, U) → Γ(T, U) :=
  let P : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (show PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) from F.val) ⊗
      (show PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) from G.val)
  have h : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P =
      TauCeti.SheafOfModules.tensorProduct X.sheaf F G := by
    have e := TauCeti.SheafOfModules.tensorProduct_val X.sheaf F G
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct X.sheaf F G = T
    obtain ⟨_, _⟩ := T
    intro e
    cases e
    rfl
  ⟨TauCeti.SheafOfModules.tensorProduct X.sheaf F G,
    fun U s t =>
      Scheme.Modules.Hom.app (X := X) (eqToHom h) U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
          (Opposite.op U) (s ⊗ₜ[Γ(X, U)] t))⟩
