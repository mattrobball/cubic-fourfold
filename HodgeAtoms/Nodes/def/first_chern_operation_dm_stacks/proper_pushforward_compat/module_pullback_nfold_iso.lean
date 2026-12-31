module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Strong monoidality of the ringed-topos morphism module pullback
`CategoryTheory.Sheaf.modulePullback` (which maps sheaves of `R`-modules to sheaves of
`S`-modules along `φ : RingedToposMorphism R S` whose structure map runs from the
inverse image of `R` to `S`) with respect to iterated sheaf tensor powers: pulling back
an `N`-fold tensor power is isomorphic to the `N`-fold tensor power of the pullback. -/
@[blueprint "module_pullback_nfold_iso"]
theorem modulePullback_nFoldSheafTensorPower_iso
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    (φ : Sheaf.RingedToposMorphism R S)
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (N : ℕ) :
    Nonempty ((Sheaf.modulePullback R S φ).obj
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E N).1) ≅
      (TauCeti.SheafOfModules.nFoldSheafTensorPower S
        ((Sheaf.modulePullback R S φ).obj E) N).1) := by
  let F := Sheaf.modulePullback R S φ
  letI : F.Monoidal := Sheaf.modulePullbackMonoidal R S φ
  have hPow (n : ℕ) : Nonempty (F.obj (TauCeti.tensorPow E n) ≅
      TauCeti.tensorPow (F.obj E) n) := by
    induction n with
    | zero =>
        exact ⟨(Functor.Monoidal.εIso F).symm⟩
    | succ n ih =>
        obtain ⟨ih⟩ := ih
        change Nonempty (F.obj (E ⊗ TauCeti.tensorPow E n) ≅
          F.obj E ⊗ TauCeti.tensorPow (F.obj E) n)
        exact ⟨(Functor.Monoidal.μIso F E (TauCeti.tensorPow E n)).symm ≪≫
          (Iso.refl _ ⊗ᵢ ih)⟩
  obtain ⟨eR⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow R E N
  obtain ⟨eS⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow S (F.obj E) N
  obtain ⟨ePow⟩ := hPow N
  exact ⟨F.mapIso eR ≪≫ ePow ≪≫ eS.symm⟩

end HodgeAtoms.Stack
