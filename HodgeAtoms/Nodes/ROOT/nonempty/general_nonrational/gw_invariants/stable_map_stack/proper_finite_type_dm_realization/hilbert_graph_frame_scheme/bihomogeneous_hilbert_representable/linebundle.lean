module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeZero.FibreEulerCharacteristic
public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The line bundle `M₁^{⊗a} ⊗ M₂^{⊗b}` is compatible with pullback of `M₁` and `M₂` and with
isomorphisms of the factors. -/
theorem nonempty_pullback_biPow_iso {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (M₁ M₂ : InvertibleSheaf Z) (N₁ N₂ : InvertibleSheaf Y)
    (e₁ : (InvertibleSheaf.pullback f).obj M₁ ≅ N₁)
    (e₂ : (InvertibleSheaf.pullback f).obj M₂ ≅ N₂) (a b : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj
        (InvertibleSheaf.tensorProduct (TauCeti.tensorPow M₁ a) (TauCeti.tensorPow M₂ b)).obj ≅
      (InvertibleSheaf.tensorProduct (TauCeti.tensorPow N₁ a) (TauCeti.tensorPow N₂ b)).obj) := by
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f _).symm ≪≫ ?_⟩
  refine (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackTensorProductIso f _ _) ≪≫
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫ ?_ ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm
  exact tensorIso
    ((ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback f).mapTensorPowIso M₁ a ≪≫
      TauCeti.tensorPowMapIso e₁ a))
    ((ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback f).mapTensorPowIso M₂ b ≪≫
      TauCeti.tensorPowMapIso e₂ b))

/-- On the structure sheaf, the bihomogeneous twist is the line bundle
`M₁^{⊗a} ⊗ M₂^{⊗b}`. -/
theorem nonempty_bihomogeneousTwist_unit_iso {Z : Scheme.{u}} (M₁ M₂ : InvertibleSheaf Z)
    (a b : ℕ) :
    Nonempty (HodgeAtoms.bihomogeneousTwist Z (SheafOfModules.unit Z.ringCatSheaf) M₁ M₂ a b ≅
      (InvertibleSheaf.tensorProduct (TauCeti.tensorPow M₁ a) (TauCeti.tensorPow M₂ b)).obj) := by
  have tp : ∀ A B : Z.Modules, Nonempty (TauCeti.SheafOfModules.tensorProduct Z.sheaf A B ≅
      (A ⊗ B : Z.Modules)) := fun A B =>
    ⟨TauCeti.SheafOfModules.tensorProductIso Z.sheaf A B ≪≫
      (SheafOfModules.tensorUnderlyingIso A B).symm⟩
  let T₁ : Z.Modules := (TauCeti.tensorPow M₁ a).obj
  let T₂ : Z.Modules := (TauCeti.tensorPow M₂ b).obj
  obtain ⟨u₁⟩ := tp (TauCeti.SheafOfModules.tensorProduct Z.sheaf
    (SheafOfModules.unit Z.ringCatSheaf) T₁) T₂
  obtain ⟨u₂⟩ := tp (SheafOfModules.unit Z.ringCatSheaf) T₁
  have u₃ : ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules) ⊗ T₁ : Z.Modules) ≅ T₁ := λ_ T₁
  exact ⟨u₁ ≪≫ whiskerRightIso (u₂ ≪≫ u₃) T₂ ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm⟩

end HodgeAtoms.BihomogeneousHilbert
