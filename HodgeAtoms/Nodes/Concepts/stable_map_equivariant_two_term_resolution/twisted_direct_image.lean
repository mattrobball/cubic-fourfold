module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Twist
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

public section
universe u
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AlgebraicGeometry.ProjTwistTensorPow

namespace HodgeAtoms.Stack

/-- The two constructions of the tensor product of sheaves of modules on a scheme agree. -/
theorem nonempty_tensorModules_iso {X : Scheme.{u}} (A B : X.Modules) :
    Nonempty (Stacks.RelativeVeryAmple.tensorModules X A B ≅ (A ⊗ B : X.Modules)) :=
  ⟨Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ A B ≪≫
    (SheafOfModules.tensorUnderlyingIso A B).symm⟩

/-- The pullback of `𝒪(r)` along a map to projective space is the `r`-th tensor power of the
pullback of `𝒪(1)`. -/
theorem nonempty_pullback_twistOver_iso_tensorPow {C U : Scheme.{u}} {n : ℕ}
    (κ : C ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n U) {N : C.Modules}
    (e : (Scheme.Modules.pullback κ).obj (twistOver n U 1) ≅ N) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback κ).obj (twistOver n U (r : ℤ)) ≅
      TauCeti.tensorPow N r) := by
  induction r with
  | zero =>
    exact ⟨(Scheme.Modules.pullback κ).mapIso (twistZeroIsoUnit n U) ≪≫
      Scheme.Modules.pullbackUnitIso κ⟩
  | succ r ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨t⟩ := nonempty_tensorModules_iso ((Scheme.Modules.pullback κ).obj (twistOver n U 1))
      ((Scheme.Modules.pullback κ).obj (twistOver n U (r : ℤ)))
    have h : (1 : ℤ) + r = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    exact ⟨(Scheme.Modules.pullback κ).mapIso
      ((twistOverMulIso n U 1 r ≪≫ eqToIso (congrArg (twistOver n U) h)).symm) ≪≫
      Stacks.RelativeVeryAmple.pullbackTensorModulesIso κ _ _ ≪≫ t ≪≫ (e ⊗ᵢ i)⟩

/-- The direct image of the structure sheaf tensored with an invertible module is the direct image
of the pullback of the module. -/
theorem nonempty_tensorModules_pushforward_unit_iso {C X : Scheme.{u}} (f : C ⟶ X) (G : X.Modules)
    [Stacks.Ample.IsInvertibleModule X G] :
    Nonempty (Stacks.RelativeVeryAmple.tensorModules X
        ((Scheme.Modules.pushforward f).obj (Stacks.Ample.unitModule C)) G ≅
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj G)) := by
  have hG : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property G :=
    ‹Stacks.Ample.IsInvertibleModule X G›
  obtain ⟨t⟩ := nonempty_tensorModules_iso (Stacks.Ample.unitModule C)
    ((Scheme.Modules.pullback f).obj G)
  exact ⟨((Stacks.ProjectionFormula.pushforwardTensorRightNatIso f G).app
    (Stacks.Ample.unitModule C)).symm ≪≫ (Scheme.Modules.pushforward f).mapIso (t ≪≫ λ_ _)⟩

/-- Let `κ` be a map from `C` to projective space over `U` and `N` the pullback of `𝒪(1)`. If a
module on projective space is the direct image of the structure sheaf of `C`, the direct image to
`U` of its twist by `r` is the direct image of the `r`-th tensor power of `N`. -/
theorem nonempty_pushforward_twist_iso {C U : Scheme.{u}} {n : ℕ}
    (κ : C ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n U)
    {F : (Stacks.AlgebraicGeometry.projectiveSpaceOver n U).Modules}
    (eF : F ≅ (Scheme.Modules.pushforward κ).obj (Stacks.Ample.unitModule C)) {N : C.Modules}
    (e : (Scheme.Modules.pullback κ).obj (twistOver n U 1) ≅ N) (r : ℕ) {p : C ⟶ U}
    (hp : κ ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U) = p) :
    Nonempty ((Scheme.Modules.pushforward
        (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U)).obj (twist (r : ℤ) F) ≅
      (Scheme.Modules.pushforward p).obj (TauCeti.tensorPow N r)) := by
  subst hp
  obtain ⟨i₁⟩ := nonempty_tensorModules_pushforward_unit_iso κ (twistOver n U (r : ℤ))
  obtain ⟨i₂⟩ := nonempty_pullback_twistOver_iso_tensorPow κ e r
  exact ⟨(Scheme.Modules.pushforward
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U)).mapIso
      (Stacks.RelativeVeryAmple.tensorModulesMapIso _ eF (Iso.refl _) ≪≫ i₁ ≪≫
        (Scheme.Modules.pushforward κ).mapIso i₂) ≪≫
    (Scheme.Modules.pushforwardComp κ _).app _⟩

end HodgeAtoms.Stack
