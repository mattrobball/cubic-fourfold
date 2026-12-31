module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.projection_morphism_monoidal_mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_fibre_product_pullback_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_fibre_product_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Naturality of the two canonical projection morphisms under derived base change. -/
@[blueprint "dm_projection_morphism_base_change_square"]
theorem dmProjectionMorphismBaseChangeSquare
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(S)))) :
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let ψ := inducedEtaleRingedToposMorphism g hS hT
    let π := inducedEtaleRingedToposMorphism p hX hP
    let ρ := inducedEtaleRingedToposMorphism q hT hP
    let Lφ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret X) φ
    let Lψ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret T) ψ
    let Lπ := Sheaf.ringedToposTotalLeftPullback (Ret X) (Ret P) π
    let Rφ := unboundedTotalDirectImage φ
    let Rρ := unboundedTotalDirectImage ρ
    letI : Lψ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T) ψ
    letI : Lπ.Braided := Sheaf.pullback_symmetric_monoidal (Ret X) (Ret P) π
    let θ := dmEtaleDerivedFibreProductPullbackComparison f g hX hS hT hP
    let b := dmDerivedBaseChangeComparison f g hX hS hT hP
    let γ := (Sheaf.canonicalProjectionMorphism (Ret S) (Ret X) φ).1
    let γ' := (Sheaf.canonicalProjectionMorphism (Ret T) (Ret P) ρ).1
    Lψ.map (γ A K) ≫ b.app (A ⊗ Lφ.obj K) ≫
        Rρ.map ((Functor.Monoidal.μIso Lπ A (Lφ.obj K)).inv ≫
          tensorHom (𝟙 (Lπ.obj A)) (θ.inv.app K)) =
      (Functor.Monoidal.μIso Lψ (Rφ.obj A) K).inv ≫
        tensorHom (b.app A) (𝟙 (Lψ.obj K)) ≫ γ' (Lπ.obj A) (Lψ.obj K) := by
  intro P p q φ ψ π ρ Lφ Lψ Lπ Rφ Rρ θ b γ γ'
  let Lρ := Sheaf.ringedToposTotalLeftPullback (Ret T) (Ret P) ρ
  letI iφ : Lφ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret X) φ
  letI iψ : Lψ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T) ψ
  letI iπ : Lπ.Braided := Sheaf.pullback_symmetric_monoidal (Ret X) (Ret P) π
  letI iρ : Lρ.Braided := Sheaf.pullback_symmetric_monoidal (Ret T) (Ret P) ρ
  let θ' : Lψ ⋙ Lρ ≅ Lφ ⋙ Lπ := θ
  let adjφ := (Sheaf.derivedPullbackDirectImageAdjunction (Ret S) (Ret X) φ).derivedAdj
  let adjρ := (Sheaf.derivedPullbackDirectImageAdjunction (Ret T) (Ret P) ρ).derivedAdj
  have hb : b = mateEquiv adjφ adjρ θ'.hom := rfl
  haveI hθ : NatTrans.IsMonoidal θ'.hom :=
    dmEtaleDerivedFibreProductPullbackComparison_isMonoidal f g hX hS hT hP
  have key := projectionMorphismMonoidalMateSquare Lφ Rφ Lψ Lπ Lρ Rρ adjφ adjρ θ' A K
  have hγ : γ = fun E K₀ => adjφ.homEquiv (Rφ.obj E ⊗ K₀) (E ⊗ Lφ.obj K₀)
      ((Functor.Monoidal.μIso Lφ (Rφ.obj E) K₀).inv ≫
        tensorHom (adjφ.counit.app E) (𝟙 (Lφ.obj K₀))) :=
    (Sheaf.canonicalProjectionMorphism (Ret S) (Ret X) φ).2.1
  have hγ' : γ' = fun E K₀ => adjρ.homEquiv (Rρ.obj E ⊗ K₀) (E ⊗ Lρ.obj K₀)
      ((Functor.Monoidal.μIso Lρ (Rρ.obj E) K₀).inv ≫
        tensorHom (adjρ.counit.app E) (𝟙 (Lρ.obj K₀))) :=
    (Sheaf.canonicalProjectionMorphism (Ret T) (Ret P) ρ).2.1
  rw [hγ, hγ', hb]
  exact key

end HodgeAtoms.Stack
