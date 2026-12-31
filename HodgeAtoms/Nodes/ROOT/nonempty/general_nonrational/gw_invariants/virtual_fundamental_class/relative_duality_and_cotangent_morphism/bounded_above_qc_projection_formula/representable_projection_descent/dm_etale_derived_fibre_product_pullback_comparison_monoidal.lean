module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_fibre_product_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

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
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))


/-- The comparison `Lq^* Lg^* ≅ Lp^* Lf^*` of a 2-fibre square of Deligne–Mumford stacks is
monoidal for the composite monoidal structures of total derived pullback. -/
@[blueprint "dm_etale_derived_fibre_product_pullback_comparison_monoidal"]
theorem dmEtaleDerivedFibreProductPullbackComparison_isMonoidal {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :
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
    let Lρ := Sheaf.ringedToposTotalLeftPullback (Ret T) (Ret P) ρ
    letI : Lφ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret X) φ
    letI : Lψ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T) ψ
    letI : Lπ.Braided := Sheaf.pullback_symmetric_monoidal (Ret X) (Ret P) π
    letI : Lρ.Braided := Sheaf.pullback_symmetric_monoidal (Ret T) (Ret P) ρ
    let θ : Lψ ⋙ Lρ ≅ Lφ ⋙ Lπ := dmEtaleDerivedFibreProductPullbackComparison f g hX hS hT hP
    NatTrans.IsMonoidal θ.hom := by
  intro P p q φ ψ π ρ Lφ Lψ Lπ Lρ θ
  letI iφ : Lφ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret X) φ
  letI iψ : Lψ.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T) ψ
  letI iπ : Lπ.Braided := Sheaf.pullback_symmetric_monoidal (Ret X) (Ret P) π
  letI iρ : Lρ.Braided := Sheaf.pullback_symmetric_monoidal (Ret T) (Ret P) ρ
  haveI hAdd : ∀ {A B : StackInGroupoids.{u}} (a : Sheaf.RingedToposMorphism (Ret A) (Ret B)),
      (Sheaf.modulePullback (Ret A) (Ret B) a).Additive := fun {A B} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret A) (Ret B) a).choose
  haveI hDer : ∀ {A B : StackInGroupoids.{u}} (a : Sheaf.RingedToposMorphism (Ret A) (Ret B)),
      Functor.HasLeftDerivedFunctor
        ((Sheaf.modulePullback (Ret A) (Ret B) a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := fun {A B} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret A) (Ret B) a).choose_spec.2
  have coh := Sheaf.pullback_monoidal_coherence.{u + 1}
  obtain ⟨e₁, he₁⟩ := (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec).2.1 hS hT hP g q
  obtain ⟨e₂, he₂⟩ := (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec).2.1 hS hX hP f p
  let M₁ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret P)
    (inducedEtaleRingedToposMorphism (q.vcomp g) hS hP)
  let M₂ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret P)
    (inducedEtaleRingedToposMorphism (p.vcomp f) hS hP)
  let N₁ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret P) (Sheaf.RingedToposMorphism.comp ψ ρ)
  let N₂ := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret P) (Sheaf.RingedToposMorphism.comp φ π)
  letI iM₁ : M₁.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P) _
  letI iM₂ : M₂.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P) _
  letI iN₁ : N₁.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P) _
  letI iN₂ : N₂.Braided := Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P) _
  let c₁ : M₁ ≅ Lψ ⋙ Lρ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q
  let c₂ : M₂ ≅ Lφ ⋙ Lπ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p
  have hc₁ : NatTrans.IsMonoidal c₁.hom := by
    let t₁ : M₁ ⟶ N₁ := (Sheaf.totalPullbackTwoMorphismComparison e₁).hom
    let t₂ : N₁ ⟶ Lψ ⋙ Lρ := (Sheaf.totalPullbackCompositionComparison ψ ρ).hom
    have hh : c₁.hom = t₁ ≫ t₂ := congrArg Iso.hom he₁
    haveI h₁ : NatTrans.IsMonoidal t₁ := coh.2.2 e₁
    haveI h₂ : NatTrans.IsMonoidal t₂ := coh.2.1 ψ ρ
    rw [hh]
    exact NatTrans.IsMonoidal.comp t₁ t₂
  have hc₂ : NatTrans.IsMonoidal c₂.hom := by
    let t₁ : M₂ ⟶ N₂ := (Sheaf.totalPullbackTwoMorphismComparison e₂).hom
    let t₂ : N₂ ⟶ Lφ ⋙ Lπ := (Sheaf.totalPullbackCompositionComparison φ π).hom
    have hh : c₂.hom = t₁ ≫ t₂ := congrArg Iso.hom he₂
    haveI h₁ : NatTrans.IsMonoidal t₁ := coh.2.2 e₂
    haveI h₂ : NatTrans.IsMonoidal t₂ := coh.2.1 φ π
    rw [hh]
    exact NatTrans.IsMonoidal.comp t₁ t₂
  let τ : M₂ ≅ M₁ := (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} f g))
  have hτ : NatTrans.IsMonoidal τ.hom :=
    coh.2.2 (etaleRingedToposTwoCellIso hS hP (twoFibreProductComm.{u, u + 1} f g))
  have hθ : θ.hom = c₁.inv ≫ τ.inv ≫ c₂.hom := rfl
  rw [hθ]
  haveI : NatTrans.IsMonoidal τ.inv := inferInstance
  haveI : NatTrans.IsMonoidal c₁.inv := inferInstance
  exact NatTrans.IsMonoidal.comp _ _

end HodgeAtoms.Stack
