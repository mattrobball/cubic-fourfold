module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence

/-!
# The derived triangle comparison is monoidal
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- For a triangle of Deligne-Mumford stacks with a chosen invertible 2-cell, the comparison of the
composite derived pullback with the derived pullback along the third side is monoidal. -/
@[blueprint "dm_etale_derived_triangle_comparison_is_monoidal"]
theorem dmEtaleDerivedTriangleComparison_isMonoidal
    {S T P : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P S)
    (eHom : StackInGroupoids.Hom T P)
    (k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (eHom.vcomp q) k)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford S)
    (hU : IsDeligneMumford T) :
    letI : (dmStackDerivedPullback q hT hP).Braided :=
      Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P)
        (inducedEtaleRingedToposMorphism q hT hP)
    letI : (dmStackDerivedPullback eHom hP hU).Braided :=
      Sheaf.pullback_symmetric_monoidal (Ret P) (Ret T)
        (inducedEtaleRingedToposMorphism eHom hP hU)
    letI : (dmStackDerivedPullback k hT hU).Braided :=
      Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T)
        (inducedEtaleRingedToposMorphism k hT hU)
    NatTrans.IsMonoidal
      (dmEtaleDerivedTriangleComparison q eHom k a hP hT hU).hom := by
  let ρ := inducedEtaleRingedToposMorphism q hT hP
  let i := inducedEtaleRingedToposMorphism eHom hP hU
  let ν := inducedEtaleRingedToposMorphism k hT hU
  let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
  let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
  let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
  let α := dmEtaleDerivedTriangleComparison q eHom k a hP hT hU
  letI : Lρ.Braided := Sheaf.pullback_symmetric_monoidal _ _ ρ
  letI : Li.Braided := Sheaf.pullback_symmetric_monoidal _ _ i
  letI : Lν.Braided := Sheaf.pullback_symmetric_monoidal _ _ ν
  haveI hAdd : ∀ {Y Z : StackInGroupoids.{u}}
      (a : Sheaf.RingedToposMorphism (Ret Y) (Ret Z)),
      (Sheaf.modulePullback (Ret Y) (Ret Z) a).Additive := fun {Y Z} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret Y) (Ret Z) a).choose
  haveI hDer : ∀ {Y Z : StackInGroupoids.{u}}
      (a : Sheaf.RingedToposMorphism (Ret Y) (Ret Z)),
      Functor.HasLeftDerivedFunctor
        ((Sheaf.modulePullback (Ret Y) (Ret Z) a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := fun {Y Z} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret Y) (Ret Z) a).choose_spec.2
  have coh := Sheaf.pullback_monoidal_coherence.{u + 1}
  obtain ⟨eComp, heComp⟩ :=
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec).2.1 hT hP hU q eHom
  let M := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret T)
    (inducedEtaleRingedToposMorphism (eHom.vcomp q) hT hU)
  let N := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret T)
    (Sheaf.RingedToposMorphism.comp ρ i)
  letI : M.Braided := Sheaf.pullback_symmetric_monoidal (Ret S)
    (Ret T) _
  letI : N.Braided := Sheaf.pullback_symmetric_monoidal (Ret S)
    (Ret T) _
  let c : M ≅ Lρ ⋙ Li :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hT hP hU q eHom
  have hc : NatTrans.IsMonoidal c.hom := by
    let t₁ : M ⟶ N := (Sheaf.totalPullbackTwoMorphismComparison eComp).hom
    let t₂ : N ⟶ Lρ ⋙ Li := (Sheaf.totalPullbackCompositionComparison ρ i).hom
    have hh : c.hom = t₁ ≫ t₂ := congrArg Iso.hom heComp
    haveI ht₁ : NatTrans.IsMonoidal t₁ := coh.2.2 eComp
    haveI ht₂ : NatTrans.IsMonoidal t₂ := coh.2.1 ρ i
    rw [hh]
    exact NatTrans.IsMonoidal.comp t₁ t₂
  let τ : M ≅ Lν := dmEtaleDerivedTwoMorphism hT hU a
  have hτ : NatTrans.IsMonoidal τ.hom :=
    coh.2.2 (etaleRingedToposTwoCellIso hT hU a)
  have hα : α.hom = c.inv ≫ τ.hom := by
    have h1 : α = c.symm ≪≫ τ := by
      show dmEtaleDerivedTriangleComparison q eHom k a hP hT hU =
        c.symm ≪≫ τ
      rw [dmEtaleDerivedTriangleComparison_eq q eHom k a hP hT hU]
    rw [h1]
    rfl
  letI : (dmStackDerivedPullback q hT hP).Braided :=
    Sheaf.pullback_symmetric_monoidal (Ret S) (Ret P)
      (inducedEtaleRingedToposMorphism q hT hP)
  letI : (dmStackDerivedPullback eHom hP hU).Braided :=
    Sheaf.pullback_symmetric_monoidal (Ret P) (Ret T)
      (inducedEtaleRingedToposMorphism eHom hP hU)
  letI : (dmStackDerivedPullback k hT hU).Braided :=
    Sheaf.pullback_symmetric_monoidal (Ret S) (Ret T)
      (inducedEtaleRingedToposMorphism k hT hU)
  haveI : NatTrans.IsMonoidal c.inv := inferInstance
  haveI : NatTrans.IsMonoidal α.hom := by
    rw [hα]
    exact NatTrans.IsMonoidal.comp c.inv τ.hom
  exact inferInstance

end HodgeAtoms.Stack
