module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Monoidality for the specific composition isomorphism used by the
descended cotangent maps, followed by the triangle two-cell. -/
theorem forgettingCotangentTriangle_isMonoidal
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
      ((dmDerivedPullbackCompIso q eHom hT hP hU).symm ≪≫ dmEtaleDerivedTwoMorphism hT hU a).hom := by
  let ρ := inducedEtaleRingedToposMorphism q hT hP
  let i := inducedEtaleRingedToposMorphism eHom hP hU
  let ν := inducedEtaleRingedToposMorphism k hT hU
  let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
  let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
  let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
  let : Lρ.Braided := Sheaf.pullback_symmetric_monoidal _ _ ρ
  let : Li.Braided := Sheaf.pullback_symmetric_monoidal _ _ i
  let : Lν.Braided := Sheaf.pullback_symmetric_monoidal _ _ ν
  have hAdd : ∀ {Y Z : StackInGroupoids.{u}}
      (a : Sheaf.RingedToposMorphism (Ret Y) (Ret Z)),
      (Sheaf.modulePullback (Ret Y) (Ret Z) a).Additive := fun {Y Z} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret Y) (Ret Z) a).choose
  have hDer : ∀ {Y Z : StackInGroupoids.{u}}
      (a : Sheaf.RingedToposMorphism (Ret Y) (Ret Z)),
      Functor.HasLeftDerivedFunctor
        ((Sheaf.modulePullback (Ret Y) (Ret Z) a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := fun {Y Z} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret Y) (Ret Z) a).choose_spec.2
  have coh := Sheaf.pullback_monoidal_coherence.{u + 1}
  let eComp := etaleRingedToposCompositionIso q eHom hT hP hU
  let M := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret T)
    (inducedEtaleRingedToposMorphism (eHom.vcomp q) hT hU)
  let N := Sheaf.ringedToposTotalLeftPullback (Ret S) (Ret T)
    (Sheaf.RingedToposMorphism.comp ρ i)
  let : M.Braided := Sheaf.pullback_symmetric_monoidal (Ret S)
    (Ret T) _
  let : N.Braided := Sheaf.pullback_symmetric_monoidal (Ret S)
    (Ret T) _
  let c : M ≅ Lρ ⋙ Li :=
    dmDerivedPullbackCompIso q eHom hT hP hU
  have hc : NatTrans.IsMonoidal c.hom := by
    let t₁ : M ⟶ N := (Sheaf.totalPullbackTwoMorphismComparison eComp).hom
    let t₂ : N ⟶ Lρ ⋙ Li := (Sheaf.totalPullbackCompositionComparison ρ i).hom
    have hh : c.hom = t₁ ≫ t₂ := congrArg Iso.hom (dmDerivedPullbackCompIso_eq q eHom hT hP hU)
    have ht₁ : NatTrans.IsMonoidal t₁ := coh.2.2 eComp
    have ht₂ : NatTrans.IsMonoidal t₂ := coh.2.1 ρ i
    rw [hh]
    exact NatTrans.IsMonoidal.comp t₁ t₂
  let τ : M ≅ Lν := dmEtaleDerivedTwoMorphism hT hU a
  have hτ : NatTrans.IsMonoidal τ.hom := by
    let e := etaleRingedToposTwoCellIso hT hU a
    let u₀ : M ⟶ Lν := (Sheaf.totalPullbackTwoMorphismComparison e).hom
    have hh : τ.hom = u₀ := congrArg Iso.hom (dmEtaleDerivedTwoMorphism_eq hT hU a)
    have hu : NatTrans.IsMonoidal u₀ := coh.2.2 e
    exact hh.symm ▸ hu
  have : NatTrans.IsMonoidal c.inv := inferInstance
  exact NatTrans.IsMonoidal.comp c.inv τ.hom

end HodgeAtoms.Stack
