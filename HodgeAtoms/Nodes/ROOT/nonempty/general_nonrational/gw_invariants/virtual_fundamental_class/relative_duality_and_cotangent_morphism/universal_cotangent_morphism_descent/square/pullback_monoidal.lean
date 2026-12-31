module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The comparison between successive derived pullbacks around a 2-commutative square
of Deligne–Mumford stacks is monoidal. -/
theorem cotangentSquarePullback_isMonoidal {U M T V : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (g : StackInGroupoids.Hom T M)
    (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := M.toSchPseudofunctor)) (k.vcomp π) (π'.vcomp g))
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V) :
    letI iπ : (dmStackDerivedPullback π hM hU).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
    letI ig : (dmStackDerivedPullback g hM hT).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
    letI ik : (dmStackDerivedPullback k hU hV).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism k hU hV)
    letI iπ' : (dmStackDerivedPullback π' hT hV).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π' hT hV)
    let θ := (dmDerivedPullbackCompIso g π' hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV e).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
    NatTrans.IsMonoidal θ.hom := by
  intro θ
  letI iπ : (dmStackDerivedPullback π hM hU).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
  letI ig : (dmStackDerivedPullback g hM hT).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
  letI ik : (dmStackDerivedPullback k hU hV).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism k hU hV)
  letI iπ' : (dmStackDerivedPullback π' hT hV).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π' hT hV)
  haveI hAdd : ∀ {A B : StackInGroupoids.{0}} (a : Sheaf.RingedToposMorphism (Ret A) (Ret B)),
      (Sheaf.modulePullback (Ret A) (Ret B) a).Additive := fun {A B} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret A) (Ret B) a).choose
  haveI hDer : ∀ {A B : StackInGroupoids.{0}} (a : Sheaf.RingedToposMorphism (Ret A) (Ret B)),
      Functor.HasLeftDerivedFunctor
        ((Sheaf.modulePullback (Ret A) (Ret B) a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := fun {A B} a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret A) (Ret B) a).choose_spec.2
  have coh := Sheaf.pullback_monoidal_coherence.{1}
  have compMono {W : StackInGroupoids.{0}} (a : StackInGroupoids.Hom W M)
      (b : StackInGroupoids.Hom V W) (hW : IsDeligneMumford W) :
      letI ia : (dmStackDerivedPullback a hM hW).Braided :=
        Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism a hM hW)
      letI ib : (dmStackDerivedPullback b hW hV).Braided :=
        Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism b hW hV)
      letI iab : (dmStackDerivedPullback (b.vcomp a) hM hV).Braided :=
        Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (b.vcomp a) hM hV)
      NatTrans.IsMonoidal (dmDerivedPullbackCompIso a b hM hW hV).hom := by
    letI ia : (dmStackDerivedPullback a hM hW).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism a hM hW)
    letI ib : (dmStackDerivedPullback b hW hV).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism b hW hV)
    letI iab : (dmStackDerivedPullback (b.vcomp a) hM hV).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (b.vcomp a) hM hV)
    let F := inducedEtaleRingedToposMorphism a hM hW
    let G := inducedEtaleRingedToposMorphism b hW hV
    let N := Sheaf.ringedToposTotalLeftPullback (Ret M) (Ret V)
      (Sheaf.RingedToposMorphism.comp F G)
    letI iN : N.Braided := Sheaf.pullback_symmetric_monoidal (Ret M) (Ret V) _
    let α := etaleRingedToposCompositionIso a b hM hW hV
    let t : dmStackDerivedPullback (b.vcomp a) hM hV ⟶ N :=
      (Sheaf.totalPullbackTwoMorphismComparison α).hom
    let s : N ⟶ dmStackDerivedPullback a hM hW ⋙ dmStackDerivedPullback b hW hV :=
      (Sheaf.totalPullbackCompositionComparison F G).hom
    have ht : NatTrans.IsMonoidal t := coh.2.2 α
    have hs : NatTrans.IsMonoidal s := coh.2.1 F G
    have eq : (dmDerivedPullbackCompIso a b hM hW hV).hom = t ≫ s :=
      congrArg Iso.hom (dmDerivedPullbackCompIso_eq a b hM hW hV)
    rw [eq]
    exact NatTrans.IsMonoidal.comp t s
  letI i₁ : (dmStackDerivedPullback (π'.vcomp g) hM hV).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (π'.vcomp g) hM hV)
  letI i₂ : (dmStackDerivedPullback (k.vcomp π) hM hV).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (k.vcomp π) hM hV)
  let c₁ := dmDerivedPullbackCompIso g π' hM hT hV
  let c₂ := dmDerivedPullbackCompIso π k hM hU hV
  let τ := dmEtaleDerivedTwoMorphism hM hV e
  have hc₁ : NatTrans.IsMonoidal c₁.hom := compMono g π' hT
  have hc₂ : NatTrans.IsMonoidal c₂.hom := compMono π k hU
  have hτ : NatTrans.IsMonoidal τ.hom := by
    dsimp only [τ]
    rw [dmEtaleDerivedTwoMorphism_eq]
    exact coh.2.2 (etaleRingedToposTwoCellIso hM hV e)
  have hθ : θ.hom = c₁.inv ≫ τ.inv ≫ c₂.hom := rfl
  rw [hθ]
  haveI : NatTrans.IsMonoidal τ.inv := inferInstance
  haveI : NatTrans.IsMonoidal c₁.inv := inferInstance
  exact NatTrans.IsMonoidal.comp _ _

end HodgeAtoms.Stack
