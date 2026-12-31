module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_square

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S X' S' : StackInGroupoids.{u}}
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
variable (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
variable (e : g ≫ f ≅ f' ≫ h)
variable (A : RelativeDmCotangentPresentation f) (B C : RelativeDmCotangentPresentation f')
variable [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
  (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
variable [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
  (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]


set_option backward.isDefEq.respectTransparency false in
/-- On a module in degree `n`, the derived identity-pullback comparison is the single
pullback comparison followed by the ordinary identity identification. -/
theorem dmDerivedPullbackIdentityIso_single (n : ℤ) :
    let R' := structureSheafCommRing X'.toSchPseudofunctor
    let E := SheafOfModules.{u+1} (ringCatSheaf R')
    let w := inducedEtaleRingedToposMorphism (𝟙 X'.toSchPseudofunctor) hX' hX'
    let m := modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X' hX') ≪≫ modulePullbackIdIso R'
    ∀ M : E, (dmDerivedPullbackIdentityIso X' hX').hom.app ((DerivedCategory.singleFunctor E n).obj M) =
      ringedToposSinglePullbackComparison w n M ≫ (DerivedCategory.singleFunctor E n).map (m.hom.app M) := by
  intro R' E w m M
  let h₁ := modulePullback_preserves_kflat_and_quasi_iso R' R' w
  let h₂ := modulePullback_preserves_kflat_and_quasi_iso R' R' (RingedToposMorphism.id R')
  letI := h₁.choose
  letI := h₂.choose
  letI := h₁.choose_spec.2
  letI := h₂.choose_spec.2
  have he := congrArg (fun i => i.hom.app ((DerivedCategory.singleFunctor E n).obj M))
    (dmDerivedPullbackIdentityIso_eq hX')
  exact he.trans (ringedToposSinglePullbackComparison_two_identity R' w
    (etaleRingedToposIdentityIso X' hX') n M)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- If the identity square respects the chosen maps to modules in degree n,
the comparison of those modules carries a chosen representative for B to one for C. -/
theorem RepresentsInDegree.change_target (n : ℤ) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let R' := structureSheafCommRing X'.toSchPseudofunctor
    let E := SheafOfModules.{u+1} (ringCatSheaf R')
    let v := inducedEtaleRingedToposMorphism g hX hX'
    let F := modulePullback R R' v
    let L := dmStackDerivedPullback g hX hX'
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R R' v).choose
    let α := ringedToposPullbackCochainComparison R R' v
    let i := 𝟙 X'.toSchPseudofunctor
    let j := 𝟙 S'.toSchPseudofunctor
    let cell : i ≫ f' ≅ f' ≫ j := (Bicategory.leftUnitor f') ≪≫ (Bicategory.rightUnitor f').symm
    let D := dmStackDerivedPullback i hX' hX'
    let w := inducedEtaleRingedToposMorphism i hX' hX'
    let m := modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X' hX') ≪≫ modulePullbackIdIso R'
    let δ := fun T => (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A T).val
    let d := (RelativeDmCotangentDescent hX' hX' hS' hS' f' f' i j cell B C).val
    ∀ {M M' : E} (t : B.cotangentObject hX' hS' ⟶ (DerivedCategory.singleFunctor E n).obj M)
      (t' : C.cotangentObject hX' hS' ⟶ (DerivedCategory.singleFunctor E n).obj M')
      (c : (modulePullback R' R' w).obj M ⟶ M')
      (_ : d ≫ t' = D.map t ≫ ringedToposSinglePullbackComparison w n M ≫
        (DerivedCategory.singleFunctor E n).map c)
      {K : CochainComplex (SheafOfModules.{u+1} (ringCatSheaf R)) ℤ}
      (ψ : DerivedCategory.Q.obj K ⟶ A.cotangentObject hX hS)
      {Y : SheafOfModules.{u+1} (ringCatSheaf R)} (l : K.X n ⟶ Y) (γ : F.obj Y ⟶ M),
      RepresentsInDegree F L α n K M (L.map ψ ≫ δ B ≫ t) (F.map l ≫ γ) →
      RepresentsInDegree F L α n K M' (L.map ψ ≫ δ C ≫ t') (F.map l ≫ γ ≫ m.inv.app M ≫ c) := by
  intro R R' E v F L α i j cell D w m δ d M M' t t' c hc K ψ Y l γ hγ
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R R' v).choose
  let η := dmDerivedPullbackIdentityIso X' hX'
  let Sₙ := DerivedCategory.singleFunctor E n
  have hδ : δ B ≫ η.inv.app (B.cotangentObject hX' hS') ≫ d = δ C :=
    dmCotangentComparisonChangeTarget hX hX' hS hS' g h e A B C
  have hη := dmDerivedPullbackIdentityIso_single hX' n M
  exact RepresentsInDegree.change_target_of_square (F := F) (L := L) (α := α) (n := n)
    m η (L.map ψ) (δ B) (δ C) d t t' c (ringedToposSinglePullbackComparison w n M)
    hδ hc hη l γ hγ

end HodgeAtoms.Stack
