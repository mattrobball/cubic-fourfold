module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

/-!
# The derived isomorphism of a linearized complex and its terms
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY
local notation "cochain" => ComplexShape.up ℤ

variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)

attribute [local instance] dmModulePullback_additive

section General

variable {U : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom U X) (hU : IsDeligneMumford U)
  (C : CochainComplex (DifferentialStackModules X) ℤ)
  (f : ∀ n : ℤ, (dmModulePullback p hX hU).obj (C.X n) ⟶ (dmModulePullback a hX hU).obj (C.X n))
  (hf : ∀ n : ℤ, (dmModulePullback p hX hU).map (C.d n (n + 1)) ≫ f (n + 1) =
    f n ≫ (dmModulePullback a hX hU).map (C.d n (n + 1)))
  (hi : ∀ n, IsIso (f n))
  (hP : IsIso (ringedToposPullbackCochainComparison _ _ Φ(p, hX, hU)))
  (hA : IsIso (ringedToposPullbackCochainComparison _ _ Φ(a, hX, hU)))

unseal dmModulePullback in
/-- The isomorphism between the derived pullbacks of a complex along two maps of stacks given by
isomorphisms between the pullbacks of the terms. -/
private noncomputable def derivedIsoOfTerms :
    (dmStackDerivedPullback p hX hU).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback a hX hU).obj (DerivedCategory.Q.obj C) := by
  let φ := inducedEtaleRingedToposMorphism p hX hU
  let ψ := inducedEtaleRingedToposMorphism a hX hU
  let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing U.toSchPseudofunctor) φ
  let A := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing U.toSchPseudofunctor) ψ
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have : A.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose
  let F' := dmModulePullback p hX hU
  let A' := dmModulePullback a hX hU
  letI : F'.Additive := by
    unfold F' dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  letI : A'.Additive := by
    unfold A' dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose
  let j : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (A'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C :=
    { f := fun n => f n
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst j
        exact (hf i).symm }
  have hj : ∀ n, IsIso (j.f n) := fun n => hi n
  have hj' := HomologicalComplex.Hom.isIso_of_components j
  let m : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj C := j
  have hm : IsIso m := hj'
  have hP : IsIso (Sheaf.ringedToposPullbackCochainComparison _ _ φ) := hP
  have hA : IsIso (Sheaf.ringedToposPullbackCochainComparison _ _ ψ) := hA
  unfold dmStackDerivedPullback
  exact (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) φ).mapIso (Iso.refl _).symm ≪≫
    asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ φ).app C) ≪≫
    asIso ((DerivedCategory.Q (C := DifferentialStackModules U)).map m) ≪≫
    (asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ ψ).app C)).symm ≪≫
    (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) ψ).mapIso (Iso.refl _)

unseal dmModulePullback in
/-- The isomorphism between derived pullbacks given by the terms, followed by the comparison with the
termwise pullback, is the comparison followed by the map of complexes given by the terms. -/
private theorem derivedIsoOfTerms_comp
    (i : (dmStackDerivedPullback p hX hU).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback a hX hU).obj (DerivedCategory.Q.obj C))
    (h : i = derivedIsoOfTerms hX p a hU C f hf hi hP hA) :
    i.hom ≫ dmPullbackCochain a hX hU C = dmPullbackCochain p hX hU C ≫
      DerivedCategory.Q.map (termwiseHom (dmModulePullback p hX hU) (dmModulePullback a hX hU) C f
        hf) := by
  subst h
  apply derivedIso_comp_dmPullbackCochain
  unfold derivedIsoOfTerms
  exact ⟨_, fun n => dmModulePullback_hom_heq p a hX hU (f n), _, _, _, HEq.rfl⟩

end General

/-- The derived comparison of a linearized complex is the map of complexes given by the
linearizations of the terms. -/
theorem linearizedCochainDescentIso_comp_dmPullbackCochain {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (act : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX act hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback act.smul hX hG).map (C.d n (n + 1))) :
    (linearizedCochainDescentIso (K := DerivedCategory.Q.obj C) hX act hG hT C lin diff
        (Iso.refl (DerivedCategory.Q.obj C))).hom ≫ dmPullbackCochain act.smul hX hG C =
      dmPullbackCochain (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG C ≫
        DerivedCategory.Q.map (termwiseHom
          (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG)
          (dmModulePullback act.smul hX hG) C (fun n => (lin n).lin.hom) diff) := by
  apply derivedIsoOfTerms_comp
  case hi => exact fun n => (lin n).lin.isIso_hom
  case hP => exact (actionPullbackCochainComparison hX act hG).1
  case hA => exact (actionPullbackCochainComparison hX act hG).2
  case h =>
    unfold linearizedCochainDescentIso derivedIsoOfTerms
    rfl

end HodgeAtoms
