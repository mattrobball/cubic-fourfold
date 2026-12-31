module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
public import HodgeAtoms.Nodes.def.stack_layer.geometric_point
public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.padding
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The object of the Grothendieck construction associated to a geometric point of a stack. -/
def geometricPointCoGrothendieck {X : StackInGroupoids.{u}} (gp : GeometricPoint X) :
    X.toSchPseudofunctor.CoGrothendieck := by
  classical
  letI := gp.instField
  letI := gp.instIsAlgClosed
  let S : Scheme.{u} := Spec (CommRingCat.of gp.K)
  let fib : X.toSchPseudofunctor.obj ⟨op S⟩ :=
    (gp.point.app ⟨op S⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S))
  exact ⟨S, fib⟩

section PresentationFacts

variable {S : Scheme.{u}} {r : ℕ} {F : FppfSliceStack S}
  (hF : IsDeligneMumford (OnBase F).X)
  {H : DifferentialStackModules (OnBase F).X}
  {hH : (SheafOfModules.isQuasicoherent
    (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H}
  {lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
    (groupSchemeActionTriple_isDeligneMumford
      (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
    H}

/-- If a character occurs in both presentations, the corresponding ordinary bundles have
isomorphic carriers. -/
theorem movingWeightBundlePresentation_carrierIso_of_mem
    (N N' : MovingWeightBundlePresentation r F hF H hH lin)
    (χ : Fin r →₀ ℤ) (hχ : χ ∈ N.characters) (hχ' : χ ∈ N'.characters) :
    Nonempty ((N.bundle ⟨χ, hχ⟩).carrier ≅ (N'.bundle ⟨χ, hχ'⟩).carrier) := by
  classical
  let Y : StackOver S := OnBase F
  let Ffun := SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom
  haveI := Stacks.SheafOfModules.RestrictScalars.isEquivalence.{u + 1}
    (structureSheafComparison Y.X).hom
  haveI : Ffun.Full := CategoryTheory.Functor.IsEquivalence.full
  haveI : Ffun.Faithful := CategoryTheory.Functor.IsEquivalence.faithful
  let eP : Ffun.obj (stackFiniteLocallyFree_toEtale (N.bundle ⟨χ, hχ⟩)) ≅
      Ffun.obj (stackFiniteLocallyFree_toEtale (N'.bundle ⟨χ, hχ'⟩)) :=
    (N.realization ⟨χ, hχ⟩).trans (N'.realization ⟨χ, hχ'⟩).symm
  let eEt : stackFiniteLocallyFree_toEtale (N.bundle ⟨χ, hχ⟩) ≅
      stackFiniteLocallyFree_toEtale (N'.bundle ⟨χ, hχ'⟩) := Ffun.preimageIso eP
  exact ⟨etaleIso_carrierIsoVar Y hF (N.bundle ⟨χ, hχ⟩) (N'.bundle ⟨χ, hχ'⟩)
    (N.hasRank ⟨χ, hχ⟩) (N'.hasRank ⟨χ, hχ'⟩) eEt⟩

/-- A bundle whose weight subsheaf is zero has zero small étale realization. -/
theorem movingWeightBundlePresentation_toEtale_isZero_of_weightSubsheaf_isZero
    (N : MovingWeightBundlePresentation r F hF H hH lin)
    (χ : Fin r →₀ ℤ) (hχ : χ ∈ N.characters)
    (hW : Limits.IsZero (moduleWeightSubsheaf r F hF H hH lin (Multiplicative.ofAdd χ))) :
    Limits.IsZero (stackFiniteLocallyFree_toEtale (N.bundle ⟨χ, hχ⟩)) := by
  classical
  let Y : StackOver S := OnBase F
  let W := moduleWeightSubsheaf r F hF H hH lin (Multiplicative.ofAdd χ)
  have hWdual : Limits.IsZero W.dual := by
    have h := HodgeAtoms.isZero_ihom_of_isZero hW
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor)))
    exact h
  let Ffun := SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom
  haveI := Stacks.SheafOfModules.RestrictScalars.isEquivalence.{u + 1}
    (structureSheafComparison Y.X).hom
  haveI : Ffun.Full := CategoryTheory.Functor.IsEquivalence.full
  haveI : Ffun.Faithful := CategoryTheory.Functor.IsEquivalence.faithful
  have hrest : Limits.IsZero (Ffun.obj (stackFiniteLocallyFree_toEtale (N.bundle ⟨χ, hχ⟩))) :=
    CategoryTheory.Limits.IsZero.of_iso hWdual (N.realization ⟨χ, hχ⟩)
  exact CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero Ffun _ hrest

/-- Isomorphic constant-rank bundles have equal ranks, evaluated at any geometric point. -/
theorem rank_eq_of_carrierIso_of_geometricPoint
    {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (M M' : StackFiniteLocallyFreeModule Y.X) (e : M.carrier ≅ M'.carrier)
    {rM rM' : ℕ}
    (hM : ∀ x t, (M.pullback x).rank t = rM)
    (hM' : ∀ x t, (M'.pullback x).rank t = rM')
    (gp : GeometricPoint Y.X) : rM = rM' := by
  classical
  letI := gp.instField
  letI := gp.instIsAlgClosed
  let y := geometricPointCoGrothendieck gp
  let t : y.base := IsLocalRing.closedPoint gp.K
  calc rM = (M.pullback y).rank t := (hM y t).symm
    _ = (M'.pullback y).rank t := stackFiniteLocallyFree_rank_eq_of_iso e y t
    _ = rM' := hM' y t

/-- A character present in both presentations has the same rank in both. -/
theorem movingWeightBundlePresentation_rank_eq_of_mem
    (N N' : MovingWeightBundlePresentation r F hF H hH lin)
    (χ : Fin r →₀ ℤ) (hχ : χ ∈ N.characters) (hχ' : χ ∈ N'.characters)
    (gp : GeometricPoint (OnBase F).X) :
    N.rank ⟨χ, hχ⟩ = N'.rank ⟨χ, hχ'⟩ := by
  classical
  obtain ⟨e⟩ := movingWeightBundlePresentation_carrierIso_of_mem hF N N' χ hχ hχ'
  exact rank_eq_of_carrierIso_of_geometricPoint hF
    (N.bundle ⟨χ, hχ⟩) (N'.bundle ⟨χ, hχ'⟩) e
    (N.hasRank ⟨χ, hχ⟩) (N'.hasRank ⟨χ, hχ'⟩) gp

/-- A character present in one presentation and absent in the other has rank zero. -/
theorem movingWeightBundlePresentation_rank_eq_zero_of_mem_notMem
    (N N' : MovingWeightBundlePresentation r F hF H hH lin)
    (χ : Fin r →₀ ℤ) (hχ : χ ∈ N.characters) (hχ' : χ ∉ N'.characters)
    (gp : GeometricPoint (OnBase F).X) :
    N.rank ⟨χ, hχ⟩ = 0 := by
  classical
  let Y : StackOver S := OnBase F
  have hχ0 : χ ≠ 0 := by
    intro hzero
    exact N.moving (by rwa [hzero] at hχ)
  have hW : Limits.IsZero
      (moduleWeightSubsheaf r F hF H hH lin (Multiplicative.ofAdd χ)) :=
    N'.complete χ hχ0 hχ'
  have hEt := movingWeightBundlePresentation_toEtale_isZero_of_weightSubsheaf_isZero hF
    N χ hχ hW
  let M := N.bundle ⟨χ, hχ⟩
  have hM : ∀ x t, (M.pullback x).rank t = N.rank ⟨χ, hχ⟩ := N.hasRank ⟨χ, hχ⟩
  letI := gp.instField
  letI := gp.instIsAlgClosed
  let y := geometricPointCoGrothendieck gp
  let t : y.base := IsLocalRing.closedPoint gp.K
  have hz : (M.pullback y).rank t = 0 :=
    stackFiniteLocallyFree_rank_eq_zero_of_toEtale_isZero Y hF M hM hEt y t
  calc N.rank ⟨χ, hχ⟩ = (M.pullback y).rank t := (hM y t).symm
    _ = 0 := hz

end PresentationFacts

end HodgeAtoms.Stack
