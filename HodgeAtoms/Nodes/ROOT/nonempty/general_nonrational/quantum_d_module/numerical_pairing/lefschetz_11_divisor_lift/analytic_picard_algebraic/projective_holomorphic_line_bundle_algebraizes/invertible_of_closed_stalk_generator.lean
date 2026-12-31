module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.JacobsonSpace
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesStalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- On a Jacobson scheme, a finitely presented sheaf of modules with a rank-one
generator at every closed stalk is invertible. -/
@[blueprint "invertible_of_closed_stalk_generator"]
theorem invertible_of_closed_stalk_generator
    (X : Scheme) [JacobsonSpace X]
    (F : SheafOfModules X.toLocallyRingedSpace.ringSheaf) [F.IsFinitePresentation]
    (h : ∀ x : X, x ∈ closedPoints X →
      ∃ m : (X.toLocallyRingedSpace.stalkFunctor x).obj F,
        Function.Bijective (LinearMap.toSpanSingleton (X.presheaf.stalk x)
          ((X.toLocallyRingedSpace.stalkFunctor x).obj F) m)) :
    TauCeti.SheafOfModules.IsInvertible F := by
  classical
  have key : ∀ x : X, x ∈ closedPoints X →
      ∃ U : Opens X, x ∈ U ∧
        Nonempty (F.over U ≅ SheafOfModules.free (R :=
          X.toLocallyRingedSpace.ringSheaf.over U) PUnit.{1}) := by
    intro x hx
    obtain ⟨m, hm⟩ := h x hx
    let Y := X.toLocallyRingedSpace
    let A := ToType (Y.presheaf.stalk x)
    let B := ToType (TopCat.Presheaf.stalk (C := RingCat)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) x)
    let N := ToType (TopCat.Presheaf.stalk F.val.presheaf x)
    let : Module A N :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) F.val x
    let : Module B N :=
      PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
        F.val x
    let eA : A ≃ₗ[A] N :=
      LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton (Y.presheaf.stalk x)
          ((Y.stalkFunctor x).obj F) m) hm
    let basisA : Module.Basis PUnit.{1} A N :=
      (Module.Basis.singleton PUnit.{1} A).map eA
    let φ := (Stacks.SemilinearStalk.commStalkRingEquiv Y.presheaf x).symm
    have hmul : ∀ (c : A) (n : N), φ c • n = c • n := by
      intro c n
      have hsmul := Stacks.SemilinearStalk.comm_smul_eq Y.presheaf x F.val (φ c) n
      rw [RingEquiv.apply_symm_apply] at hsmul
      exact hsmul.symm
    let basisB : Module.Basis PUnit.{1} B N := basisA.mapCoeffs φ hmul
    obtain ⟨U, hxU, hU⟩ :=
      Stacks.SheafOfModules.nonempty_over_iso_free_of_stalk_basis F x basisB
    exact ⟨U, hxU, hU⟩
  choose U hUmem hUiso using key
  let Xfam : {x : X // x ∈ closedPoints X} → Opens X :=
    fun c => U c.1 c.2
  have hmem : ∀ y : X, y ∈ iSup Xfam := by
    intro y
    by_contra hy
    obtain ⟨z, hzZ, hzcl⟩ := nonempty_inter_closedPoints
      (Z := (↑(iSup Xfam) : Set X)ᶜ) ⟨y, hy⟩
      (isClosed_compl_iff.mpr (iSup Xfam).isOpen).isLocallyClosed
    have hzmem : z ∈ Xfam ⟨z, hzcl⟩ := hUmem z hzcl
    have hzsup : z ∈ iSup Xfam :=
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z, hzcl⟩, hzmem⟩
    exact hzZ hzsup
  have hcover : iSup Xfam = ⊤ :=
    eq_top_iff.mpr fun y _ => hmem y
  exact TauCeti.SheafOfModules.LocalTrivializations.isInvertible
    { I := {x : X // x ∈ closedPoints X}
      X := Xfam
      coversTop := (Opens.coversTop_iff _ Xfam).mpr hcover
      iso := fun c => (hUiso c.1 c.2).some.symm }

end HodgeAtoms
