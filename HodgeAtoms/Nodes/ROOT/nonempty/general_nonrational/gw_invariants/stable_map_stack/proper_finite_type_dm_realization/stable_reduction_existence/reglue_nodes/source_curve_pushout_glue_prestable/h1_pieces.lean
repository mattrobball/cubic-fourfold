module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Clopen
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Limits.Coproduct
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Stack

/-- The vanishing of `H¹` of the structure sheaf is invariant under an isomorphism of schemes
over a field. -/
theorem h1Pieces_B1 {K : Type u} [Field K] {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (pY : Y ⟶ Spec (.of K))
    (h : Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  classical
  letI : Y.Over (Spec (.of K)) := ⟨pY⟩
  letI : X.Over (Spec (.of K)) := ⟨e ≫ pY⟩
  haveI : e.IsOver (Spec (.of K)) := ⟨rfl⟩
  let e1 := (AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
    (InvertibleSheaf.trivialObjIsoUnit X).symm 1).toEquiv
  let e2 := (AlgebraicGeometry.Scheme.Hom.cohomologyTrivialBaseLinearEquivOfIsIso e K 1).toEquiv
  let e3 := (AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
    (InvertibleSheaf.trivialObjIsoUnit Y) 1).toEquiv
  let eE := e1.trans (e2.trans e3)
  refine ⟨fun a b => ?_⟩
  have hh : eE.symm a = eE.symm b := h.allEq _ _
  have hh' := congrArg eE hh
  rwa [eE.apply_symm_apply, eE.apply_symm_apply] at hh'

/-- The vanishing of `H¹` of the structure sheaf on a finite coproduct of schemes over a field
follows from the vanishing on each summand. -/
theorem h1Pieces_B2 {K : Type u} [Field K] {I : Type} [Finite I] (X : I → Scheme.{u})
    (p : ∀ i, X i ⟶ Spec (.of K))
    (h : ∀ i, Subsingleton (Cohomology (SheafOfModules.unit (X i).ringCatSheaf) 1)) :
    Subsingleton (Cohomology (SheafOfModules.unit (∐ X).ringCatSheaf) 1) := by
  classical
  let J := ULift.{u} I
  haveI : Fintype J := Fintype.ofFinite J
  let U : J → (∐ X).Opens := fun k => (Sigma.ι X k.down).opensRange
  have hcover : ⨆ k, U k = ⊤ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨i, y, hy⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective X x
      change x ∈ (⨆ k, U k : (∐ X).Opens)
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨ULift.up i, ⟨y, hy⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro a b hab
    exact AlgebraicGeometry.disjoint_opensRange_sigmaι (g := X) a.down b.down
      (fun h => hab (by cases a; cases b; simp_all))
  letI : (∐ X).Over (Spec (.of K)) := ⟨Sigma.desc p⟩
  let M : (∐ X).Modules := SheafOfModules.unit (∐ X).ringCatSheaf
  let e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyClopenCoverLinearEquiv
    U K hcover hdisj M 1
  have hfactor : ∀ k : J,
      Subsingleton (Cohomology ((Scheme.Modules.restrictFunctor (U k).ι).obj M) 1) := by
    intro k
    have hUk : Subsingleton
        (Cohomology (SheafOfModules.unit (U k).toScheme.ringCatSheaf) 1) :=
      h1Pieces_B1 (Scheme.Hom.isoOpensRange (Sigma.ι X k.down)).hom
        ((U k).ι ≫ Sigma.desc p) (h k.down)
    let N : (U k).toScheme.Modules :=
      SheafOfModules.unit (U k).toScheme.ringCatSheaf
    let eU : Cohomology ((Scheme.Modules.restrictFunctor (U k).ι).obj M) 1 ≃ₗ[K]
        Cohomology N 1 :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K
        (Scheme.Modules.restrictUnitIso (U k).ι) 1
    refine ⟨fun a b => ?_⟩
    apply eU.injective
    exact hUk.allEq _ _
  refine ⟨fun a b => ?_⟩
  apply e.injective
  funext k
  exact (hfactor k).allEq _ _

/-- Global sections of the structure sheaf on a coproduct of schemes are given by the product
of the global sections on the summands. -/
theorem h1Pieces_B4 {S : Scheme.{u}} {I : Type} (X : I → Scheme.{u}) (p : ∀ i, X i ⟶ S)
    (f : ∀ i, Γ(X i, ⊤)) :
    ∃ x : Γ(∐ X, ⊤), ∀ i, (Sigma.ι X i).appTop x = f i := by
  refine ⟨(Sigma.desc fun i => AffineSpace.homOfVector (n := PUnit.{u+1}) (p i)
    (fun _ => f i)).appTop (AffineSpace.coord S PUnit.unit), fun i => ?_⟩
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Sigma.ι_comp_desc]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

end HodgeAtoms.Stack
