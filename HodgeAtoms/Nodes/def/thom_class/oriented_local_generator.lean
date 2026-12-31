module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.Topology.VectorBundle.EulerClass

/-!
# The positive generator of local cohomology selected by an orientation

For a real topological vector space `V` of dimension `d` with an orientation `ov`, the positive
generator of `Hᵈ(V, V ∖ {0}; ℤ) ≅ ℤ` selected by `ov`, computed through a continuous linear
equivalence `L : V ≃L[ℝ] ℝᵈ`. This is the Kronecker-dual class that Tau Ceti attaches to a local
orientation (`TauCeti.LocalOrientation.cohomologyClass`), read through `L` and transported across
the ℤ / ULift ℤ coefficient equivalence. In positive degree the local orientation is the
oriented-chart generator of `L` carrying `ov`; in degree 0 it is the point-class generator signed
by `ov`.
-/

@[expose] public section

noncomputable section

-- The finite-dimensional instance below is used only to feed a typeclass argument of
-- `Orientation.eq_or_eq_neg`; proof irrelevance makes the `letI` harmless.
set_option linter.style.haveILetI false

open CategoryTheory Module TauCeti

namespace HodgeAtoms

/-- For a ring `R`, a left `R`-module `M`, and a topological pair `P`, the `ULift`
coefficient equivalence on the relative singular cochain complex of `P`: it changes both the
singular-chain coefficient object and the cochain-value object from `ULift M` to `M`, along
`ULift.moduleEquiv`. Both positions are transported separately (chains through
`SSetPair.chainComplexFunctor`, values by postcomposition on cochains), as in
`HodgeAtoms.singularCochainULiftIso`. -/
noncomputable def singularCochainPairULiftIso.{u} (R : Type u) [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (P : TopPair.{u}) :
    P.singularCochainComplex (ModuleCat.of R (ULift.{u} M)) R
        (ModuleCat.of R (ULift.{u} M)) ≅
      P.singularCochainComplex (ModuleCat.of R M) R (ModuleCat.of R M) := by
  let BU := ModuleCat.of R (ULift.{u} M)
  let B := ModuleCat.of R M
  let K := TopPair.toSSetPair.obj P
  let e : BU ≅ B := (ULift.moduleEquiv (R := R) (M := M)).toModuleIso
  let ch : K.chainComplex B ≅ K.chainComplex BU :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).mapIso e.symm).app K
  let VA : (K.chainComplex BU).linearYonedaObj R BU ≅
      (K.chainComplex BU).linearYonedaObj R B :=
    { hom := (K.chainComplex BU).linearYonedaObjMap R e.hom
      inv := (K.chainComplex BU).linearYonedaObjMap R e.inv
      hom_inv_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, e.hom_inv_id,
          ChainComplex.linearYonedaObjMap_id]
      inv_hom_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, e.inv_hom_id,
          ChainComplex.linearYonedaObjMap_id] }
  let VB : (K.chainComplex BU).linearYonedaObj R B ≅
      (K.chainComplex B).linearYonedaObj R B :=
    (TauCeti.ChainComplex.linearYonedaFunctor R B).mapIso ch.op
  exact VA ≪≫ VB

/-- The `ULift M` / `M` coefficient equivalence on relative singular cohomology in degree `n`,
induced by `singularCochainPairULiftIso`. -/
noncomputable def singularCohomologyPairULiftIso.{u} (R : Type u) [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (P : TopPair.{u}) (n : ℕ) :
    P.singularCohomology (ModuleCat.of R (ULift.{u} M)) R
        (ModuleCat.of R (ULift.{u} M)) n ≅
      P.singularCohomology (ModuleCat.of R M) R (ModuleCat.of R M) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (singularCochainPairULiftIso R M P)




end HodgeAtoms
