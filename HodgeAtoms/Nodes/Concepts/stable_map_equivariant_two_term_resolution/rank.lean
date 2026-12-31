module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Choose a standard finite-rank model of a split complex torus. -/
theorem dmOrbitRank (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) :
    ∃ r : ℕ, Nonempty (T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) := by
  classical
  obtain ⟨I,hI,⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite I
  let r := Fintype.card I
  let J := ULift.{0} (Fin r)
  let a : J ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let L : (J →₀ ℤ) ≃+ (I →₀ ℤ) := Finsupp.domCongr a
  refine ⟨r,⟨e ≪≫ splitTorusOverSpecIso ℂ I ≪≫ ?_ ≪≫ (splitTorusOverSpecIso ℂ J).symm⟩⟩
  exact eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup I)) ≪≫
    (hopfSpec (CommRingCat.of ℂ)).mapIso (CommHopfAlgCat.isoMk
      (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ L.toMultiplicative)).op ≪≫
    (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup J))).symm

end HodgeAtoms
