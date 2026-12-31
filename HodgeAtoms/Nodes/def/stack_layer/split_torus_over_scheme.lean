module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- The split torus of rank indexed by `ι` over `S`, by base change from the integer split torus. -/
@[blueprint "split_torus_over_scheme"]
noncomputable def splitTorusOver (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι)

/-- The structure map of a split torus over a scheme is affine. -/
instance splitTorusOver_isAffineHom (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    IsAffineHom (splitTorusOver S ι).X.hom := by
  change IsAffineHom (pullback.snd
    (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom (specULiftZIsTerminal.from S))
  exact isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
    inferInstance

/-- The structure map of a split torus over a scheme is flat. -/
instance splitTorusOver_flat (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    Flat (splitTorusOver S ι).X.hom := by
  change Flat (pullback.snd
    (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom (specULiftZIsTerminal.from S))
  letI : Flat (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  infer_instance

/-- The structure map of a split torus over a scheme is locally of finite presentation. -/
instance splitTorusOver_locallyOfFinitePresentation (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    LocallyOfFinitePresentation (splitTorusOver S ι).X.hom := by
  change LocallyOfFinitePresentation (pullback.snd
    (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom (specULiftZIsTerminal.from S))
  letI : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  infer_instance

end HodgeAtoms
