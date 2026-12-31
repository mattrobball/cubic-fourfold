module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_stability
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatPushforwardPerfect
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The geometrically integral fibre locus of a restriction `f ∣_ U` is the inverse image of
the locus of `f`. -/
theorem geometricallyIntegral_fiber_set_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) :
    {z : (U : Scheme.{u}) | GeometricallyIntegral ((f ∣_ U).fiberToSpecResidueField z)} =
      U.ι ⁻¹' {y : Y | GeometricallyIntegral (f.fiberToSpecResidueField y)} :=
  geometricallyIntegral_fiber_set_eq_preimage_of_isPullback f (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι
    (isPullback_morphismRestrict f U).flip

/-- Over an affine base the geometrically integral fibre locus is open, by pulling the
statement back from a Noetherian model of the morphism over a finitely generated subring of
the sections of the base. -/
theorem isOpen_geometricallyIntegral_fiber_of_isAffine
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [Flat f] [IsProper f]
    (hfp : Stacks.AlgebraicGeometry.FinitePresentation f) :
    IsOpen {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} := by
  haveI : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  haveI : Flat (Over.mk f).hom := inferInstanceAs (Flat f)
  obtain ⟨j, Xj, hfpj, hpropj, hflatj, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.exists_flat_isProper_finitePresentation_model_of_isAffine S
      (Over.mk f) hfp
  let T := (Stacks.AlgebraicGeometry.specAdjoinFinsetDiagram Γ(S, ⊤)).obj j
  let g : S ⟶ T := (Stacks.AlgebraicGeometry.affineStageCone S).π.app j
  haveI : IsLocallyNoetherian T := inferInstance
  haveI : Flat Xj.hom := hflatj
  haveI : IsProper Xj.hom := hpropj
  haveI : LocallyOfFinitePresentation Xj.hom := hfpj.locallyOfFinitePresentation
  haveI : QuasiCompact Xj.hom := hfpj.quasiCompact
  have hopen := isOpen_geometricallyIntegral_fiber_of_isLocallyNoetherian Xj.hom
  have heq : {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} =
      g ⁻¹' {z : T | GeometricallyIntegral (Xj.hom.fiberToSpecResidueField z)} := by
    ext s
    have hp := geometricallyIntegral_fiber_set_eq_preimage_of_isPullback
      Xj.hom (pullback.snd Xj.hom g) (pullback.fst Xj.hom g) g (IsPullback.of_hasPullback Xj.hom g)
    have hbc : GeometricallyIntegral ((pullback.snd Xj.hom g).fiberToSpecResidueField s) ↔
        GeometricallyIntegral (Xj.hom.fiberToSpecResidueField (g s)) := by
      simpa using congrArg (fun E => s ∈ E) hp
    change GeometricallyIntegral (f.fiberToSpecResidueField s) ↔
      GeometricallyIntegral (Xj.hom.fiberToSpecResidueField (g s))
    exact (fiber_geometricallyIntegral_iff_of_over_iso e s).trans hbc
  rw [heq]
  exact hopen.preimage g.continuous

/-- The geometrically integral fibers of a proper flat finitely presented morphism
form an open locus. -/
@[blueprint "proper_flat_geometrically_integral_fiber_locus"]
theorem properFlat_geometricallyIntegralFiber_locus {S X : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    IsOpen {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)} := by
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation f :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  rw [(S.affineCover.isOpenCover_opensRange).isOpen_iff_coe_preimage]
  intro i
  let U := (S.affineCover.f i).opensRange
  let : IsAffine (↑U : Scheme.{u}) := isAffineOpen_opensRange (S.affineCover.f i)
  have hfpU : Stacks.AlgebraicGeometry.FinitePresentation (f ∣_ U) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hopenU := isOpen_geometricallyIntegral_fiber_of_isAffine (f ∣_ U) hfpU
  change IsOpen (U.ι ⁻¹' {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s)})
  rw [← geometricallyIntegral_fiber_set_morphismRestrict f U]
  exact hopenU

end HodgeAtoms
