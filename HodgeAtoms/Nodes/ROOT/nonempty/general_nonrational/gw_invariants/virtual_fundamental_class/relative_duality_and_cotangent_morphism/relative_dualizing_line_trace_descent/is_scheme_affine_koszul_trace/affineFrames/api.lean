module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Units

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

universe u

/-- The comparison `quotientSpanBaseChange` sends `1 ⊗ x` to the image of `x`. -/
theorem quotientSpanBaseChange_one_tmul {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (m : ULift.{u} (A ⧸ I)) :
    (quotientSpanBaseChange φ I I' hI).hom ((1 : A') ⊗ₜ[A,φ] m) =
      ULift.up (Ideal.quotientMap I' φ hI m.down) := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := φ) (quotientSpanBaseChange φ I I' hI) m
  refine h.symm.trans ?_
  unfold quotientSpanBaseChange
  rw [Equiv.apply_symm_apply]
  rfl

/-- The comparison `quotientSheafBaseChange` sends the pulled back section of a class to the class
of its image. -/
theorem quotientSheafBaseChange_section {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (m : ULift.{u} (A ⧸ I)) :
    (moduleSpecΓFunctor.map (quotientSheafBaseChange φ I I' hI)).hom
      ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom φ))).unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app (ModuleCat.of A (ULift.{u} (A ⧸ I)))).hom m)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app (ModuleCat.of A' (ULift.{u} (A' ⧸ I')))).hom
        (ULift.up (Ideal.quotientMap I' φ hI m.down)) := by
  have h1 := Stacks.AlgebraicGeometry.AffineBaseChange.tildePullbackIso_unit (CommRingCat.ofHom φ)
    (ModuleCat.of A (ULift.{u} (A ⧸ I))) m
  have h2 := moduleSpecΓ_map_tilde_map_apply (A := CommRingCat.of A') (quotientSpanBaseChange φ I I' hI)
    ((1 : A') ⊗ₜ[A,φ] m)
  unfold quotientSheafBaseChange
  refine (specSections_comp _ _ _).trans ?_
  refine (congrArg (moduleSpecΓFunctor.map _).hom h1).trans (h2.trans ?_)
  exact congrArg (tilde.toTildeΓNatIso.hom.app _).hom (quotientSpanBaseChange_one_tmul φ I I' hI m)

end HodgeAtoms
