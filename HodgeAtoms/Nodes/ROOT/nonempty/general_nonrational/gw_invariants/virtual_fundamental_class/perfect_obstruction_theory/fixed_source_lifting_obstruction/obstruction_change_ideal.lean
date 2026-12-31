module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

set_option maxHeartbeats 1400000 in
/-- Pushing out an affine square-zero extension along a module map sends the fixed-source
obstruction to its image under postcomposition with the pulled-back map on ideals. -/
@[blueprint "fixed_source_obstruction_change_ideal"]
theorem fixedSourceObstructionChangeIdeal
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A)) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom))))
    (pr : IsProperHom π.hom) (fl : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (algebraMap A R)))) :
    ∃ (hi : IsSquareZeroThickening (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
      (hi' : IsSquareZeroThickening
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)))
      (ha : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom) =
          Spec.map (CommRingCat.ofHom E.π.toRingHom))
      (hb : Spec.map (CommRingCat.ofHom E.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A E.Ring)) =
          Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (hb' : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (E.pushout m).Ring)) =
          Spec.map (CommRingCat.ofHom (algebraMap A R))),
      fixedSourceObstructionChangeIdealRemainderProp E m q j π π' sq pr fl f hf
        hi hi' ha hb hb' := by
  let E' := E.pushout m
  let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
  let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
  let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap A E.Ring))
  let b' := Spec.map (CommRingCat.ofHom (algebraMap A E'.Ring))
  have hi : IsSquareZeroThickening i := by
    have hfirst : TauCeti.AlgebraicGeometry.IsFirstOrderThickening i := by
      refine (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff
        (CommRingCat.ofHom E.π.toRingHom) ?_).2 ?_
      · exact E.π_surjective
      · change RingHom.ker E.π * RingHom.ker E.π = ⊥
        simpa [pow_two] using E.sq_ker_π
    exact ⟨hfirst.toIsClosedImmersion, by simpa [pow_two] using hfirst.ker_mul_self⟩
  have hi' : IsSquareZeroThickening i' := by
    have hfirst : TauCeti.AlgebraicGeometry.IsFirstOrderThickening i' := by
      refine (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff
        (CommRingCat.ofHom E'.π.toRingHom) ?_).2 ?_
      · exact E'.π_surjective
      · change RingHom.ker E'.π * RingHom.ker E'.π = ⊥
        simpa [pow_two] using E'.sq_ker_π
    exact ⟨hfirst.toIsClosedImmersion, by simpa [pow_two] using hfirst.ker_mul_self⟩
  have ha : i' ≫ a' = i := by
    dsimp [i', a', i]
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact E.π_toPushout m x
  have hb : i ≫ b = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
    dsimp [i, b]
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact E.π.commutes x
  have hb' : i' ≫ b' = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
    dsimp [i', b', E']
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact E'.π.commutes x
  exact ⟨hi, hi', ha, hb, hb',
    fixedSourceObstructionChangeIdealRemainder E m q j π π' sq pr fl f hf
      hi hi' ha hb hb'⟩

end HodgeAtoms.Stack
