module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreSeparableTheorem
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.GenericRationalFunctions

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- On a reduced pure-dimensional scheme `U` of locally finite type over a field `K`, the
fraction ring of the stalk at a point `u` whose stalk is a domain has transcendence degree at
most the dimension over `K`, for the canonical base-ring action. The fraction field of the
stalk is the residue field at the generic point of an irreducible component through `u`, whose
transcendence degree is at most the pure dimension. -/
@[blueprint "flat_pullback_chart_uniformizer_stalk_trdeg_pure"]
theorem stalkFractionRing_trdeg_le_of_isPureDimensional (K : Type u) [Field K]
    (U : Scheme.{u}) (f : U ⟶ Spec (CommRingCat.of K)) (hf : LocallyOfFiniteType f)
    (hred : AlgebraicGeometry.IsReduced U) {d : ℕ} (hpure : TauCeti.IsPureDimensional d U) (u : U)
    [IsDomain (U.presheaf.stalk u)] :
    @Algebra.trdeg K (FractionRing (U.presheaf.stalk u)) _ _
      ((algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))).comp
        (@Scheme.baseRingToStalk K _ U ⟨f⟩ u)).toAlgebra ≤ (d : Cardinal) := by
  classical
  letI : U.Over (Spec (CommRingCat.of K)) := ⟨f⟩
  haveI : AlgebraicGeometry.IsReduced U := hred
  haveI : LocallyOfFiniteType f := hf
  obtain ⟨η, hηgen, hηu⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes u
  have hηfield : IsField (U.presheaf.stalk η) :=
    AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents U η hηgen
  letI : Algebra (U.presheaf.stalk u) (U.presheaf.stalk η) :=
    (U.presheaf.stalkSpecializes hηu).hom.toAlgebra
  haveI : IsFractionRing (U.presheaf.stalk u) (U.presheaf.stalk η) :=
    Stacks.AlgebraicGeometry.isFractionRing_stalkSpecializes hηu hηfield
  let e1 : FractionRing (U.presheaf.stalk u) ≃ₐ[U.presheaf.stalk u]
      (U.presheaf.stalk η) :=
    IsLocalization.algEquiv (nonZeroDivisors _) _ _
  let e2 : (U.presheaf.stalk η) ≃+* (U.residueField η) :=
    RingEquiv.ofBijective (U.residue η).hom
      ⟨Stacks.AlgebraicGeometry.Space.injective_residue_of_isField hηfield,
       IsLocalRing.residue_surjective⟩
  let e : FractionRing (U.presheaf.stalk u) ≃+* (U.residueField η) :=
    e1.toRingEquiv.trans e2
  let ιcan : K →+* FractionRing (U.presheaf.stalk u) :=
    (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))).comp
      (@Scheme.baseRingToStalk K _ U ⟨f⟩ u)
  letI : Algebra K (FractionRing (U.presheaf.stalk u)) := ιcan.toAlgebra
  have hcompat : ∀ c : K, e (algebraMap K (FractionRing (U.presheaf.stalk u)) c) =
      algebraMap K (U.residueField η) c := by
    intro c
    have step1 : e1 (algebraMap (U.presheaf.stalk u)
        (FractionRing (U.presheaf.stalk u)) (Scheme.baseRingToStalk K U u c)) =
        Scheme.baseRingToStalk K U η c := by
      rw [AlgEquiv.commutes]
      show (U.presheaf.stalkSpecializes hηu).hom (Scheme.baseRingToStalk K U u c) =
        Scheme.baseRingToStalk K U η c
      simp only [Scheme.baseRingToStalk_apply]
      exact Stacks.ModuleStalkSpecialization.ringGerm_stalkSpecializes_apply
        (U := ⊤) trivial hηu _
    have step2 : algebraMap K (FractionRing (U.presheaf.stalk u)) c =
        algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
          (Scheme.baseRingToStalk K U u c) := rfl
    rw [step2]
    show e2 (e1 (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
      (Scheme.baseRingToStalk K U u c))) = algebraMap K (U.residueField η) c
    rw [step1]
    show (U.residue η).hom (Scheme.baseRingToStalk K U η c) =
      algebraMap K (U.residueField η) c
    rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk]
    rfl
  have htrdeg : @Algebra.trdeg K (FractionRing (U.presheaf.stalk u)) _ _
      ιcan.toAlgebra = Algebra.trdeg K (U.residueField η) :=
    Stacks.Algebra.trdeg_eq_of_ringEquiv (RingEquiv.refl K) e (fun c => hcompat c)
  show @Algebra.trdeg K (FractionRing (U.presheaf.stalk u)) _ _ ιcan.toAlgebra ≤
    (d : Cardinal)
  rw [htrdeg]
  haveI : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of K)) := hf
  exact TauCeti.AlgebraicGeometry.trdeg_residueField_le_of_isPureDimensional K hpure η

end HodgeAtoms.Stack.IntegralSubstack
