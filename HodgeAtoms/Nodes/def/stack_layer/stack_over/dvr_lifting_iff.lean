module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.ValuativeCriterion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a stack over a scheme, the target isomorphisms in the DVR lifting condition are
equivalent to equations of structure maps. A dominating valuation domain can be identified
with its image in its fraction field. -/
@[blueprint "stack_over_dvr_lifting_iff"]
theorem StackOver.dvrLiftingAfterExtension_iff {B : Scheme.{u}} (𝒳 : StackOver B) :
    StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase ↔
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR →
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K')
          (R' : Type u) (_ : CommRing R') (_ : IsDomain R')
          (_ : ValuationRing R') (_ : Algebra R' K') (_ : IsFractionRing R' K')
          (_ : Algebra R R') (_ : Algebra R K')
          (_ : IsScalarTower R R' K') (_ : IsScalarTower R K K')
          (_ : IsLocalHom (algebraMap R R'))
          (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩),
          𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR ∧
          Nonempty ((𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x) := by
  rw [StackInGroupoids.Hom.dvrLiftingAfterExtension_iff]
  constructor
  · intro h R _ _ _ K _ _ _ sR x hx
    let y : (schemeStack B).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩ :=
      ⟨⟨sR⟩⟩
    let P : 𝒳.toBase.LiftingProblem (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      ⟨x, y, eqToIso (ULift.ext (Discrete.ext hx.symm))⟩
    obtain ⟨L, _, _, V, φ, hφ, hlocal, ⟨lift⟩⟩ := h R K P
    let : Algebra R V := φ.toAlgebra
    let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower R V L := IsScalarTower.of_algebraMap_eq' hφ
    exact ⟨L, inferInstance, inferInstance, V, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hlocal, lift.obj, (hom_eq (yoneda.obj B) lift.isoBottom.hom).symm, ⟨lift.isoTop⟩⟩
  · intro h R _ _ _ K _ _ _ P
    let sR := pt (yoneda.obj B) P.bottom
    have hx : 𝒳.str P.top = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR :=
      (hom_eq (yoneda.obj B) P.iso.hom).symm
    obtain ⟨L, _, _, A, _, _, _, _, _, _, _, _, _, hlocal, a, ha, ⟨α⟩⟩ :=
      h R K sR P.top hx
    let V := (ValuationRing.valuation A L).valuationSubring
    let e : A ≃+* V := ValuationRing.equivInteger A L
    let φ : R →+* V := e.toRingHom.comp (algebraMap R A)
    have he : V.subtype.comp e.toRingHom = algebraMap A L :=
      RingHom.ext (ValuationRing.coe_equivInteger_apply A L)
    have hφ : (algebraMap K L).comp (algebraMap R K) = V.subtype.comp φ := by
      rw [show V.subtype.comp φ = (V.subtype.comp e.toRingHom).comp (algebraMap R A) from
        (RingHom.comp_assoc _ _ _).symm, he, ← IsScalarTower.algebraMap_eq R A L,
        IsScalarTower.algebraMap_eq R K L]
    let m := Spec.map (CommRingCat.ofHom e.toRingHom)
    let jV := Spec.map (CommRingCat.ofHom V.subtype)
    have hj : jV ≫ m = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
      dsimp [jV, m]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) he
    have hm : m ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom φ) := by
      dsimp [m]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    let aV := (𝒳.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj a
    have haV : 𝒳.str aV = Spec.map (CommRingCat.ofHom φ) ≫ sR := by
      rw [StacksBridge.str_pullback, ha, ← Category.assoc, hm]
    let : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
    refine ⟨L, inferInstance, inferInstance, V, φ, hφ, inferInstance, ⟨{
      obj := aV
      isoTop := ?_
      isoBottom := eqToIso (ULift.ext (Discrete.ext haV.symm))
      comm := @Subsingleton.elim _
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj B)
          ⟨op (Spec (CommRingCat.of L))⟩).subsingleton _ _) _ _
    }⟩⟩
    refine ((Cat.Hom.toNatIso
      (𝒳.X.toSchPseudofunctor.mapComp m.op.toLoc jV.op.toLoc)).symm.app a) ≪≫ ?_
    exact eqToIso (congrArg (fun g =>
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a) hj) ≪≫ α

end HodgeAtoms.Stack
