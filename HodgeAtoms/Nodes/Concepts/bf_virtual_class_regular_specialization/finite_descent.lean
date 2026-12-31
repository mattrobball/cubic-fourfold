module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_coefficient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.descend_tangent

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical

/-- Generic lifts in geometrically integral fibres are unique, and units
which agree under field tests descend on the finite image. -/
theorem regularSpecialization_finiteUnits {X Y : Scheme.{0}}
    (p : X ⟶ Y) [Smooth p] [GeometricallyIntegral p]
    (S : Finset X) (hz : ∀ z : S, p.asFiber z.val ∈ genericPoints (p.fiber (p z.val)))
    (s : ∀ z : S, (X.residueField z.val)ˣ)
    (h : ∀ (z : S) (F : Type) [Field F] (a b : Spec (.of F) ⟶ Spec (X.residueField z.val)),
      a ≫ Spec.map (p.residueFieldMap z.val) = b ≫ Spec.map (p.residueFieldMap z.val) →
      a.appTop ((Scheme.ΓSpecIso _).inv (s z).val) = b.appTop ((Scheme.ΓSpecIso _).inv (s z).val)) :
    let T := S.image p
    let π : S → T := fun z => ⟨p z.val, Finset.mem_image_of_mem _ z.property⟩
    Function.Bijective π ∧ ∃ v : ∀ y : T, (Y.residueField y.val)ˣ,
      (∀ z : S, Units.map (p.residueFieldMap z.val).hom.toMonoidHom (v (π z)) = s z) := by
  intro T π
  let g : Y → X := fun y => p.fiberι y (genericPoint (p.fiber y))
  have hg (z : S) : g (π z).val = z.val := by
    have hgen := hz z
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hgen
    change p.fiberι (p z.val) (genericPoint (p.fiber (p z.val))) = z.val
    rw [← hgen, Scheme.Hom.fiberι_asFiber]
  have hb : Function.Bijective π := by
    constructor
    · intro z w hzw
      exact Subtype.ext ((hg z).symm.trans ((congrArg (fun t : T => g t.val) hzw).trans (hg w)))
    · intro y
      obtain ⟨z,hz',hzy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨z,hz'⟩, Subtype.ext hzy⟩
  refine ⟨hb, ?_⟩
  let e := Equiv.ofBijective π hb
  let P := fun t : T => (Y.residueField t.val)ˣ
  have hex (z : S) : ∃ v : P (e z), Units.map (p.residueFieldMap z.val).hom.toMonoidHom v = s z :=
    regularSpecialization_descendTangent p z.val (hz z) (s z) (h z)
  let w : ∀ z : S, P (e z) := fun z => (hex z).choose
  refine ⟨Equiv.piCongrLeft P e w, fun z => ?_⟩
  exact (congrArg (Units.map (p.residueFieldMap z.val).hom.toMonoidHom)
    (Equiv.piCongrLeft_apply_apply P e w z)).trans (hex z).choose_spec

/-- A finite set of generic fibre points of a smooth geometrically integral
map is in bijection with its image. Units invariant under field lifts over
each image point descend to units there, preserving the sum of principal
cycle coefficients at every generic fibre point. -/
theorem regularSpecialization_finiteDescent {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [Smooth p] [GeometricallyIntegral p]
    (S : Finset X) (hz : ∀ z : S, p.asFiber z.val ∈ genericPoints (p.fiber (p z.val)))
    (s : ∀ z : S, (X.residueField z.val)ˣ)
    (h : ∀ (z : S) (F : Type) [Field F] (a b : Spec (.of F) ⟶ Spec (X.residueField z.val)),
      a ≫ Spec.map (p.residueFieldMap z.val) = b ≫ Spec.map (p.residueFieldMap z.val) →
      a.appTop ((Scheme.ΓSpecIso _).inv (s z).val) = b.appTop ((Scheme.ΓSpecIso _).inv (s z).val)) :
    let T := S.image p
    let π : S → T := fun z => ⟨p z.val, Finset.mem_image_of_mem _ z.property⟩
    letI : ∀ z : X, IsLocallyNoetherian (cycleComponent X z) :=
      fun z => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X z)
    letI : ∀ z : Y, IsLocallyNoetherian (cycleComponent Y z) :=
      fun z => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y z)
    Function.Bijective π ∧ ∃ v : ∀ y : T, (Y.residueField y.val)ˣ,
      (∀ z : S, Units.map (p.residueFieldMap z.val).hom.toMonoidHom (v (π z)) = s z) ∧
      ∀ x : X, p.asFiber x ∈ genericPoints (p.fiber (p x)) →
      (∑ z : S, AlgebraicCycle.map (cycleComponentι X z.val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom (s z))) x) =
      ∑ y : T, AlgebraicCycle.map (cycleComponentι Y y.val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (v y))) (p x) := by
  intro T π
  obtain ⟨hb,v,hv⟩ := regularSpecialization_finiteUnits p S hz s h
  refine ⟨hb,v,hv,?_⟩
  intro x hx
  refine Fintype.sum_equiv (Equiv.ofBijective π hb) _ _ ?_
  intro z
  rw [← hv z]
  exact regularSpecialization_smoothCoefficient p z.val x (hz z) hx (v (π z))

end HodgeAtoms.Stack
