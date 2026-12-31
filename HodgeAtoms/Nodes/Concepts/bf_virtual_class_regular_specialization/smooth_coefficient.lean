module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_divisor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_pullback
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute

/-- Pulling a residue unit to a generic lift and evaluating its principal
cycle at a second generic lift preserves the coefficient. Neither ambient
scheme needs to be integral. -/
theorem regularSpecialization_smoothCoefficient {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [Smooth p] [GeometricallyIntegral p]
    (z x : X) (hz : p.asFiber z ∈ genericPoints (p.fiber (p z)))
    (hx : p.asFiber x ∈ genericPoints (p.fiber (p x)))
    (s : (Y.residueField (p z))ˣ) :
    letI : IsLocallyNoetherian (cycleComponent X z) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X _)
    letI : IsLocallyNoetherian (cycleComponent Y (p z)) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y _)
    AlgebraicCycle.map (cycleComponentι X z) height height
      (AlgebraicCycle.div (Units.map ((cycleComponentFunctionFieldEquiv z).toMonoidHom.comp
        (p.residueFieldMap z).hom.toMonoidHom) s)) x =
    AlgebraicCycle.map (cycleComponentι Y (p z)) height height
      (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (p z)).toMonoidHom s)) (p x) := by
  let _ : IsLocallyNoetherian (cycleComponent X z) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X _)
  let _ : IsLocallyNoetherian (cycleComponent Y (p z)) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y _)
  obtain ⟨q, hd, sq⟩ := regularSpecialization_componentPullback p z hz
  refine Eq.trans ?_ (regularSpecialization_smoothDivisor sq x hx
    (Units.map (cycleComponentFunctionFieldEquiv (p z)).toMonoidHom s))
  obtain ⟨j, hj, vj⟩ := regularSpecialization_componentEval (𝟙 Y) (p z) s
  obtain ⟨k, hk, vk⟩ := regularSpecialization_componentEval p z s
  have h : Spec.map q.functionFieldMap ≫ j = k := by
    apply (cancel_mono (Y.fromSpecResidueField (p z))).mp
    erw [Category.assoc, hj, Category.comp_id, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
      ← sq.w, hk]
  rw [Scheme.residueFieldMap_id] at vj
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality q.functionFieldMap)
    (j.appTop ((Scheme.ΓSpecIso (Y.residueField (p z))).inv s.val))
  erw [← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at vk
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hn
  have hu : Units.map ((cycleComponentFunctionFieldEquiv z).toMonoidHom.comp
      (p.residueFieldMap z).hom.toMonoidHom) s =
      Units.map q.functionFieldMap.hom.toMonoidHom
        (Units.map (cycleComponentFunctionFieldEquiv (p z)).toMonoidHom s) := by
    apply Units.ext
    exact vk.symm.trans (hn.trans (congrArg (fun w => q.functionFieldMap w) vj))
  rw [hu]

end HodgeAtoms.Stack
