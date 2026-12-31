module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_units
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.support_divisor
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Invariant residue units whose restrictions give the component functions
produce a single stack rational unit realizing all chart divisor coefficients. -/
theorem regularSpecialization_atlasDivisor {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    let E := {x : U | StackPoints.ofScheme t x = ξ}
    let obj := fun {T : Scheme.{0}} (g : T ⟶ U) => (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩)
    ∀ s : ∀ x : E, (U.residueField x.val)ˣ,
      let w := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
      (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
        (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
        Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
        i.appTop (w x) = j.appTop (w y)) →
      let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
      let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
      letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
      letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
        fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
      ∀ r : ∀ y : genericPoints V, (cycleComponent V y.val).functionFieldˣ,
        (∀ y : genericPoints V, let C := cycleComponent V y.val
          ∃ (x : E) (j : Spec C.functionField ⟶ Spec (U.residueField x.val)),
            i y.val = x.val ∧ j ≫ U.fromSpecResidueField x.val =
              C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y.val ≫ i ∧
            (Scheme.ΓSpecIso C.functionField).hom (j.appTop (w x)) = (r y).val) →
        ∃ f : (functionField X.X ξ)ˣ, ∀ z : V, coheight z = 1 →
          ordAtlas t (i z) f.val = ∑ᶠ y : genericPoints V,
            AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
              (AlgebraicCycle.div (r y)) (i z) := by
  classical
  intro E obj s w hs V i r hr
  obtain ⟨f, hf⟩ := regularSpecialization_atlasUnits X hX ξ t ht hts s hs
  refine ⟨f, fun z hz => regularSpecialization_supportDivisor ξ f t z hz r ?_⟩
  intro y
  obtain ⟨x, j, hxy, hj, hv⟩ := hr y
  let C := cycleComponent V y.val
  let g := C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y.val ≫ i
  have hξ : StackPoints.ofScheme t (i y.val) = ξ := by rw [hxy]; exact x.property
  have he : IsReduced (Spec C.functionField) ∧
      ∀ a : Spec C.functionField, StackPoints.ofObj (obj g) a = ξ := by
    refine ⟨inferInstance, fun a => ?_⟩
    rw [StackPoints.ofObj_app_schemeMap t g a, show g = _ from hj.symm,
      Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact x.property
  have ev := hf ⟨⟨Spec C.functionField, obj g⟩, he⟩ x j
    ⟨eqToIso (congrArg (fun l => obj l) hj)⟩
  dsimp only
  rw [ite_eq_left hξ, dite_eq_left he, ev]
  exact hv

end HodgeAtoms.Stack
