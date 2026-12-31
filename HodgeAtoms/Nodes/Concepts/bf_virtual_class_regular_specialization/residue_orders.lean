module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_units
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.support_divisor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_divisor

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_support
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_agreement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Chow.FirstChernCapCommute IntegralSubstack

open Classical in
/-- Invariant residue units whose restrictions give the component functions
produce a single stack rational unit realizing all chart divisor coefficients. -/
theorem regularSpecialization_residueOrders {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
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

      ∃ f : (functionField X.X ξ)ˣ,
        (∀ z : V, coheight z = 1 →
          ordAtlas t (i z) f.val = ∑ᶠ y : genericPoints V,
            let u := if h : StackPoints.ofScheme t (i y.val) = ξ then s ⟨i y.val, h⟩ else 1
            let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
              (i.residueFieldMap y.val).hom.toMonoidHom) u
            AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
              (AlgebraicCycle.div r) (i z)) ∧
        (∀ x : U, ordAtlas t x f.val ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1) ∧
        ∀ {T : Scheme.{0}} [IsLocallyNoetherian T] (q : StackInGroupoids.Hom (schemeStack T) X.X),
          IsRepresentableWith (HoldsViaSome @Etale) q → ∀ (x : U) (y : T),
          StackPoints.ofScheme t x = StackPoints.ofScheme q y →
          ordAtlas t x f.val = ordAtlas q y f.val := by
  intro E obj s w hs V i
  have gen := regularSpecialization_genericSupport X hX ξ t ht hts
  let r := fun y : genericPoints V =>
    Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (i.residueFieldMap y.val).hom.toMonoidHom) (s ⟨i y.val, gen y⟩)
  have aux := regularSpecialization_atlasDivisor X hX ξ t ht hts s hs r
  have eval : ∀ y : genericPoints V, let C := cycleComponent V y.val
      ∃ (x : E) (j : Spec C.functionField ⟶ Spec (U.residueField x.val)),
        i y.val = x.val ∧ j ≫ U.fromSpecResidueField x.val =
          C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y.val ≫ i ∧
        (Scheme.ΓSpecIso C.functionField).hom (j.appTop (w x)) = (r y).val := by
    intro y C
    obtain ⟨j, hj, hv⟩ := regularSpecialization_componentEval i y.val (s ⟨i y.val, gen y⟩)
    exact ⟨⟨i y.val, gen y⟩, j, rfl, hj, hv⟩
  obtain ⟨f, hf⟩ := aux eval
  refine ⟨f, ?_, ?_, fun q hq x y hxy =>
    ordAtlas_eq_of_point_eq hX.1 ξ f t q ht hq x y hxy⟩
  · intro z hz
    refine (hf z hz).trans (finsum_congr fun y => ?_)
    dsimp only
    rw [dite_eq_left (gen y)]
  · intro x hx
    exact of_not_not fun hn => hx (ordAtlas_eq_zero_of_not_exists_lift t x f.val hn)

end HodgeAtoms.Stack
