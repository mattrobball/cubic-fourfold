module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fiber_cancel
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.off_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.image_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.boundary_atlas
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order Opposite
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Invariant branch divisors realizing the difference of the two chart
lengths give the boundary for the difference of stack cycles. -/
theorem regularSpecialization_lengthBoundary {K : Type} [Field K]
    {X N : StackOver (Spec (.of K))} (hX : IsSeparatedDMFiniteType X) (hN : IsSeparatedDMFiniteType N)
    (p : StackOver.Hom X N) (hp : IsClosedImmersion p.left) (hpr : IsProperMorphismDMStacks hX hN p)
    (F : ClosedSubstack X.X) (B : ClosedSubstack N.X) (d : ℤ)
    {U : Scheme.{0}} [hU : IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) N.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X)
    (hξ : ∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
      (m : ℤ) = d + 1) (D : Fin n → U → ℤ)
    (hD : ∀ l, let ξ := ξ l
      let E := {x : U | StackPoints.ofScheme t x = ξ}
      let obj := fun {T : Scheme.{0}} (g : T ⟶ U) => (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩)
      ∃ s : ∀ x : E, (U.residueField x.val)ˣ,
        let w := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
        (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
          (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
          Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
          i.appTop (w x) = j.appTop (w y)) ∧
        let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
        let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
        letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
        letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
        ∃ r : ∀ y : genericPoints V, (cycleComponent V y.val).functionFieldˣ,
          (∀ y : genericPoints V, let C := cycleComponent V y.val
            ∃ (x : E) (j : Spec C.functionField ⟶ Spec (U.residueField x.val)),
              i y.val = x.val ∧ j ≫ U.fromSpecResidueField x.val =
                C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y.val ≫ i ∧
              (Scheme.ΓSpecIso C.functionField).hom (j.appTop (w x)) = (r y).val) ∧
          (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
            AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
              (AlgebraicCycle.div (r y)) (i z)) ∧
          (∀ x : U, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1))
    (hc : ∀ η : StackPoints N.X, (∃ m : ℕ,
      @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
      ∃ x : U, StackPoints.ofScheme t x = η ∧
        let e : StackOver.Hom N N := 𝟙 N.toOver
        ∃ l r : ℤ, ((η ∉ stackPointsMap p.left '' Set.range F.pointsMap ∧ l = 0) ∨
      ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
        (u : StackInGroupoids.Hom (schemeStack A) F.toStack)
        (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
        (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
        (a : A) (_ : a ∈ genericPoints A),
        letI := hA
        let ξ := StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left) a
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = d) ∧
        stackPointsMap p.left ξ = η ∧
        l = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
          ((η ∉ stackPointsMap e.left '' Set.range B.pointsMap ∧ r = 0) ∨
      ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
        (u : StackInGroupoids.Hom (schemeStack A) B.toStack)
        (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
        (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
        (a : A) (_ : a ∈ genericPoints A),
        letI := hA
        let ξ := StackPoints.ofScheme (u.vcomp (B.inclusionOver N).left) a
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) ξ = m ∧ (m : ℤ) = d) ∧
        stackPointsMap e.left ξ = η ∧
        r = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
          (l : ℚ) - r = ∑ j, w j * (D j x : ℚ)) :
    let z := cyclePushforward hX hN p hpr d
        (closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose -
        (closedSubstackFundamentalCycle_existsUnique N hN B d).exists.choose
    ∃ (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
      (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
        (m : ℤ) = d + 1) ∧
      let A := fun l => {a : (T : Scheme.{0}) × N.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ l}
      ∃ (U : ∀ l, A l → Scheme.{0}) (p : ∀ l (a : A l), U l a ⟶ a.1.1)
        (v : ∀ l (a : A l), Γ(U l a, ⊤)ˣ),
        (∀ l a, Etale (p l a)) ∧ (∀ l a, Surjective (p l a)) ∧
        (∀ l (a b : A l) (g : b.1.1 ⟶ a.1.1),
          Nonempty (b.1.2 ≅ (N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
          ∀ (Z : Scheme.{0}) (i : Z ⟶ U l b) (j : Z ⟶ U l a),
          i ≫ p l b ≫ g = j ≫ p l a →
          Units.map i.appTop.hom.toMonoidHom (v l b) =
            Units.map j.appTop.hom.toMonoidHom (v l a)) ∧
        ∀ f : ∀ l, (functionField N.X (ξ l))ˣ,
          (∀ l (a : A l), (p l a).appTop ((f l).val.1 a) = (v l a).val) →
          ∀ η : StackPoints N.X, (∃ m : ℕ,
            @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
          ∃ (T : Scheme.{0}) (hT : IsLocallyNoetherian T),
            letI := hT
            ∃ (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
              IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η ∧
              rationalCyclePointCoefficient η
                ((rationalCycleBasisComparison N hN d).choose z) =
                ∑ l, w l * (ordAtlas u x (f l).val : ℚ) := by
  intro z
  refine regularSpecialization_boundaryOfAtlas N hN d z t ht hts n w ξ hξ D hD ?_
  intro η hη
  obtain ⟨x, hx, l, r, hl, hr, eq⟩ := hc η hη
  refine ⟨x, hx, ?_⟩
  let e : StackOver.Hom N N := 𝟙 N.toOver
  have he : IsClosedImmersion e.left := isClosedImmersion_id N.X
  have hpr' := isProperMorphismDMStacks_of_isClosedImmersion hN hN e he
  have right := regularSpecialization_imageLength hN hN e he hpr' B d η hη r hr
  have hident := (properCyclePushforwardFunctoriality N hN d).1 hpr'
  rw [hident, LinearMap.id_apply] at right
  dsimp only [z]
  rw [map_sub, map_sub, regularSpecialization_imageLength hX hN p hp hpr F d η hη l hl, right]
  exact eq

end HodgeAtoms.Stack
