module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_length
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot
import all HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The two strict contributions at the common point of a normalized
double deformation are exactly the lengths on the two iterated cones,
extended by zero off each cone. -/
theorem regularSpecialization_reesLengths (K : Type) [Field K] {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {R : Type} [CommRing R] (I J : Ideal R) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := CommRingCat.of (doubleExtRees I J)
    let Y := Spec B
    let D := Spec (.of (I.map (algebraMap R J.AssociatedGraded)).AssociatedGraded)
    let E := Spec (.of (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded)
    let i : D ⟶ Y := Spec.map (CommRingCat.ofHom (toRightAssocGraded I J))
    let j : E ⟶ Y := Spec.map (CommRingCat.ofHom (toLeftAssocGraded I J))
    let G := (Scheme.ΓSpecIso B).inv (u I J)
    let H := (Scheme.ΓSpecIso B).inv (v I J)
    ∀ [IsDomain B] [IsNoetherianRing B] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
      [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
      [IsLocallyNoetherian D] [IsLocallyNoetherian E]
      (p : X ⟶ Y) [IsFinite p] [IsDominant p] (_ : Stacks.AlgebraicGeometry.IsBirational p)
      (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (m : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion m]
      (q : Z ⟶ T) [IsFinite q] (_ : IsPullback m q p l) (x : T)
      (g s : Y.functionFieldˣ) (S : Finset X)
      (w t : ∀ y : S, (X.presheaf.stalk y.val)ˣ)
      (_ : ∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
        algebraMap _ X.functionField (w y).val = p.functionFieldMap g.val)
      (_ : ∀ y : S, X.ord (p.functionFieldMap s.val) y.val = 0 →
        algebraMap _ X.functionField (t y).val = p.functionFieldMap s.val)
      (_ : ∀ y ∈ S, coheight y = 1)
      (_ : ∀ y : X, X.ord (p.functionFieldMap g.val) y ≠ 0 ∨
        X.ord (p.functionFieldMap s.val) y ≠ 0 → y ∈ S)
      (_ : g.val = Y.germToFunctionField ⊤ G) (_ : s.val = Y.germToFunctionField ⊤ H)
      (_ : u I J ∈ (l x).asIdeal) (_ : v I J ∈ (l x).asIdeal) (_ : coheight (l x) = 2),
      let fibre := (q.finite_preimage_singleton x).toFinset
      let ord := fun (f : Y.functionFieldˣ) (y : S) => X.ord (p.functionFieldMap f.val) y.val
      let div := fun (y : S) (z : Z) (a : (X.presheaf.stalk y.val)ˣ) =>
        haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
        AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (Units.map
          ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
            (X.residue y.val).hom.toMonoidHom) a)) (m z)
      let contribution := fun (f h : Y.functionFieldˣ) (a : ∀ y : S, (X.presheaf.stalk y.val)ˣ) =>
        ∑ y : S, if ord f y = 0 then ord h y *
          ∑ z ∈ fibre, div y z (a y) * (q.residueDegree z : ℤ) else 0
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ Y) (n : ℤ) =>
        (l x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = l x ∧ n = genericComponentLengthCycle A d
      reads D i (contribution g s w) ∧ reads E j (contribution s g t) := by
  intro B Y D E i j G H dom noeth int ny str ft nd ne p fp dp bir l cl m cm q fq sq x
    g s S w t hw ht hS supp hg hs hu hv h₂ fibre ord div contribution reads
  have reg (a : B) (r : Y.functionFieldˣ)
      (hr : r.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv a)) : a ∈ nonZeroDivisors B := by
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    rw [map_zero, map_zero] at hr
    exact r.ne_zero hr
  have tor (f : doubleExtRees I J) (hf : toLeftExtRees I J f = 0) :
      ∃ n : ℕ, v I J ^ n * f ∈ Ideal.span {u I J} := by
    change toRightExtRees J I (swap I J f) = 0 at hf
    obtain ⟨n, hn⟩ := ker_toRightExtRees_u_torsion J I (swap I J f) hf
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hn
    refine ⟨n, Ideal.mem_span_singleton.mpr ⟨(swap I J).symm r, ?_⟩⟩
    apply (swap I J).injective
    rw [map_mul, map_pow, swap_v, map_mul, swap_u, AlgEquiv.apply_symm_apply]
    exact hr
  constructor
  · have eq := regularSpecialization_coneLength K (I.map (algebraMap R J.AssociatedGraded))
      (CommRingCat.ofHom (toRightExtRees I J).toRingHom) (toRightExtRees_surjective I J)
      (u I J) (v I J) (toRightExtRees_v I J) (reg _ s hs) (toRightExtRees_u I J)
      (ker_toRightExtRees_u_torsion I J) p bir l m q sq x g s S w hw hS
      (fun y h => supp y (.inr h)) hg hs hu h₂
    exact eq
  · have eq := regularSpecialization_coneLength K (J.map (algebraMap R I.AssociatedGraded))
      (CommRingCat.ofHom (toLeftExtRees I J).toRingHom) (toLeftExtRees_surjective I J)
      (v I J) (u I J) (toLeftExtRees_u I J) (reg _ g hg) (toLeftExtRees_v I J)
      tor p bir l m q sq x s g S t ht hS (fun y h => supp y (.inl h)) hs hg hv h₂
    exact eq

end HodgeAtoms.Stack
