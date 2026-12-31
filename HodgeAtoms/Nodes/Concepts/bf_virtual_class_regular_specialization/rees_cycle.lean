module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_model
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The common zero scheme of the double deformation of any two ideals
in an affine integral variety carries a finite normalized diagram. On this
scheme its two strict contributions read the ordinary lengths of the two
iterated cones, and its shared contribution reads the grouped norms. -/
theorem regularSpecialization_reesCycle (K : Type) [Field K] {R : Type} [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (I J : Ideal R) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := CommRingCat.of (doubleExtRees I J)
    let Y := Spec B
    let D := Spec (.of (I.map (algebraMap R J.AssociatedGraded)).AssociatedGraded)
    let E := Spec (.of (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded)
    let L : Ideal B := Ideal.span {u I J, v I J}
    let T := Spec (.of (B ⧸ L))
    let l : T ⟶ Y := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))
    let i : D ⟶ T := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift I J))
    let j : E ⟶ T := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I J))
    let k := Spec.map (CommRingCat.ofHom ((algebraMap R B).comp (algebraMap K R)))
    ∃ (_ : LocallyOfFiniteType k) (_ : IsNoetherian Y) (_ : AlgebraicGeometry.IsIntegral Y)
      (_ : IsLocallyNoetherian T) (_ : IsLocallyNoetherian D) (_ : IsLocallyNoetherian E)
      (g s : Y.functionFieldˣ),
      g.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv (u I J)) ∧
      s.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv (v I J)) ∧
      ∃ (X : Scheme.{0}) (p : X ⟶ Y) (_ : AlgebraicGeometry.IsIntegral X) (_ : IsNormalScheme X)
        (_ : IsLocallyNoetherian X) (_ : IsFinite p) (_ : IsDominant p),
        Stacks.AlgebraicGeometry.IsBirational p ∧
        (∀ U : Y.Opens, (U : Set Y).Nonempty → IsNormalScheme U →
          Dense (p ⁻¹ᵁ U : Set X) ∧ IsIso (p ∣_ U)) ∧
        ∃ (Z : Scheme.{0}) (m : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion m)
          (q : Z ⟶ T) (_ : IsFinite q), IsPullback m q p l ∧
    ∃ (S : Finset X) (hS : ∀ y ∈ S, coheight y = 1),
      (∀ y : X, X.ord (p.functionFieldMap g.val) y ≠ 0 ∨
        X.ord (p.functionFieldMap s.val) y ≠ 0 → y ∈ S) ∧
      ∃ (w t : ∀ y : S, (X.presheaf.stalk y.val)ˣ),
        (∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
          algebraMap _ X.functionField (w y).val = p.functionFieldMap g.val) ∧
        (∀ y : S, X.ord (p.functionFieldMap s.val) y.val = 0 →
          algebraMap _ X.functionField (t y).val = p.functionFieldMap s.val) ∧
    let J := {x : S // X.ord (p.functionFieldMap g.val) x.val ≠ 0 ∧
      X.ord (p.functionFieldMap s.val) x.val ≠ 0}
    let I := {t : T // coheight (l t) = 1}
    let V := fun j : J => cycleComponent X j.val.val
    let W := fun i : I => cycleComponent Y (l i.val)
    let F := Units.map p.functionFieldMap.hom.toMonoidHom g
    let G := Units.map p.functionFieldMap.hom.toMonoidHom s
    let tame := fun j : J => tameResidue X j.val.val (hS _ j.val.property) F G
    ∃ (_ : Fintype I) (_ : DecidableEq I) (d : ∀ i : I, (T.residueField i.val)ˣ),
      (∀ i : I,
        let B := {z : X // p z = l i.val}
        letI := fun z : B => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
        let s := fun z : B => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
          (tameResidue X z.val (regularSpecialization_normalDivisor p k _ i.property z) F G)
        ∀ [Fintype B], d i = Units.map (l.residueFieldMap i.val).hom.toMonoidHom
          (∏ z : B, Units.map (Algebra.norm (Y.residueField (l i.val)) :
            X.residueField z.val →* Y.residueField (l i.val)) (s z))) ∧
      ∃ (u : ∀ j, V j ⟶ Z) (_ : ∀ j, AlgebraicGeometry.IsClosedImmersion (u j)),
      (∀ j, u j ≫ m = cycleComponentι X j.val.val) ∧
      ∃ (q₁ : J → I) (e : ∀ i, W i ⟶ T) (_ : ∀ i, AlgebraicGeometry.IsClosedImmersion (e i))
        (π : ∀ j, V j ⟶ W (q₁ j)) (_ : ∀ j, IsFinite (π j)) (_ : ∀ j, IsDominant (π j)),
        (∀ i, e i ≫ l = cycleComponentι Y (l i.val)) ∧
        (∀ j, π j ≫ e (q₁ j) = u j ≫ q) ∧
        let N := fun j =>
          letI := (π j).functionFieldMap.hom.toAlgebra
          Units.map (Algebra.norm (W (q₁ j)).functionField :
            (V j).functionField →* (W (q₁ j)).functionField) (tame j)
        letI : ∀ i : I, IsLocallyNoetherian (W i) :=
          fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (l i.val))
        letI : ∀ i : I, IsLocallyNoetherian (cycleComponent T i.val) :=
          fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι T i.val)
        ∀ x : T, coheight (l x) = 2 →
          (∀ z : Z, q z = x → coheight (m z) = 2) ∧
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
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ T) (n : ℤ) =>
        (x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = x ∧ n = genericComponentLengthCycle A d
      reads D i (contribution g s w) ∧ reads E j (contribution s g t) ∧
        (∑ i : I, AlgebraicCycle.map (e i) height height
            (AlgebraicCycle.div (∏ j : {j // q₁ j = i}, (show (W i).functionFieldˣ from j.property ▸ N j.val))) x) =
          ∑ i : I, AlgebraicCycle.map (cycleComponentι T i.val) height height
            (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv i.val).toMonoidHom (d i))) x := by
  intro B Y D E L T l i j k
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : Algebra.FiniteType R B := doubleExtRees.finiteType I J
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsDomain B := inferInstanceAs (IsDomain ↥(doubleExtRees I J))
  obtain ⟨ft, ny, int, g, s, hg, hs, X, p, ix, nx, fp, dp, bir, iso⟩ :=
    regularSpecialization_reesModel K I J
  let : Y.Over (Spec (.of K)) := ⟨k⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := ft
  obtain ⟨cl, _, ci, cj, hl, hi, hj, _, _⟩ := regularSpecialization_commonZero I J
  have nt : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian l
  have nd : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian i
  have ne : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian j
  have no : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let m := Limits.pullback.fst p l
  let q := Limits.pullback.snd p l
  have sq := IsPullback.of_hasPullback p l
  refine ⟨ft, ny, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, no, fp, dp, bir, iso,
    _, m, inferInstance, q, inferInstance, sq, ?_⟩
  have h := regularSpecialization_reesPoint K I J p bir l m q sq hl g s hg hs
  obtain ⟨S, hS, sup, w, t, hw, ht, fi, dec, d, hd, u', cu, hu, q₁, e, ce, π, hf, hp, he, comm, prod⟩ := h
  refine ⟨S, hS, sup, w, t, hw, ht, fi, dec, d, hd, u', cu, hu, q₁, e, ce, π, hf, hp, he, comm, ?_⟩
  intro N x hx
  obtain ⟨cod, left, right, corr⟩ := prod x hx
  refine ⟨cod, ?_, ?_, corr⟩
  · rw [← hi] at left
    rcases left with ⟨h, eq⟩ | ⟨z, hz, eq, hn⟩
    · exact .inl ⟨fun ⟨z, hz⟩ => h ⟨z, congrArg l hz⟩, eq⟩
    · exact .inr ⟨z, hz, (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding l).injective eq, hn⟩
  · rw [← hj] at right
    rcases right with ⟨h, eq⟩ | ⟨z, hz, eq, hn⟩
    · exact .inl ⟨fun ⟨z, hz⟩ => h ⟨z, congrArg l hz⟩, eq⟩
    · exact .inr ⟨z, hz, (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding l).injective eq, hn⟩

end HodgeAtoms.Stack
