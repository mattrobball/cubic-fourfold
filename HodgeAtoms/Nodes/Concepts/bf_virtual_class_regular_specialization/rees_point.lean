module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_lengths.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.grouped_coefficient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.divisor_units
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- A single normalized double deformation computes both strict lengths
and the grouped correction at every point of codimension two on the
common zero scheme. Its correction units are given by fibre norms. -/
theorem regularSpecialization_reesPoint (K : Type) [Field K] {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormalScheme X] [IsLocallyNoetherian T]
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
      (q : Z ⟶ T) [IsFinite q] (_ : IsPullback m q p l)
      (_ : ∀ y : Y, y ∈ Set.range l ↔ u I J ∈ y.asIdeal ∧ v I J ∈ y.asIdeal)
      (g s : Y.functionFieldˣ) (_ : g.val = Y.germToFunctionField ⊤ G)
      (_ : s.val = Y.germToFunctionField ⊤ H),
    let k := Y ↘ Spec (.of K)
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
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ Y) (n : ℤ) =>
        (l x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = l x ∧ n = genericComponentLengthCycle A d
      reads D i (contribution g s w) ∧ reads E j (contribution s g t) ∧
        (∑ i : I, AlgebraicCycle.map (e i) height height
            (AlgebraicCycle.div (∏ j : {j // q₁ j = i}, (show (W i).functionFieldˣ from j.property ▸ N j.val))) x) =
          ∑ i : I, AlgebraicCycle.map (cycleComponentι T i.val) height height
            (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv i.val).toMonoidHom (d i))) x := by
  classical
  intro B Y D E i j G H dom noeth int ny str ft nd ne p fp dp bir l cl m cm q fq sq hl g s hg hs k
  let a := fun y : Y => ((Scheme.ΓSpecIso B).inv ≫ Y.presheaf.germ ⊤ y trivial) (u I J)
  let b := fun y : Y => ((Scheme.ΓSpecIso B).inv ≫ Y.presheaf.germ ⊤ y trivial) (v I J)
  have ha (y : Y) : algebraMap _ Y.functionField (a y) = g.val :=
    (Y.algebraMap_germ_eq_germToFunctionField (x := y) (U := ⊤) trivial G).trans hg.symm
  have hb (y : Y) : algebraMap _ Y.functionField (b y) = s.val :=
    (Y.algebraMap_germ_eq_germToFunctionField (x := y) (U := ⊤) trivial H).trans hs.symm
  have hzero (y : Y) : y ∈ Set.range l ↔ ¬ IsUnit (a y) ∧ ¬ IsUnit (b y) := by
    unfold a b
    rw [hl, Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff, Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff,
      not_not, not_not]
  obtain ⟨S, hS, supp, w, t, hw, ht⟩ := regularSpecialization_divisorUnits p g s a b ha hb
  obtain ⟨fi, dec, d, hd, u', cu, hu, q₁, e, ce, π, hf, hp, he, comm, prod⟩ :=
    regularSpecialization_groupedCoefficient p k l m q sq g s a b ha hb hzero S hS
      (fun y h => supp y (.inl h))
  refine ⟨S, hS, supp, w, t, hw, ht, fi, dec, d, hd, u', cu, hu, q₁, e, ce, π, hf, hp, he, comm, ?_⟩
  intro N x hx
  obtain ⟨hu', hv'⟩ := (hl _).mp (show l x ∈ Set.range l from ⟨x, rfl⟩)
  have h := regularSpecialization_reesLengths K I J p bir l m q sq x g s S w t hw ht hS supp hg hs hu' hv' hx
  refine ⟨?_, h.1, h.2, prod x⟩
  intro z hz
  have : IsSchemeTheoreticallyDominant p := IsSchemeTheoreticallyDominant.of_isDominant p
  rw [← p.coheight_apply_eq K k, ← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hz, hx]

end HodgeAtoms.Stack
