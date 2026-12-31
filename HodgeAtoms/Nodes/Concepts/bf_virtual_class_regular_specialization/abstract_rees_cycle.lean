module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.abstract_rees_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_model
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
/-- For two strict axes in an affine integral scheme of finite type, the finite normalization and both strict length computations descend to the common zero scheme. -/
theorem regularSpecialization_abstractReesCycle (K : Type) [Field K]
    (B : CommRingCat.{0}) (u₀ v₀ : B)
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (I : Ideal R₁) (J : Ideal R₂)
    (φ : B ⟶ CommRingCat.of I.extendedReesAlgebra)
    (ψ : B ⟶ CommRingCat.of J.extendedReesAlgebra)
    (hφ : Function.Surjective φ.hom) (hψ : Function.Surjective ψ.hom)
    (hφv : φ v₀ = 0) (hψu : ψ u₀ = 0)
    (hφu : φ u₀ = Ideal.extendedReesAlgebra.tInv I)
    (hψv : ψ v₀ = Ideal.extendedReesAlgebra.tInv J)
    (tφ : ∀ f : B, φ f = 0 → ∃ n : ℕ, u₀ ^ n * f ∈ Ideal.span {v₀})
    (tψ : ∀ f : B, ψ f = 0 → ∃ n : ℕ, v₀ ^ n * f ∈ Ideal.span {u₀})
    [IsDomain B] [IsNoetherianRing B] (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    (k : Spec B ⟶ Spec (.of K)) [ft : LocallyOfFiniteType k]
    (T : Scheme.{0}) (l : T ⟶ Spec B) [cl : AlgebraicGeometry.IsClosedImmersion l]
    (hl : ∀ y : Spec B, y ∈ Set.range l ↔ u₀ ∈ y.asIdeal ∧ v₀ ∈ y.asIdeal)
    (i : Spec (.of I.AssociatedGraded) ⟶ T) (j : Spec (.of J.AssociatedGraded) ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    (hi : i ≫ l = Spec.map (CommRingCat.ofHom (Ideal.extendedReesAlgebra.toAssociatedGraded I).toRingHom) ≫ Spec.map φ)
    (hj : j ≫ l = Spec.map (CommRingCat.ofHom (Ideal.extendedReesAlgebra.toAssociatedGraded J).toRingHom) ≫ Spec.map ψ) :
    let Y := Spec B
    let D := Spec (.of I.AssociatedGraded)
    let E := Spec (.of J.AssociatedGraded)
    ∃ (_ : LocallyOfFiniteType k) (_ : IsNoetherian Y) (_ : AlgebraicGeometry.IsIntegral Y)
      (_ : IsLocallyNoetherian T) (_ : IsLocallyNoetherian D) (_ : IsLocallyNoetherian E)
      (g s : Y.functionFieldˣ),
      g.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv u₀) ∧
      s.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv v₀) ∧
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
  intro Y D E
  have ny : IsNoetherian Y := inferInstanceAs (IsNoetherian (Spec B))
  have int : AlgebraicGeometry.IsIntegral Y := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec B))
  have hn (r : B) (hr : r ≠ 0) :
      Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv r) ≠ 0 := by
    erw [TauCeti.germToFunctionField_ΓSpecIso_inv B]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B (Spec B).functionField)).mpr hr
  let g := Units.mk0 _ (hn _ hu)
  let s := Units.mk0 _ (hn _ hv)
  obtain ⟨X, p, ix, nx, fp, dp, bir, iso⟩ := regularSpecialization_normalModel k
  let : Y.Over (Spec (.of K)) := ⟨k⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := ft
  have nt : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian l
  have nd : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian i
  have ne : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian j
  have no : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let m := Limits.pullback.fst p l
  let q := Limits.pullback.snd p l
  have sq := IsPullback.of_hasPullback p l
  refine ⟨ft, ny, int, nt, nd, ne, g, s, rfl, rfl, X, p, ix, nx, no, fp, dp, bir, iso,
    _, m, inferInstance, q, inferInstance, sq, ?_⟩
  have h := regularSpecialization_abstractReesPoint K B u₀ v₀ I J φ ψ hφ hψ hφv hψu hφu hψv tφ tψ p bir l m q sq hl g s rfl rfl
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
