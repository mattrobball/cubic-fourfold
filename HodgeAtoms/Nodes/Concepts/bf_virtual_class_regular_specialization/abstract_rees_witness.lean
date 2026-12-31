module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.abstract_rees_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_model
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.abstract_rees_cycle

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
/-- For two marked axes with saturated parameter kernels, retain the normalized residue units and the entire finite diagram computing strict and common contributions at points of codimension two. -/
theorem regularSpecialization_abstractReesWitness (K : Type) [Field K]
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
      let I := {t : T // coheight (l t) = 1}
    let F := Units.map p.functionFieldMap.hom.toMonoidHom g
    let G := Units.map p.functionFieldMap.hom.toMonoidHom s
    ∃ (_ : Fintype I) (_ : DecidableEq I) (d : ∀ i : I, (T.residueField i.val)ˣ),
      (∀ i : I,
        let B := {z : X // p z = l i.val}
        letI := fun z : B => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
        let s := fun z : B => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
          (tameResidue X z.val (regularSpecialization_normalDivisor p k _ i.property z) F G)
        ∀ [Fintype B], d i = Units.map (l.residueFieldMap i.val).hom.toMonoidHom
          (∏ z : B, Units.map (Algebra.norm (Y.residueField (l i.val)) :
            X.residueField z.val →* Y.residueField (l i.val)) (s z))) ∧
      letI : ∀ i : I, IsLocallyNoetherian (cycleComponent T i.val) :=
        fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι T i.val)
      ∀ x : T, coheight (l x) = 2 →
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ T) (n : ℤ) =>
        (x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = x ∧ n = genericComponentLengthCycle A d
      ∃ left right : ℤ, reads D i left ∧ reads E j right ∧
      let target := ((∑ i : I, AlgebraicCycle.map (cycleComponentι T i.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv i.val).toMonoidHom (d i))) x : ℤ) : ℚ)
      ∃ (X Z Y : Scheme.{0})
        (_ : AlgebraicGeometry.IsIntegral X) (_ : IsLocallyNoetherian X) (_ : IsNormalScheme X)
        (_ : X.Over (Spec (.of K))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K)))
        (_ : Z.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Z ↘ Spec (.of K)))
        (_ : Y.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K)))
        (i : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion i)
        (p : Z ⟶ Y) (_ : p.IsOver (Spec (.of K))) (_ : IsFinite p)
        (f g : X.functionFieldˣ) (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
        (_hsupp : ∀ y : X,
          (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
        (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
        (_hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
          algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
        (_hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
          algebraMap (X.presheaf.stalk y.1) X.functionField (v y).val = g),
        let a := fun y : S => X.ord (f : X.functionField) y.1
        let b := fun y : S => X.ord (g : X.functionField) y.1
        let shared := fun y : S => a y ≠ 0 ∧ b y ≠ 0
        let J := {y : S // shared y}
        let V := fun y : J => cycleComponent X y.val.val
        let t := fun y : J => tameResidue X y.val.val (hS _ y.val.property) f g
        ∃ (j : ∀ y : J, V y ⟶ Z) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (j y)),
          (∀ y, j y ≫ i = cycleComponentι X y.val.val) ∧
          ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (q : J → I)
            (W : I → Scheme.{0}) (_ : ∀ y, AlgebraicGeometry.IsIntegral (W y))
            (_ : ∀ y, IsLocallyNoetherian (W y))
            (e : ∀ y, W y ⟶ Y) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (e y))
            (π : ∀ y, V y ⟶ W (q y)) (_ : ∀ y, IsFinite (π y)) (_ : ∀ y, IsDominant (π y)),
          (∀ y, π y ≫ e (q y) = j y ≫ p) ∧
          let N := fun y : J =>
            letI : Algebra (W (q y)).functionField (V y).functionField :=
              (π y).functionFieldMap.hom.toAlgebra
            Units.map (Algebra.norm (W (q y)).functionField :
              (V y).functionField →* (W (q y)).functionField) (t y)
          let r := fun l (y : {y // q y = l}) =>
            (show (W l).functionFieldˣ from y.property ▸ N y.val)
          let res := fun y : S => Units.map
            ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
          let div := fun (z : Z) (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
            haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
            AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) (i z)
          ∃ x : Y, (∀ z : Z, p z = x → Order.coheight (i z) = 2) ∧
            let fibre := (p.finite_preimage_singleton x).toFinset
            left = (∑ y : S, if a y = 0 then b y *
              ∑ z ∈ fibre, div z y (res y (u y)) * (p.residueDegree z : ℤ) else 0) ∧
            right = (∑ y : S, if b y = 0 then a y *
              ∑ z ∈ fibre, div z y (res y (v y)) * (p.residueDegree z : ℤ) else 0) ∧
            target = ((
            ∑ l, (AlgebraicCycle.map (e l) height height
                (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ) := by
  intro Y D E
  obtain ⟨ft, ny, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, no, fp, dp, bir, iso,
    Z, m, cm, q, fq, sq, S, hS, sup, w, t, hw, ht, fi, dec, d, hd, u', cu, hu,
    q₁, e, ce, π, hf, hp, he, comm, prod⟩ := regularSpecialization_abstractReesCycle K B u₀ v₀ I J φ ψ hφ hψ hφv hψu hφu hψv tφ tψ hu hv k T l hl i j hi hj
  refine ⟨ft, ny, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, no, fp, dp, bir, iso,
    fi, dec, d, hd, ?_⟩
  intro x hx
  obtain ⟨cod, left, right, corr⟩ := prod x hx
  let : X.Over (Spec (.of K)) := ⟨p ≫ k⟩
  let : T.Over (Spec (.of K)) := ⟨l ≫ k⟩
  let : Z.Over (Spec (.of K)) := ⟨q ≫ l ≫ k⟩
  have : q.IsOver (Spec (.of K)) := ⟨rfl⟩
  have ftx : LocallyOfFiniteType (X ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (p ≫ k))
  have ftt : LocallyOfFiniteType (T ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (l ≫ k))
  have ftz : LocallyOfFiniteType (Z ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem (@LocallyOfFiniteType) q (l ≫ k) (inferInstanceAs (LocallyOfFiniteType q)) ftt
  refine ⟨_, _, left, right, X, Z, T, ix, no, nx, inferInstance, ftx, inferInstance, ftz,
    inferInstance, ftt, m, cm, q, inferInstance, fq,
    Units.map p.functionFieldMap.hom.toMonoidHom g,
    Units.map p.functionFieldMap.hom.toMonoidHom s,
    S, hS, sup, w, t, hw, ht, u', cu, hu, _, fi, dec, q₁,
    fun i => cycleComponent Y (l i.val), fun _ => inferInstance,
    fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (l i.val)),
    e, ce, π, hf, hp, comm, x, cod, rfl, rfl, ?_⟩
  exact congrArg (fun n : ℤ => (n : ℚ)) corr.symm

end HodgeAtoms.Stack
