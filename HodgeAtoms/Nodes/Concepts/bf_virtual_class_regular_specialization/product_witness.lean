module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.zero_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.image_sum

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The two strict axes and the residue correction can be read after
embedding the common zero into a product chart. This includes points
outside the common zero where all three coefficients vanish. -/
theorem regularSpecialization_productWitness (K : Type) [Field K] {R : Type} [CommRing R]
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
    ∀ {U : Scheme.{0}} [IsLocallyNoetherian U] (t : T ⟶ U)
      [AlgebraicGeometry.IsClosedImmersion t],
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
      ∃ (A : Finset U) (v : ∀ y : A, (U.residueField y.val)ˣ) (e : I ≃ A)
        (he : ∀ i, (e i).val = t i.val),
        (∀ i, t.residueFieldMap i.val
          ((U.residueFieldCongr (he i)).hom (v (e i)).val) = (d i).val) ∧
      letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
        fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
      ∀ x : U, (∀ z : T, t z = x → coheight (l z) = 2) →
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ U) (n : ℤ) =>
        (x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = x ∧ n = genericComponentLengthCycle A d
      ∃ left right : ℤ, reads D (i ≫ t) left ∧ reads E (j ≫ t) right ∧
      let target := ((∑ y : A, AlgebraicCycle.map (cycleComponentι U y.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (v y))) x : ℤ) : ℚ)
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
  intro B Y D E L T l i j k U _ t _
  obtain ⟨ft, ny, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, no, fp, dp, bir, iso,
    fi, dec, d, hd, points⟩ := regularSpecialization_reesWitness K I J
  let M := {z : T // coheight (l z) = 1}
  obtain ⟨A,v,e,he,hv,on,off⟩ :=
    regularSpecialization_imageSum t (fun z : M => z.val) Subtype.val_injective d
  refine ⟨ft, ny, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, no, fp, dp, bir, iso,
    fi, dec, d, hd, A,v,e,he,hv,?_⟩
  intro x hx
  by_cases h : x ∈ Set.range t
  · obtain ⟨z,rfl⟩ := h
    obtain ⟨a,b,ha,hb,hw⟩ := points z (hx z rfl)
    refine ⟨a,b,?_,?_,?_⟩
    · rcases ha with ⟨ho,h₀⟩ | ⟨y,hy,rfl,hy'⟩
      · exact .inl ⟨fun ⟨y,h⟩ => ho ⟨y,t.isClosedEmbedding.injective h⟩,h₀⟩
      · exact .inr ⟨y,hy,rfl,hy'⟩
    · rcases hb with ⟨ho,h₀⟩ | ⟨y,hy,rfl,hy'⟩
      · exact .inl ⟨fun ⟨y,h⟩ => ho ⟨y,t.isClosedEmbedding.injective h⟩,h₀⟩
      · exact .inr ⟨y,hy,rfl,hy'⟩
    · dsimp only at on
      rw [on z]
      exact hw
  · refine ⟨0,0,.inl ⟨fun ⟨y,hy⟩ => h ⟨i y,hy⟩, rfl⟩,
      .inl ⟨fun ⟨y,hy⟩ => h ⟨j y,hy⟩, rfl⟩, ?_⟩
    dsimp only at off
    rw [off x h, Int.cast_zero]
    exact regularSpecialization_zeroWitness K

end HodgeAtoms.Stack
