module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_norm
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_witness

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Extract the generic lifts of the correction support from a local
calculation. At each lift its residue value comes from the ambient divisor
and pulls back to the common norm on every smooth refinement. -/
theorem regularSpecialization_productData {K : Type} [Field K]
    {W U : Scheme.{0}} [IsLocallyNoetherian U] (q : U ⟶ W) [GeometricallyIntegral q]
    (B : CommRingCat.{0}) [IsDomain B] (u v : B) (k : Spec B ⟶ Spec (.of K))
    {T D E : Scheme.{0}} (l : T ⟶ Spec B) [AlgebraicGeometry.IsClosedImmersion l]
    (hl : ∀ y : Spec B, y ∈ Set.range l ↔ u ∈ y.asIdeal ∧ v ∈ y.asIdeal)
    (i : D ⟶ T) (j : E ⟶ T) (t : T ⟶ U) [AlgebraicGeometry.IsClosedImmersion t]
    (Z : W → Prop) (sat : ∀ x : U, x ∈ Set.range t ↔ Z (q x))
    (h : W → ℕ∞) (d₀ : ℕ)
    (dim : ∀ z : T, q.asFiber (t z) ∈ genericPoints (q.fiber (q (t z))) →
      coheight (l z) + h (q (t z)) = (d₀ : ℕ∞) + 2) :
    let Y := Spec B
    (∃ (_ : LocallyOfFiniteType k) (_ : IsNoetherian Y) (_ : AlgebraicGeometry.IsIntegral Y)
      (_ : IsLocallyNoetherian T) (_ : IsLocallyNoetherian D) (_ : IsLocallyNoetherian E)
      (g s : Y.functionFieldˣ),
      g.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv u) ∧
      s.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv v) ∧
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
                (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ)) →
    ∃ (A : Finset U) (b : ∀ y : A, (U.residueField y.val)ˣ),
      (∀ y : A, q.asFiber y.val ∈ genericPoints (q.fiber (q y.val))) ∧
      (∀ x : W, x ∈ A.image q ↔ Z x ∧ h x = (d₀ : ℕ∞) + 1) ∧
      (∀ y : A, ∃ (z : T) (e : y.val = t z) (r : Y.residueField (l z)),
        coheight (l z) = 1 ∧
        t.residueFieldMap z ((U.residueFieldCongr e).hom (b y).val) = l.residueFieldMap z r ∧
        ∀ (P : CommRingCat.{0}) [IsDomain P] (p : Spec P ⟶ Spec (.of K)) [LocallyOfFiniteType p]
          (φ : B ⟶ P) (_ : Smooth (Spec.map φ)) (w : Spec P) (hw : coheight w = 1)
          (ew : Spec.map φ w = l z),
          (Spec.map φ).residueFieldMap w ((Y.residueFieldCongr ew).inv r) =
            (regularSpecialization_chartNorm P p (φ u) (φ v) w hw).choose) ∧
      ∃ (_ : IsLocallyNoetherian D) (_ : IsLocallyNoetherian E),
      letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
        fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
      ∀ x : U, q.asFiber x ∈ genericPoints (q.fiber (q x)) → h (q x) = d₀ →
      let reads := fun (A : Scheme.{0}) [IsLocallyNoetherian A] (r : A ⟶ U) (n : ℤ) =>
        (x ∉ Set.range r ∧ n = 0) ∨
          ∃ d : A, d ∈ genericPoints A ∧ r d = x ∧ n = genericComponentLengthCycle A d
      ∃ left right : ℤ, reads D (i ≫ t) left ∧ reads E (j ≫ t) right ∧
      let target := ((∑ y : A, AlgebraicCycle.map (cycleComponentι U y.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (b y))) x : ℤ) : ℚ)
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
  intro Y data
  obtain ⟨ft, no, int, nt, nd, ne, g, s, hg, hs, X, p, ix, nx, nox, fp, dp, bir,
    _, fi, de, d, hd, A, b, e, he, hb, read⟩ := data
  have hp : genericPoint Y ∉ Set.range l := by
    intro hm
    have le := (PrimeSpectrum.le_iff_specializes (genericPoint Y : PrimeSpectrum B)
      (⟨⊥, inferInstance⟩ : PrimeSpectrum B)).mpr
        (genericPoint_specializes (⟨⊥, inferInstance⟩ : PrimeSpectrum B))
    have hu : u = 0 := le ((hl _).mp hm).1
    rw [hu, map_zero, map_zero] at hg
    exact g.ne_zero hg
  obtain ⟨gen, supp, cod⟩ := regularSpecialization_axisHeight l t q hp Z sat h d₀ dim A e he
  refine ⟨A, b, gen, supp, ?_, nd, ne, fun x hx hq => read x (cod x hx hq)⟩
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  let : Fintype {a : X // p a = l z.val} := (p.finite_preimage_singleton _).fintype
  have H := hd z
  dsimp only at H
  refine ⟨z.val, he z, _, z.property, (hb z).trans (congrArg Units.val H), ?_⟩
  intro P _ p' _ φ sm w hw ew
  exact (regularSpecialization_chartNorm P p' (φ u) (φ v) w hw).choose_spec B φ sm u v
    rfl rfl p bir k g s hg hs _ z.property ew

end HodgeAtoms.Stack
