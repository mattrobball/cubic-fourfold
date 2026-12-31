module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_coefficient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_orders

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry IntegralSubstack HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical

/-- Descend a finite saturated family of residue units to a finite
list of stack orders. Their sum one dimension below is the sum
of the principal cycles on the atlas, with every lift counted once. -/
theorem regularSpecialization_totalCoefficient {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) (d : ℤ)
    (A : Set U) [Fintype A]
    (sat : ∀ x ∈ A, ∀ y, StackPoints.ofScheme t x = StackPoints.ofScheme t y → y ∈ A)
    (ha : ∀ x : A, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme t x.val) = m ∧ (m : ℤ) = d + 1)
    (s : ∀ x : A, (U.residueField x.val)ˣ) :
    let obj := fun {T : Scheme.{0}} (g : T ⟶ U) => (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩)
    let w := fun x : A => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
    (∀ (L : Type) [Field L] (x y : A) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
      (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
      Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
      i.appTop (w x) = j.appTop (w y)) →
    ∃ (n : ℕ) (ξ : Fin n → StackPoints X.X),
      (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) (ξ l) = m ∧
        (m : ℤ) = d + 1) ∧
      ∃ (D : Fin n → U → ℤ),
        (∀ l, let ξ := ξ l
          let E := {x : U | StackPoints.ofScheme t x = ξ}
          ∃ u : ∀ x : E, (U.residueField x.val)ˣ,
            let v := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (u x).val
            (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
              (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
              Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
              i.appTop (v x) = j.appTop (v y)) ∧
            let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
            let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
            letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
            letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
              fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
            (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
              let b := if h : StackPoints.ofScheme t (i y.val) = ξ then u ⟨i y.val,h⟩ else 1
              let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
                (i.residueFieldMap y.val).hom.toMonoidHom) b
              AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
                (AlgebraicCycle.div r) (i z)) ∧
            (∀ x : U, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1)) ∧
        letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
        ∀ x : U, (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
          (StackPoints.ofScheme t x) = m ∧ (m : ℤ) = d) →
          ∑ l, D l x = ∑ y : A, AlgebraicCycle.map (cycleComponentι U y.val) height height
            (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (s y))) x := by
  intro obj w hs
  let f : A → StackPoints X.X := fun a => StackPoints.ofScheme t a.val
  let B := Set.range f
  let _ : Fintype B := (Set.finite_range f).fintype
  let n := Fintype.card B
  let e : B ≃ Fin n := Fintype.equivFin B
  let ξ : Fin n → StackPoints X.X := fun l => (e.symm l).val
  let g : A → Fin n := fun a => e ⟨f a, Set.mem_range_self _⟩
  have hg (a : A) (l) : g a = l ↔ f a = ξ l := by
    rw [show g a = _ from rfl, ← e.apply_symm_apply l, e.injective.eq_iff]
    simp [ξ, Subtype.ext_iff]
  have he (l : Fin n) : ∃ a : A, f a = ξ l := (e.symm l).property
  have hξ (l : Fin n) : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (ξ l) = m ∧ (m : ℤ) = d + 1 := by
    obtain ⟨a, h⟩ := he l
    rw [← h]
    exact ha a
  refine ⟨n, ξ, hξ, ?_⟩
  let E := fun l => {x : U // StackPoints.ofScheme t x = ξ l}
  have mem (l) (x : E l) : x.val ∈ A := by
    obtain ⟨a, h⟩ := he l
    exact sat a.val a.property x.val (h.trans x.property.symm)
  let b := fun l (x : E l) => (⟨x.val, mem l x⟩ : A)
  let u := fun l (x : E l) => s (b l x)
  have h := fun l => regularSpecialization_residueOrders X hX (ξ l) t ht hts (u l)
    (fun L _ x y => hs L (b l x) (b l y))
  choose F hF using h
  refine ⟨fun l x => ordAtlas t x (F l).val, fun l =>
    ⟨u l, fun L _ x y => hs L (b l x) (b l y), (hF l).1, (hF l).2.1⟩, ?_⟩
  rintro x ⟨m, hx, rfl⟩
  rw [← Fintype.sum_fiberwise g]
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨k, hk, heq⟩ := hξ l
  have hh : @height _ (specializationPreorder (StackPoints X.X)) (ξ l) = (m : ℕ∞) + 1 := by
    rw [hk, show k = m + 1 by omega, Nat.cast_add, Nat.cast_one]
  refine (regularSpecialization_atlasCoefficient X hX (ξ l) t ht hts m hh (u l)
    (fun x => ordAtlas t x (F l).val) (hF l).1 (hF l).2.1 x hx).trans ?_
  let q : {a : A // g a = l} ≃ E l :=
    { toFun := fun a => ⟨a.val.val, (hg a.val l).mp a.property⟩
      invFun := fun y => ⟨b l y, (hg _ _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv q, finsum_eq_sum_of_fintype]
  rfl

end HodgeAtoms.Stack
