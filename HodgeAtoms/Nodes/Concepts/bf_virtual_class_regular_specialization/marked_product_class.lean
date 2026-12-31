module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_support
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.descend_unit
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_sum
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

set_option backward.isDefEq.respectTransparency false in
/-- A marked atlas with normalized branch divisors identifies the two fundamental classes. -/
theorem regularSpecialization_markedProductClass {K : Type} [Field K]
    (C N : StackOver (Spec (.of K))) (hC : IsSeparatedDMFiniteType C)
    (hN : IsSeparatedDMFiniteType N) (embed : StackOver.Hom C N)
    (hcl : IsClosedImmersion embed.left) (hpr : IsProperMorphismDMStacks hC hN embed)
    (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack N.X) (d : ℤ) (hd : 0 ≤ d)
    (atlas :
    ∃ (H : Scheme.{0}) (_ : IsNoetherian H)
      (τ : StackInGroupoids.Hom (schemeStack H) N.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) τ)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) τ)
      (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
    (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
      (m : ℤ) = d + 1) ∧
    ∃ (D : Fin n → H → ℤ),
      (∀ l, let ξ := ξ l
        let E := {x : H | StackPoints.ofScheme τ x = ξ}
        let obj := fun {T : Scheme.{0}} (g : T ⟶ H) => (τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{1} (Discrete (T ⟶ H)) from ⟨⟨g⟩⟩)
        ∃ s : ∀ x : E, (H.residueField x.val)ˣ,
          let w := fun x : E => (Scheme.ΓSpecIso (H.residueField x.val)).inv (s x).val
          (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (H.residueField x.val))
            (j : Spec (.of L) ⟶ Spec (H.residueField y.val)),
            Nonempty (obj (i ≫ H.fromSpecResidueField x.val) ≅ obj (j ≫ H.fromSpecResidueField y.val)) →
            i.appTop (w x) = j.appTop (w y)) ∧
          let V := reducedClosedSubscheme (ordAtlasSupport ξ τ)
          let i : V ⟶ H := reducedClosedSubschemeι (ordAtlasSupport ξ τ)
          letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
          letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
            fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
          (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
            let u := if h : StackPoints.ofScheme τ (i y.val) = ξ then s ⟨i y.val,h⟩ else 1
            let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
              (i.residueFieldMap y.val).hom.toMonoidHom) u
            AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
              (AlgebraicCycle.div r) (i z)) ∧
          (∀ x : H, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1)) ∧
      ∀ η : StackPoints N.X, (∃ m : ℕ,
        @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
        ∃ x : H, StackPoints.ofScheme τ x = η ∧
          let e : StackOver.Hom N N := 𝟙 N.toOver
          ∃ l r : ℤ, ((η ∉ stackPointsMap embed.left '' Set.range A₀.pointsMap ∧ l = 0) ∨
        ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
          (u : StackInGroupoids.Hom (schemeStack A) A₀.toStack)
          (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
          (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
          (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
          (a : A) (_ : a ∈ genericPoints A),
          letI := hA
          let ξ := StackPoints.ofScheme (u.vcomp (A₀.inclusionOver C).left) a
          (∃ m : ℕ, @height _ (specializationPreorder (StackPoints C.X)) ξ = m ∧ (m : ℤ) = d) ∧
          stackPointsMap embed.left ξ = η ∧
          l = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
            ((η ∉ stackPointsMap e.left '' Set.range B₀.pointsMap ∧ r = 0) ∨
        ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
          (u : StackInGroupoids.Hom (schemeStack A) B₀.toStack)
          (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
          (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
          (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
          (a : A) (_ : a ∈ genericPoints A),
          letI := hA
          let ξ := StackPoints.ofScheme (u.vcomp (B₀.inclusionOver N).left) a
          (∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) ξ = m ∧ (m : ℤ) = d) ∧
          stackPointsMap e.left ξ = η ∧
          r = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
            let target := ∑ j, w j * (D j x : ℚ)
            let rightLength := r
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
                  l = (∑ y : S, if a y = 0 then b y *
                    ∑ z ∈ fibre, div z y (res y (u y)) * (p.residueDegree z : ℤ) else 0) ∧
                  rightLength = (∑ y : S, if b y = 0 then a y *
                    ∑ z ∈ fibre, div z y (res y (v y)) * (p.residueDegree z : ℤ) else 0) ∧
                  target = ((
                  ∑ l, (AlgebraicCycle.map (e l) height height
                      (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ)) :
    chowProperPushforward K d hC hN embed hpr (closedSubstackFundamentalChowClass C hC A₀ d) =
      closedSubstackFundamentalChowClass N hN B₀ d := by
  classical
  obtain ⟨H, hH, τ, hτ, hs, n, w, ξ, hξ, orders, units, axes⟩ := atlas
  have boundary := regularSpecialization_lengthBoundary hC hN embed hcl hpr A₀ B₀ d τ hτ hs n w ξ hξ orders
  let z := cyclePushforward hC hN embed hpr d
      (closedSubstackFundamentalCycle_existsUnique C hC A₀ d).exists.choose -
      (closedSubstackFundamentalCycle_existsUnique N hN B₀ d).exists.choose
  obtain ⟨n', w', ξ', hξ', U, p, v, het, hsurj, hcompat, hcoeff⟩ := boundary (by
    intro l ζ E obj
    obtain ⟨s, agree, coeff, supp⟩ := units l
    refine ⟨s, agree, ?_⟩
    intro V i
    have gen := regularSpecialization_genericSupport N hN ζ τ hτ hs
    let r := fun y : genericPoints V =>
      Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
        (i.residueFieldMap y.val).hom.toMonoidHom) (s ⟨i y.val, gen y⟩)
    refine ⟨r, ?_, ?_, supp⟩
    · intro y C
      obtain ⟨f, hf, heval⟩ := regularSpecialization_componentEval i y.val (s ⟨i y.val, gen y⟩)
      exact ⟨⟨i y.val, gen y⟩, f, rfl, hf, heval⟩
    · intro z hz
      refine (coeff z hz).trans (finsum_congr fun y => ?_)
      dsimp only
      rw [dite_eq_left (gen y)]) (by
    intro η hη
    obtain ⟨x, hx, l, r, hl, hr, data⟩ := axes η hη
    refine ⟨x, hx, l, r, hl, hr, ?_⟩
    obtain ⟨X, Z, Y, hint, hn, hnorm, ox, fx, oz, fz, oy, fy, i, hi, p, hp, hfin,
      f, g, S, hS, hsupp, u, v, hu, hv, j, hj, hji, I, hI, dec, q, W, hW, hno,
      e, he, π, hπ, hdom, hcomp, y, hy, left, right, grouped⟩ := data
    have eq := regularSpecialization_normalizedPoint K i p f g S hS hsupp u v hu hv
      j hji q W e π hcomp y hy
    exact (Int.cast_sub l r).symm.trans
      ((congrArg (Int.cast : ℤ → ℚ) ((congrArg₂ (· - ·) left right).trans eq)).trans grouped.symm))
  choose f hf using fun l => (regularSpecialization_descendUnit N.X (ξ' l)
    (U l) (p l) (het l) (hsurj l) (v l) (hcompat l)).exists
  obtain ⟨W, hw, ν, f', h'⟩ := regularSpecialization_of_chartOrders N hN d hd z
    n' w' ξ' hξ' f (hcoeff f hf)
  exact regularSpecialization_principalSum hC hN embed hpr A₀ B₀ d ⟨n', w', W, hw, ν, f', h'⟩

end HodgeAtoms.Stack
