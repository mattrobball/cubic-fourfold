module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_witness
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_read
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.parameter_norm
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_units
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

set_option backward.isDefEq.respectTransparency false in
/-- Descent of the two strict lengths and the normalized correction on
marked product charts related by smooth changes of both parameters. -/
theorem regularSpecialization_markedProductAtlas {K : Type} [Field K]
    (C N : StackOver (Spec (.of K))) (hC : IsSeparatedDMFiniteType C)
    (hN : IsSeparatedDMFiniteType N) (embed : StackOver.Hom C N)
    (hcl : IsClosedImmersion embed.left) (hpr : IsProperMorphismDMStacks hC hN embed)
    (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack N.X) (d : ℤ) (hd : 0 ≤ d)
    {M : Type} [Fintype M] (U V : M → Scheme.{0})
    [∀ m, IsNoetherian (U m)] [∀ m, IsLocallyNoetherian (V m)]
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
    (het : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
    (cover : ∀ η : StackPoints N.X, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = η)
    (q : ∀ m, V m ⟶ U m) [∀ m, Smooth (q m)] [∀ m, GeometricallyIntegral (q m)]
    (B : M → CommRingCat.{0}) [∀ m, IsDomain (B m)] (u v : ∀ m, B m)
    (k : ∀ m, Spec (B m) ⟶ Spec (.of K)) (T D E : M → Scheme.{0})
    (l : ∀ m, T m ⟶ Spec (B m)) [∀ m, AlgebraicGeometry.IsClosedImmersion (l m)]
    (hl : ∀ m (y : Spec (B m)), y ∈ Set.range (l m) ↔ u m ∈ y.asIdeal ∧ v m ∈ y.asIdeal)
    (i : ∀ m, D m ⟶ T m) (j : ∀ m, E m ⟶ T m)
    (t : ∀ m, T m ⟶ V m) [∀ m, AlgebraicGeometry.IsClosedImmersion (t m)]
    (Z : StackPoints N.X → Prop)
    (sat : ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x)))
    (dim : ∀ m (z : T m), (q m).asFiber (t m z) ∈ genericPoints ((q m).fiber (q m (t m z))) →
      coheight (l m z) + @height _ (specializationPreorder (StackPoints N.X))
        (StackPoints.ofScheme (τ m) (q m (t m z))) = (d.toNat : ℕ∞) + 2)
    (left : ∀ m, ∃ a : StackInGroupoids.Hom (schemeStack (D m)) A₀.toStack,
      IsTwoCartesian a (schemeStackMap (i m ≫ t m)) ((A₀.inclusionOver C).left.vcomp embed.left)
        ((schemeStackMap (q m)).vcomp (τ m)))
    (right : ∀ m, ∃ b : StackInGroupoids.Hom (schemeStack (E m)) B₀.toStack,
      IsTwoCartesian b (schemeStackMap (j m ≫ t m)) (B₀.inclusionOver N).left
        ((schemeStackMap (q m)).vcomp (τ m))) :
    let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
      ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
      ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
        (f : B m ⟶ P) (g : B n ⟶ P),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u m) = g (u n) ∧ f (v m) = g (v n) ∧
        ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
          c ≫ Spec.map f = r ≫ a ≫ l m ∧ c ≫ Spec.map g = r ≫ b ≫ l n) →
    (∀ m,
      let Y := Spec (B m)
      let B := B m
      let k := k m
      let T := T m
      let U := V m
      let D := D m
      let E := E m
      let l := l m
      let i := i m
      let j := j m
      let t := t m
      ∃ (_ : LocallyOfFiniteType k) (_ : IsNoetherian Y) (_ : AlgebraicGeometry.IsIntegral Y)
        (_ : IsLocallyNoetherian T) (_ : IsLocallyNoetherian D) (_ : IsLocallyNoetherian E)
        (g s : Y.functionFieldˣ),
        g.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv (u m)) ∧
        s.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv (v m)) ∧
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
              (hsupp : ∀ y : X,
                (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
              (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
              (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
                algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
              (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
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
                      (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ) := by
  intro obj overlap data
  have hn (m : M) : IsLocallyNoetherian (Spec (B m)) := by
    have := (data m).choose
    exact LocallyOfFiniteType.isLocallyNoetherian (k m)
  have hu (m : M) : u m ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, g, _, hg, _⟩ := data m
    intro h
    rw [h, map_zero, map_zero] at hg
    exact g.ne_zero hg
  let heightN := @height _ (specializationPreorder (StackPoints N.X))
  have localData (m : M) := regularSpecialization_productData (q m) (B m) (u m) (v m) (k m)
    (l m) (hl m) (i m) (j m) (t m) (fun x => Z (StackPoints.ofScheme (τ m) x))
    (sat m) (fun x => heightN (StackPoints.ofScheme (τ m) x)) d.toNat (dim m) (data m)
  choose S s gen supp norm read using localData
  have units := regularSpecialization_axisUnits N U V τ q B u v hn hu T l hl t S s norm overlap
  let P := fun (η : StackPoints N.X) (target : ℚ) =>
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
        let rightLength := r
        ∃ (X Z Y : Scheme.{0})
          (_ : AlgebraicGeometry.IsIntegral X) (_ : IsLocallyNoetherian X) (_ : IsNormalScheme X)
          (_ : X.Over (Spec (.of K))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K)))
          (_ : Z.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Z ↘ Spec (.of K)))
          (_ : Y.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K)))
          (i : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion i)
          (p : Z ⟶ Y) (_ : p.IsOver (Spec (.of K))) (_ : IsFinite p)
          (f g : X.functionFieldˣ) (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
          (hsupp : ∀ y : X,
            (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
          (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
          (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
            algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
          (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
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
                  (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ)
  have H := regularSpecialization_atlasRead N hN d P U τ het cover V q S gen s units
  refine (fun h => ?_) (H ?_ ?_ ?_)
  · obtain ⟨no, τ', he, hs, _, n, ξ, hξ, D', hD, h⟩ := h
    exact ⟨_, no, τ', he, hs, n, fun _ => 1, ξ, hξ, D', hD, h⟩
  · intro m z n y e
    have hz := (supp m z.val).mp z.property
    rw [e] at hz
    exact (supp n y).mpr hz
  · intro m z
    have hz := ((supp m z.val).mp z.property).2
    exact ⟨d.toNat + 1, by rw [Nat.cast_add, Nat.cast_one]; exact hz,
      by simp [Int.toNat_of_nonneg hd]⟩
  · intro m x hx hη
    obtain ⟨nd, ne, localRead⟩ := read m
    have hh : heightN (StackPoints.ofScheme (τ m) (q m x)) = d.toNat := by
      obtain ⟨b, hb, rfl⟩ := hη
      simpa using hb
    obtain ⟨a, b, ha, hb, witness⟩ := localRead x hx hh
    obtain ⟨α, hα⟩ := left m
    obtain ⟨β, hβ⟩ := right m
    have smooth := compositionRepresentableSmooth (schemeStackMap (q m)) (τ m)
      (schemeStackMap_isRepresentableWith_smooth (q m)) (isRepresentableWith_smooth_of_etale (het m))
    have heq : StackPoints.ofScheme ((schemeStackMap (q m)).vcomp (τ m)) x =
        StackPoints.ofScheme (τ m) (q m x) := StackPoints.ofScheme_precomp _ _ _
    let e : StackOver.Hom N N := 𝟙 N.toOver
    have he : IsClosedImmersion e.left := isClosedImmersion_id N.X
    have hp := isProperMorphismDMStacks_of_isClosedImmersion hN hN e he
    refine ⟨a, b, regularSpecialization_chartLength hC hN embed hcl hpr A₀ d _ hη a
      _ smooth α _ hα x heq ha, regularSpecialization_chartLength hN hN e he hp B₀ d _ hη b
      _ smooth β _ ?_ x heq hb, witness⟩
    let r : B₀.toStack.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor := (B₀.inclusionOver N).left
    exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot (Iso.refl _)
      (Bicategory.rightUnitor r).symm (isTwoCartesian_swap hβ))

end HodgeAtoms.Stack
