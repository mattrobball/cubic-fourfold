module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.abstract_product_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_product_atlas

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_witness
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_read
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.parameter_norm
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

set_option backward.isDefEq.respectTransparency false in
/-- Descent for marked affine charts equipped with two Rees quotient maps
whose kernels are the opposite parameters up to torsion. -/
theorem coneSpecialization_markedCharts {K : Type} [Field K]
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
    (k : ∀ m, Spec (B m) ⟶ Spec (.of K)) (T : M → Scheme.{0})
    [∀ m, IsNoetherianRing (B m)] [∀ m, LocallyOfFiniteType (k m)]
    (hu : ∀ m, u m ≠ 0) (hv : ∀ m, v m ≠ 0)
    (R S : M → CommRingCat.{0}) (I : ∀ m, Ideal (R m)) (J : ∀ m, Ideal (S m))
    (φ : ∀ m, B m ⟶ CommRingCat.of (I m).extendedReesAlgebra)
    (ψ : ∀ m, B m ⟶ CommRingCat.of (J m).extendedReesAlgebra)
    (hφ : ∀ m, Function.Surjective (φ m).hom) (hψ : ∀ m, Function.Surjective (ψ m).hom)
    (hφv : ∀ m, φ m (v m) = 0) (hψu : ∀ m, ψ m (u m) = 0)
    (hφu : ∀ m, φ m (u m) = Ideal.extendedReesAlgebra.tInv (I m))
    (hψv : ∀ m, ψ m (v m) = Ideal.extendedReesAlgebra.tInv (J m))
    (tφ : ∀ m (f : B m), φ m f = 0 → ∃ n : ℕ, u m ^ n * f ∈ Ideal.span {v m})
    (tψ : ∀ m (f : B m), ψ m f = 0 → ∃ n : ℕ, v m ^ n * f ∈ Ideal.span {u m})
    (l : ∀ m, T m ⟶ Spec (B m)) [∀ m, AlgebraicGeometry.IsClosedImmersion (l m)]
    (hl : ∀ m (y : Spec (B m)), y ∈ Set.range (l m) ↔ u m ∈ y.asIdeal ∧ v m ∈ y.asIdeal)
    (i : ∀ m, Spec (.of (I m).AssociatedGraded) ⟶ T m) (j : ∀ m, Spec (.of (J m).AssociatedGraded) ⟶ T m)
    [∀ m, AlgebraicGeometry.IsClosedImmersion (i m)] [∀ m, AlgebraicGeometry.IsClosedImmersion (j m)]
    (hi : ∀ m, i m ≫ l m = Spec.map (CommRingCat.ofHom
      (Ideal.extendedReesAlgebra.toAssociatedGraded (I m)).toRingHom) ≫ Spec.map (φ m))
    (hj : ∀ m, j m ≫ l m = Spec.map (CommRingCat.ofHom
      (Ideal.extendedReesAlgebra.toAssociatedGraded (J m)).toRingHom) ≫ Spec.map (ψ m))
    (t : ∀ m, T m ⟶ V m) [∀ m, AlgebraicGeometry.IsClosedImmersion (t m)]
    (Z : StackPoints N.X → Prop)
    (sat : ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x)))
    (dim : ∀ m (z : T m), (q m).asFiber (t m z) ∈ genericPoints ((q m).fiber (q m (t m z))) →
      coheight (l m z) + @height _ (specializationPreorder (StackPoints N.X))
        (StackPoints.ofScheme (τ m) (q m (t m z))) = (d.toNat : ℕ∞) + 2)
    (left : ∀ m, ∃ a : StackInGroupoids.Hom (schemeStack (Spec (.of (I m).AssociatedGraded))) A₀.toStack,
      IsTwoCartesian a (schemeStackMap (i m ≫ t m)) ((A₀.inclusionOver C).left.vcomp embed.left)
        ((schemeStackMap (q m)).vcomp (τ m)))
    (right : ∀ m, ∃ b : StackInGroupoids.Hom (schemeStack (Spec (.of (J m).AssociatedGraded))) B₀.toStack,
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
                      (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ) := by
  intro obj overlap
  refine regularSpecialization_markedProductAtlas C N hC hN embed hcl hpr A₀ B₀ d hd
    U V τ het cover q B u v k T (fun m => Spec (.of (I m).AssociatedGraded))
    (fun m => Spec (.of (J m).AssociatedGraded)) l hl i j t Z sat dim left right overlap ?_
  intro m
  exact regularSpecialization_abstractProductWitness K (B m) (u m) (v m) (I m) (J m)
    (φ m) (ψ m) (hφ m) (hψ m) (hφv m) (hψu m) (hφu m) (hψv m) (tφ m) (tψ m)
    (hu m) (hv m) (k m) (T m) (l m) (hl m) (i m) (j m) (hi m) (hj m) (t m)

end HodgeAtoms.Stack
