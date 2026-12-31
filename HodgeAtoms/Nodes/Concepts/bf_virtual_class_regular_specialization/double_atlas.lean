module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_product_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

open HodgeAtoms.doubleExtRees
set_option backward.isDefEq.respectTransparency false in
/-- The strict axes and normalized correction descend from a finite covering
family of double deformation charts with compatible smooth lifts. -/
theorem regularSpecialization_doubleAtlas {K : Type} [Field K]
    (C N : StackOver (Spec (.of K))) (hC : IsSeparatedDMFiniteType C)
    (hN : IsSeparatedDMFiniteType N) (embed : StackOver.Hom C N)
    (hcl : IsClosedImmersion embed.left) (hpr : IsProperMorphismDMStacks hC hN embed)
    (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack N.X) (d : ℤ) (hd : 0 ≤ d)
    {M : Type} [Fintype M] (A : M → DoubleDeformationChart K N.X d.toNat)
    (cover : ∀ η : StackPoints N.X, ∃ (m : M) (x : (A m).U), StackPoints.ofScheme (A m).τ x = η) :
    let U := fun m => (A m).U
    let V := fun m => (A m).V
    let τ := fun m => (A m).τ
    let q := fun m => (A m).q
    let B := fun m => CommRingCat.of (doubleExtRees (A m).I (A m).J)
    let u : ∀ m, B m := fun m => doubleExtRees.u (A m).I (A m).J
    let v : ∀ m, B m := fun m => doubleExtRees.v (A m).I (A m).J
    let T := fun m => Spec (.of (B m ⧸ Ideal.span {u m, v m}))
    let D := fun m =>
      letI : CommRing (A m).J.AssociatedGraded := inferInstanceAs (CommRing (A m).J.AssociatedGraded)
      letI : Algebra (A m).R (A m).J.AssociatedGraded := inferInstanceAs (Algebra (A m).R (A m).J.AssociatedGraded)
      Spec (.of ((A m).I.map
      (algebraMap (A m).R (A m).J.AssociatedGraded)).AssociatedGraded)
    let E := fun m =>
      letI : CommRing (A m).I.AssociatedGraded := inferInstanceAs (CommRing (A m).I.AssociatedGraded)
      letI : Algebra (A m).R (A m).I.AssociatedGraded := inferInstanceAs (Algebra (A m).R (A m).I.AssociatedGraded)
      Spec (.of ((A m).J.map
      (algebraMap (A m).R (A m).I.AssociatedGraded)).AssociatedGraded)
    let l : ∀ m, T m ⟶ Spec (B m) := fun m =>
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {u m, v m})))
    let i : ∀ m, D m ⟶ T m := fun m =>
      letI : CommRing (A m).J.AssociatedGraded := inferInstanceAs (CommRing (A m).J.AssociatedGraded)
      letI : Algebra (A m).R (A m).J.AssociatedGraded := inferInstanceAs (Algebra (A m).R (A m).J.AssociatedGraded)
      Spec.map (CommRingCat.ofHom (toRightAssocGradedLift (A m).I (A m).J))
    let j : ∀ m, E m ⟶ T m := fun m =>
      letI : CommRing (A m).I.AssociatedGraded := inferInstanceAs (CommRing (A m).I.AssociatedGraded)
      letI : Algebra (A m).R (A m).I.AssociatedGraded := inferInstanceAs (Algebra (A m).R (A m).I.AssociatedGraded)
      Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift (A m).I (A m).J))
    let t : ∀ m, T m ⟶ V m := fun m => (A m).t
    ∀ (Z : StackPoints N.X → Prop)
    (_sat : ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x)))
    (_left : ∀ m, ∃ a : StackInGroupoids.Hom (schemeStack (D m)) A₀.toStack,
      IsTwoCartesian a (schemeStackMap (i m ≫ t m)) ((A₀.inclusionOver C).left.vcomp embed.left)
        ((schemeStackMap (q m)).vcomp (τ m)))
    (_right : ∀ m, ∃ b : StackInGroupoids.Hom (schemeStack (E m)) B₀.toStack,
      IsTwoCartesian b (schemeStackMap (j m ≫ t m)) (B₀.inclusionOver N).left
        ((schemeStackMap (q m)).vcomp (τ m))),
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
  intro U V τ q B u v T D E l i j t Z sat left right obj overlap
  obtain ⟨hAlg, atlas, _, hft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff N).mp hN.2.2
  have hlft := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff N).mpr ⟨hAlg, atlas, hft⟩
  let g := fun m => N.str (((A m).τ.app ⟨op (A m).U⟩).toFunctor.obj
    (show ULift.{1} (Discrete ((A m).U ⟶ (A m).U)) from ⟨⟨𝟙 _⟩⟩))
  have hg (m : M) : LocallyOfFiniteType (g m) :=
    chartStr_locallyOfFiniteType N hlft (A m).τ (isRepresentableWith_smooth_of_etale (A m).etale)
  have hU (m : M) : IsNoetherian (U m) := by
    have : IsLocallyNoetherian (U m) := LocallyOfFiniteType.isLocallyNoetherian (g m)
    have : CompactSpace (U m) := (A m).compact
    exact ⟨⟩
  have hq (m : M) : Smooth (q m) := (A m).smooth
  have hq' (m : M) : GeometricallyIntegral (q m) := (A m).integral
  have hV (m : M) : IsLocallyNoetherian (V m) :=
    LocallyOfFiniteType.isLocallyNoetherian (q m)
  have hB (m : M) : IsDomain (B m) := by
    have : IsDomain (A m).R := (A m).domain
    exact inferInstanceAs (IsDomain (doubleExtRees (A m).I (A m).J))
  have ht (m : M) : AlgebraicGeometry.IsClosedImmersion (t m) := (A m).closed
  have hl (m : M) : AlgebraicGeometry.IsClosedImmersion (l m) :=
    (regularSpecialization_commonZero (A m).I (A m).J).1
  let k : ∀ m, Spec (B m) ⟶ Spec (.of K) := fun m =>
    letI := (A m).alg
    Spec.map (CommRingCat.ofHom ((algebraMap (A m).R (B m)).comp (algebraMap K (A m).R)))
  refine regularSpecialization_markedProductAtlas C N hC hN embed hcl hpr A₀ B₀ d hd U V τ
    (fun m => (A m).etale) cover q B u v k T D E l
    (fun m => (regularSpecialization_commonZero (A m).I (A m).J).2.2.2.2.1)
    i j t Z sat ?_ left right overlap ?_
  · intro m z hz
    let := (A m).alg
    have := (A m).finite
    have := (A m).domain
    have : PureRelativeDimension (A m).r (q m) := (A m).pure
    let : (U m).Over (Spec (.of K)) := ⟨g m⟩
    let : (V m).Over (Spec (.of K)) := ⟨q m ≫ g m⟩
    have : (q m).IsOver (Spec (.of K)) := ⟨rfl⟩
    have : LocallyOfFiniteType (U m ↘ Spec (.of K)) := hg m
    have : LocallyOfFiniteType (V m ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (q m ≫ g m))
    have : LocallyOfFiniteType (k m) :=
      (regularSpecialization_productWitness K (A m).I (A m).J (t m)).choose
    exact regularSpecialization_productHeight N hN (τ m) (A m).etale (q m) (A m).r
      (A m).I (A m).J d.toNat (A m).dim (t m) (k m) (l m) z hz
  · intro m
    let := (A m).alg
    have := (A m).finite
    have := (A m).domain
    exact regularSpecialization_productWitness K (A m).I (A m).J (t m)

end HodgeAtoms.Stack
