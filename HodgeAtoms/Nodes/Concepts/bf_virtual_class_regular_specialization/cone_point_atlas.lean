module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_marked_charts
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_read_axis
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_image_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_nested_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_common_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_saturation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_smooth

public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

open scoped AlgebraicGeometry
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- On a finite family of nested ambient charts, a saturated central locus, the two conormal
diagrams and smooth refinements with compatible marked points give
the atlas computing the specialization coefficients. -/
theorem coneSpecialization_pointAtlas {K₀ : Type} [Field K₀]
    {W₁ W₂ V₁ V₂ : StackOver (Spec (.of K₀))}
    {w₁ : StackOver.Hom W₁ V₁} {w₂ : StackOver.Hom W₂ V₂}
    (D₁ : StackDeformationSpace w₁) (D₂ : StackDeformationSpace w₂)
    (h₁ : IsSeparatedDMFiniteType D₁.total) (h₂ : IsSeparatedDMFiniteType D₂.total)
    (CE : ClosedSubstack V₁.X) (CE' : ClosedSubstack V₂.X)
    (F : ClosedSubstack D₁.total.X) (H : ClosedSubstack D₂.total.X)
    (eF : F.inverseImage (D₁.zero.openComplement D₁.total).2.left =
      CE.inverseImage D₁.openProjection.left)
    (fF : IsFlatMorphismDMStacks ((F.inclusionOver D₁.total).left.vcomp D₁.parameter))
    (eH : H.inverseImage (D₂.zero.openComplement D₂.total).2.left =
      CE'.inverseImage D₂.openProjection.left)
    (fH : IsFlatMorphismDMStacks ((H.inclusionOver D₂.total).left.vcomp D₂.parameter))
    (N : StackOver (Spec (.of K₀))) (hN : IsSeparatedDMFiniteType N)
    (embed : StackOver.Hom (D₁.zero.toStackOver D₁.total) N)
    (z : StackOver.Hom (D₂.zero.toStackOver D₂.total) N)
    (hcl : IsClosedImmersion embed.left) (hz : IsClosedImmersion z.left)
    (hC : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    (hpr : IsProperMorphismDMStacks hC hN embed)
    (B₀ : ClosedSubstack N.X)
    (eB : B₀.inverseImage z.left = H.inverseImage (D₂.zero.inclusionOver D₂.total).left)
    (himage : ∀ T y, B₀.objects.prop T y → ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y))
    (d : ℤ) (hd : 0 ≤ d)
    {M : Type} [Fintype M] (U V : M → Scheme.{0})
    [∀ m, IsNoetherian (U m)] [∀ m, IsLocallyNoetherian (V m)]
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
    (het : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
    (cover : ∀ η : StackPoints N.X, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = η)
    (q : ∀ m, V m ⟶ U m) [∀ m, Smooth (q m)] [∀ m, GeometricallyIntegral (q m)]
    [∀ m, (U m).Over (Spec (.of K₀))] [∀ m, (V m).Over (Spec (.of K₀))]
    [∀ m, LocallyOfFiniteType (U m ↘ Spec (.of K₀))]
    [∀ m, LocallyOfFiniteType (V m ↘ Spec (.of K₀))]
    [∀ m, (q m).IsOver (Spec (.of K₀))]
    (r : M → ℕ) [∀ m, PureRelativeDimension (r m) (q m)]
    (R : M → CommRingCat.{0}) [∀ m, IsDomain (R m)]
    [∀ m, Algebra K₀ (R m)] [∀ m, Algebra.FiniteType K₀ (R m)]
    (hR : ∀ m, TauCeti.IsPureDimensional (d.toNat + r m) (PrimeSpectrum (R m)))
    (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
    (G G' : M → CommRingCat.{0})
    (π : ∀ m, (I m).extendedReesAlgebra →+* G m)
    (π' : ∀ m, (J m).extendedReesAlgebra →+* G' m)
    (sur : ∀ m, Function.Surjective (π m)) (sur' : ∀ m, Function.Surjective (π' m))
    (ker : ∀ m, RingHom.ker (π m) = Ideal.span {tInv (I m)})
    (ker' : ∀ m, RingHom.ker (π' m) = Ideal.span {tInv (J m)}) :
    let B : M → CommRingCat.{0} := fun m => CommRingCat.of (nestedIdeal (I m) (J m)).extendedReesAlgebra
    let u : ∀ m, B m := fun m => tInv (nestedIdeal (I m) (J m))
    let v : ∀ m, B m := fun m => algebraMap (I m).extendedReesAlgebra (B m) (tInv (I m))
    let L : ∀ m, Ideal (B m) := fun m => (Ideal.span {u m, v m} : Ideal (B m))
    let T : M → Scheme.{0} := fun m => Spec (.of (B m ⧸ L m))
    let l : ∀ m, T m ⟶ Spec (B m) := fun m => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L m)))
    let A : ∀ m, Ideal (G m) := fun m => (nestedIdeal (I m) (J m)).map (π m)
    let A' : ∀ m, Ideal (G' m) := fun m => (initialIdeal (I m) (J m)).map (π' m)
    let leftMap := fun m => exists_reesQuotient (π m) (sur m) (tInv (I m)) (ker m)
      (nestedIdeal (I m) (J m))
    let rightMap := fun m => exists_reesQuotient (π' m) (sur' m) (tInv (J m)) (ker' m)
      (initialIdeal (I m) (J m))
    let sw := fun m => exists_nestedSwap (I m) (J m) (le m)
    let φ : ∀ m, B m ⟶ CommRingCat.of (A m).extendedReesAlgebra :=
      fun m => CommRingCat.ofHom (leftMap m).choose
    let ψ : ∀ m, B m ⟶ CommRingCat.of (A' m).extendedReesAlgebra :=
      fun m => CommRingCat.ofHom ((rightMap m).choose.comp (sw m).choose.toRingHom)
    let diagram := fun {W V : StackOver (Spec (.of K₀))} {w : StackOver.Hom W V}
      (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
      {A : Type} [CommRing A] (K : Ideal A) {U : Scheme.{0}}
      (a : StackInGroupoids.Hom D.zero.toStack N.X)
      (b : StackInGroupoids.Hom (schemeStack U) N.X)
      (i : Spec (.of K.AssociatedGraded) ⟶ U) =>
      ∃ (R : CommRingCat.{0}) (J : Ideal R) (f : R →+* A)
        (_ : Function.Surjective f) (_ : J.map f = K) (h : J ≤ K.comap f),
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K₀))))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec (.of K₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Spec (.of J.AssociatedGraded) ⟶ U)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap c) a b),
          ι ≫ c = i
    ∀ (k : ∀ m, Spec (B m) ⟶ Spec (.of K₀)) [∀ m, LocallyOfFiniteType (k m)]
      (t : ∀ m, T m ⟶ V m) [∀ m, AlgebraicGeometry.IsClosedImmersion (t m)]
      (Z : StackPoints N.X → Prop)
      (_ : ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x)))
      (_ : ∀ m (i : Spec (.of (A m).AssociatedGraded) ⟶ T m),
        i ≫ l m = Spec.map (CommRingCat.ofHom (toAssociatedGraded (A m)).toRingHom) ≫ Spec.map (φ m) →
        diagram D₁ CE (A m) embed.left ((schemeStackMap (q m)).vcomp (τ m)) (i ≫ t m))
      (_ : ∀ m (j : Spec (.of (A' m).AssociatedGraded) ⟶ T m),
        j ≫ l m = Spec.map (CommRingCat.ofHom (toAssociatedGraded (A' m)).toRingHom) ≫ Spec.map (ψ m) →
        diagram D₂ CE' (A' m) z.left ((schemeStackMap (q m)).vcomp (τ m)) (j ≫ t m)),
    let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
      ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
      ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S)
        (f : R m ⟶ S) (g : R n ⟶ S),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
        (I m).map f.hom = I' ∧ (J m).map f.hom = J' ∧
        (I n).map g.hom = I' ∧ (J n).map g.hom = J' ∧
        let P := CommRingCat.of (nestedIdeal I' J').extendedReesAlgebra
        let lifts := fun m (f : R m ⟶ S) (F : B m ⟶ P) =>
          F (u m) = tInv (nestedIdeal I' J') ∧
          F (v m) = algebraMap I'.extendedReesAlgebra P (tInv I') ∧
          ∀ x : R m, F (algebraMap (I m).extendedReesAlgebra (B m)
            (algebraMap (R m) (I m).extendedReesAlgebra x)) =
            algebraMap I'.extendedReesAlgebra P (algebraMap S I'.extendedReesAlgebra (f x))
        ∀ (F : B m ⟶ P) (G : B n ⟶ P), lifts m f F → lifts n g G →
        ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
          c ≫ Spec.map F = r ≫ a ≫ l m ∧ c ≫ Spec.map G = r ≫ b ≫ l n) →
    let C := D₁.zero.toStackOver D₁.total
    let A₀ := F.inverseImage (D₁.zero.inclusionOver D₁.total).left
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
          (aK : A ⟶ Spec (.of K₀)) (_ : LocallyOfFiniteType aK)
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
          (aK : A ⟶ Spec (.of K₀)) (_ : LocallyOfFiniteType aK)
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
              (_ : X.Over (Spec (.of K₀))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K₀)))
              (_ : Z.Over (Spec (.of K₀))) (_ : LocallyOfFiniteType (Z ↘ Spec (.of K₀)))
              (_ : Y.Over (Spec (.of K₀))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K₀)))
              (i : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion i)
              (p : Z ⟶ Y) (_ : p.IsOver (Spec (.of K₀))) (_ : IsFinite p)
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
  intro B u v L T l A A' leftMap rightMap sw φ ψ diagram k ft t ct Z sat left right obj overlap C A₀
  have hφ : ∀ m, Function.Surjective (φ m).hom := fun m => (leftMap m).choose_spec.2.1
  have hψ : ∀ m, Function.Surjective (ψ m).hom :=
    fun m => (rightMap m).choose_spec.2.1.comp (sw m).choose.surjective
  have hφv : ∀ m, φ m (v m) = 0 := fun m => (leftMap m).choose_spec.2.2.1
  have hφu : ∀ m, φ m (u m) = tInv (A m) := fun m => (leftMap m).choose_spec.2.2.2.1
  have hψu : ∀ m, ψ m (u m) = 0 := fun m =>
    (congrArg (rightMap m).choose (sw m).choose_spec.2.2).trans
      (rightMap m).choose_spec.2.2.1
  have hψv : ∀ m, ψ m (v m) = tInv (A' m) := fun m =>
    (congrArg (rightMap m).choose (sw m).choose_spec.2.1).trans
      (rightMap m).choose_spec.2.2.2.1
  have tψ : ∀ m (f : B m), ψ m f = 0 → ∃ n : ℕ, v m ^ n * f ∈ Ideal.span {u m} := by
    intro m f hf
    let e := (sw m).choose
    obtain ⟨n, hn⟩ := (rightMap m).choose_spec.2.2.2.2 (e f) hf
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨e.symm g, e.injective ?_⟩⟩
    have eu : e (u m) = _ := (sw m).choose_spec.2.2
    have ev : e (v m) = _ := (sw m).choose_spec.2.1
    rw [map_mul, map_mul, map_pow, e.apply_symm_apply, eu, ev]
    exact hg
  have ne {S : Type} [CommRing S] [Nontrivial S] (P : Ideal S) : tInv P ≠ 0 := by
    intro he
    have hh := congrArg Subtype.val he
    rw [coe_tInv] at hh
    exact (LaurentPolynomial.isUnit_T (-1 : ℤ)).ne_zero hh
  have hu : ∀ m, u m ≠ 0 := fun m => ne _
  have hv : ∀ m, v m ≠ 0 := by
    intro m he
    have h := (sw m).choose_spec.2.1
    exact ne _ (h.symm.trans ((congrArg (sw m).choose he).trans (map_zero _)))
  have noeth : ∀ m, IsNoetherianRing (B m) :=
    fun m => isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (k m))
  have ds := fun m => coneSpecialization_commonLift (B m) (u m) (v m) (A m) (φ m)
    (hφ m) (.inl ⟨hφu m, hφv m⟩)
  have es := fun m => coneSpecialization_commonLift (B m) (u m) (v m) (A' m) (ψ m)
    (hψ m) (.inr ⟨hψu m, hψv m⟩)
  have cl : ∀ m, AlgebraicGeometry.IsClosedImmersion (l m) := fun m => (ds m).1
  choose i ci hi using fun m => (ds m).2.2
  choose j cj hj using fun m => (es m).2.2
  refine coneSpecialization_markedCharts C N hC hN embed hcl hpr A₀ B₀ d hd U V τ het cover q
    B u v k T hu hv G G'
    A A' φ ψ hφ hψ hφv hψu hφu hψv (fun m => (leftMap m).choose_spec.2.2.2.2) tψ
    l (fun m => (ds m).2.1) i j hi hj t Z sat ?_ ?_ ?_ ?_
  · intro m
    exact coneSpecialization_nestedHeight N hN (τ m) (het m) (q m) (r m) (I m) (J m)
      d.toNat (hR m) (t m) (k m) (l m)
  · intro m
    exact coneSpecialization_readAxis D₁ F h₁ fF CE eF (A m) embed.left
      ((schemeStackMap (q m)).vcomp (τ m)) (i m ≫ t m) (left m (i m) (hi m))
  · intro m
    obtain ⟨a, ha⟩ := coneSpecialization_readAxis D₂ H h₂ fH CE' eH (A' m) z.left
      ((schemeStackMap (q m)).vcomp (τ m)) (j m ≫ t m) (right m (j m) (hj m))
    exact coneSpecialization_imageChart z hz _ B₀ eB himage ha
  · intro L' _ m n a b he
    obtain ⟨S, hS, I', J', f, g, hf, hg, fi, fj, gi, gj, lift⟩ := overlap L' m n a b he
    obtain ⟨F', hF', fu, fv, fc⟩ := coneSpecialization_nestedSmooth f hf (I m) (J m) I' J' fi fj
    obtain ⟨G', hG', gu, gv, gc⟩ := coneSpecialization_nestedSmooth g hg (I n) (J n) I' J' gi gj
    exact ⟨_, inferInstance, Spec.map F' ≫ k m, inferInstance, F', G', hF', hG',
      fu.trans gu.symm, fv.trans gv.symm, lift F' G' ⟨fu, fv, fc⟩ ⟨gu, gv, gc⟩⟩
end HodgeAtoms.Stack
