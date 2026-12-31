module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.sum_atlas
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.family_units

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry IntegralSubstack HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical Pseudofunctor.StrongTrans

/-- An étale atlas with smooth geometrically integral auxiliary factors
reads the sum of the descended orders at generic lifts to those factors. -/
theorem regularSpecialization_smoothAtlasSum {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X) (d : ℤ)
    {I : Type} [Fintype I] (U : I → Scheme.{0}) [∀ i, IsNoetherian (U i)]
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X.X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (cover : ∀ x : StackPoints X.X, ∃ (i : I) (z : U i), StackPoints.ofScheme (t i) z = x)
    (V : I → Scheme.{0}) [∀ i, IsLocallyNoetherian (V i)]
    (q : ∀ i, V i ⟶ U i) [∀ i, Smooth (q i)] [∀ i, GeometricallyIntegral (q i)]
    (S : ∀ i, Finset (V i))
    (hz : ∀ i (z : S i), (q i).asFiber z.val ∈ genericPoints ((q i).fiber (q i z.val)))
    (s : ∀ i (z : S i), ((V i).residueField z.val)ˣ) :
    let obj := fun i {T : Scheme.{0}} (g : T ⟶ U i) => ((t i).app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U i)) from ⟨⟨g⟩⟩)
    let w := fun i (x : S i) => (Scheme.ΓSpecIso ((V i).residueField x.val)).inv (s i x).val
    (∀ (L : Type) [Field L] i j (x : S i) (y : S j)
      (a : Spec (.of L) ⟶ Spec ((V i).residueField x.val))
      (b : Spec (.of L) ⟶ Spec ((V j).residueField y.val)),
      Nonempty (obj i (a ≫ (V i).fromSpecResidueField x.val ≫ q i) ≅
        obj j (b ≫ (V j).fromSpecResidueField y.val ≫ q j)) → a.appTop (w i x) = b.appTop (w j y)) →
    let T := fun i => (S i).image (q i)
    (∀ i (z : T i) j (y : U j),
      StackPoints.ofScheme (t i) z.val = StackPoints.ofScheme (t j) y → y ∈ T j) →
    (∀ i (z : T i), ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme (t i) z.val) = m ∧ (m : ℤ) = d + 1) →
    let H : Scheme.{0} := ∐ U
    ∃ (_ : IsNoetherian H) (p : StackInGroupoids.Hom (schemeStack H) X.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      (∀ i (x : U i), StackPoints.ofScheme p (Sigma.ι U i x) = StackPoints.ofScheme (t i) x) ∧
    let obj := fun {T : Scheme.{0}} (g : T ⟶ H) => (p.app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ H)) from ⟨⟨g⟩⟩)
    ∃ (n : ℕ) (ξ : Fin n → StackPoints X.X),
      (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) (ξ l) = m ∧
        (m : ℤ) = d + 1) ∧
      ∃ (D : Fin n → H → ℤ),
        (∀ l, let ξ := ξ l
          let E := {x : H | StackPoints.ofScheme p x = ξ}
          ∃ u : ∀ x : E, (H.residueField x.val)ˣ,
            let v := fun x : E => (Scheme.ΓSpecIso (H.residueField x.val)).inv (u x).val
            (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (H.residueField x.val))
              (j : Spec (.of L) ⟶ Spec (H.residueField y.val)),
              Nonempty (obj (i ≫ H.fromSpecResidueField x.val) ≅ obj (j ≫ H.fromSpecResidueField y.val)) →
              i.appTop (v x) = j.appTop (v y)) ∧
            let V := reducedClosedSubscheme (ordAtlasSupport ξ p)
            let i : V ⟶ H := reducedClosedSubschemeι (ordAtlasSupport ξ p)
            letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
            letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
              fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
            (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
              let b := if h : StackPoints.ofScheme p (i y.val) = ξ then u ⟨i y.val,h⟩ else 1
              let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
                (i.residueFieldMap y.val).hom.toMonoidHom) b
              AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
                (AlgebraicCycle.div r) (i z)) ∧
            (∀ x : H, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1)) ∧
        ∀ i (x : V i), (q i).asFiber x ∈ genericPoints ((q i).fiber (q i x)) →
          letI : ∀ y : V i, IsLocallyNoetherian (cycleComponent (V i) y) :=
            fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (V i) y)
          (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
            (StackPoints.ofScheme (t i) (q i x)) = m ∧ (m : ℤ) = d) →
          ∑ l, D l (Sigma.ι U i (q i x)) =
            ∑ z : S i, AlgebraicCycle.map (cycleComponentι (V i) z.val) height height
              (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom
                (s i z))) x := by
  intro obj w hs T sat ha H
  obtain ⟨v, hv, hsum⟩ := regularSpecialization_familyUnits X.X U V t q S hz s hs
  obtain ⟨hn, p, he, hp, hm, n, ξ, hξ, D, hD, h⟩ :=
    regularSpecialization_sumAtlas X hX d U t ht cover T sat ha v hv
  refine ⟨hn, p, he, hp, hm, n, ξ, hξ, D, hD, ?_⟩
  intro i x hx hdim
  exact (h i (q i x) hdim).trans (hsum i x hx).symm

end HodgeAtoms.Stack
