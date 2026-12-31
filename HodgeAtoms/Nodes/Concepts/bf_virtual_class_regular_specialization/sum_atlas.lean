module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.total_coefficient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.sigma_finite
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.sigma_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.sigma_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.sigma_sum

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry IntegralSubstack HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical Pseudofunctor.StrongTrans

/-- Compatible finite sets of residue units on a finite covering family
give stack orders whose sum on each summand is its principal cycle sum. -/
theorem regularSpecialization_sumAtlas {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X) (d : ℤ)
    {I : Type} [Fintype I] (U : I → Scheme.{0}) [∀ i, IsNoetherian (U i)]
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X.X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (cover : ∀ x : StackPoints X.X, ∃ (i : I) (z : U i), StackPoints.ofScheme (t i) z = x)
    (S : ∀ i, Finset (U i))
    (sat : ∀ i (z : S i) j (y : U j),
      StackPoints.ofScheme (t i) z.val = StackPoints.ofScheme (t j) y → y ∈ S j)
    (ha : ∀ i (z : S i), ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme (t i) z.val) = m ∧ (m : ℤ) = d + 1)
    (s : ∀ i (z : S i), ((U i).residueField z.val)ˣ) :
    let obj₀ := fun i {T : Scheme.{0}} (g : T ⟶ U i) => ((t i).app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U i)) from ⟨⟨g⟩⟩)
    let w := fun i (x : S i) => (Scheme.ΓSpecIso ((U i).residueField x.val)).inv (s i x).val
    (∀ (L : Type) [Field L] i j (x : S i) (y : S j)
      (a : Spec (.of L) ⟶ Spec ((U i).residueField x.val))
      (b : Spec (.of L) ⟶ Spec ((U j).residueField y.val)),
      Nonempty (obj₀ i (a ≫ (U i).fromSpecResidueField x.val) ≅
        obj₀ j (b ≫ (U j).fromSpecResidueField y.val)) → a.appTop (w i x) = b.appTop (w j y)) →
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
        ∀ i (x : U i),
          letI : ∀ y : U i, IsLocallyNoetherian (cycleComponent (U i) y) :=
            fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (U i) y)
          (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
            (StackPoints.ofScheme (t i) x) = m ∧ (m : ℤ) = d) →
          ∑ l, D l (Sigma.ι U i x) =
            ∑ z : S i, AlgebraicCycle.map (cycleComponentι (U i) z.val) height height
              (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom
                (s i z))) x := by
  intro obj₀ w hs H
  obtain ⟨hn, p, he, hp, hc, hm⟩ := regularSpecialization_sigmaAtlas U hX.1.isAlgebraicStack t ht cover
  obtain ⟨A, fin, u, e, hv, hu⟩ := regularSpecialization_sigmaFinite U S s
  have sat' : ∀ x ∈ A, ∀ y, StackPoints.ofScheme p x = StackPoints.ofScheme p y → y ∈ A := by
    intro x hx y h
    obtain ⟨⟨i,z⟩, hz⟩ := e.surjective ⟨x,hx⟩
    have hx' : x = Sigma.ι U i z.val := (congrArg Subtype.val hz).symm.trans (hv i z)
    obtain ⟨j,y,rfl⟩ := sigmaι_jointly_surjective U y
    rw [hx', hm, hm] at h
    let v : S j := ⟨y, sat i z j y h⟩
    exact (hv j v) ▸ (e ⟨j,v⟩).property
  have ha' : ∀ z : A, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme p z.val) = m ∧ (m : ℤ) = d + 1 := by
    intro z
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective z
    rw [hv, hm]
    exact ha i x
  have hd := regularSpecialization_sigmaDescent U X.X t (Sigma.ι U) p hc S s hs A u e hv hu
  obtain ⟨n, ξ, hξ, D, hD, sum⟩ :=
    regularSpecialization_totalCoefficient X hX p he hp d A sat' ha' u hd
  refine ⟨hn, p, he, hp, hm, n, ξ, hξ, D, hD, ?_⟩
  intro i x hx
  have disj : ∀ i j, i ≠ j → Disjoint (Set.range (Sigma.ι U i)) (Set.range (Sigma.ι U j)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,rfl⟩ h
    exact hab ((sigmaι_apply_mem_range_sigmaι_iff v).mp h)
  exact (sum (Sigma.ι U i x) (by rw [hm]; exact hx)).trans
    (regularSpecialization_sigmaSum U (Sigma.ι U) disj S s A u e hv hu i x)

end HodgeAtoms.Stack
