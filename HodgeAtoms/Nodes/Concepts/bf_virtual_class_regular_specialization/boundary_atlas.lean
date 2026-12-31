module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_divisor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.orders_back
import HodgeAtoms.Nodes.«def».chow.stack_function_field.api
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order Opposite
open _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A finite weighted sum of invariant component divisors on one étale atlas
gives compatible local functions and the required coefficient comparison. -/
theorem regularSpecialization_boundaryOfAtlas {K : Type} [Field K]
    (N : StackOver (Spec (.of K))) (hN : IsSeparatedDMFiniteType N)
    (d : ℤ) (z : rationalCycleGroupDMStack N hN.1 hN.2.1 hN.2.2 d)
    {U : Scheme.{0}} [hU : IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) N.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X)
    (hξ : ∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
      (m : ℤ) = d + 1) (D : Fin n → U → ℤ)
    (hD : ∀ l, let ξ := ξ l
      let E := {x : U | StackPoints.ofScheme t x = ξ}
      let obj := fun {T : Scheme.{0}} (g : T ⟶ U) => (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩)
      ∃ s : ∀ x : E, (U.residueField x.val)ˣ,
        let w := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
        (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
          (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
          Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
          i.appTop (w x) = j.appTop (w y)) ∧
        let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
        let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
        letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
        letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
        ∃ r : ∀ y : genericPoints V, (cycleComponent V y.val).functionFieldˣ,
          (∀ y : genericPoints V, let C := cycleComponent V y.val
            ∃ (x : E) (j : Spec C.functionField ⟶ Spec (U.residueField x.val)),
              i y.val = x.val ∧ j ≫ U.fromSpecResidueField x.val =
                C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y.val ≫ i ∧
              (Scheme.ΓSpecIso C.functionField).hom (j.appTop (w x)) = (r y).val) ∧
          (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
            AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
              (AlgebraicCycle.div (r y)) (i z)) ∧
          (∀ x : U, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1))
    (hc : ∀ η : StackPoints N.X, (∃ m : ℕ,
      @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
      ∃ x : U, StackPoints.ofScheme t x = η ∧
        rationalCyclePointCoefficient η ((rationalCycleBasisComparison N hN d).choose z) =
          ∑ l, w l * (D l x : ℚ)) :
    ∃ (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
      (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
        (m : ℤ) = d + 1) ∧
      let A := fun l => {a : (T : Scheme.{0}) × N.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ l}
      ∃ (U : ∀ l, A l → Scheme.{0}) (p : ∀ l (a : A l), U l a ⟶ a.1.1)
        (v : ∀ l (a : A l), Γ(U l a, ⊤)ˣ),
        (∀ l a, Etale (p l a)) ∧ (∀ l a, Surjective (p l a)) ∧
        (∀ l (a b : A l) (g : b.1.1 ⟶ a.1.1),
          Nonempty (b.1.2 ≅ (N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
          ∀ (Z : Scheme.{0}) (i : Z ⟶ U l b) (j : Z ⟶ U l a),
          i ≫ p l b ≫ g = j ≫ p l a →
          Units.map i.appTop.hom.toMonoidHom (v l b) =
            Units.map j.appTop.hom.toMonoidHom (v l a)) ∧
        ∀ f : ∀ l, (functionField N.X (ξ l))ˣ,
          (∀ l (a : A l), (p l a).appTop ((f l).val.1 a) = (v l a).val) →
          ∀ η : StackPoints N.X, (∃ m : ℕ,
            @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
          ∃ (T : Scheme.{0}) (hT : IsLocallyNoetherian T),
            letI := hT
            ∃ (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
              IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η ∧
              rationalCyclePointCoefficient η
                ((rationalCycleBasisComparison N hN d).choose z) =
                ∑ l, w l * (ordAtlas u x (f l).val : ℚ) := by
  classical
  have branch (l : Fin n) : ∃ f : (functionField N.X (ξ l))ˣ,
      ∀ x : U, ordAtlas t x f.val = D l x := by
    obtain ⟨s, hs, r, hr, hd, ho⟩ := hD l
    obtain ⟨f, hf⟩ := regularSpecialization_atlasDivisor N hN (ξ l) t ht hts s hs r hr
    refine ⟨f, fun x => ?_⟩
    by_cases h : ∃ z : reducedClosedSubscheme (ordAtlasSupport (ξ l) t),
        reducedClosedSubschemeι (ordAtlasSupport (ξ l) t) z = x ∧ coheight z = 1
    · obtain ⟨y, rfl, hy⟩ := h
      exact (hf y hy).trans (hd y hy).symm
    · exact (ordAtlas_eq_zero_of_not_exists_lift t x f.val h).trans
        (not_ne_iff.mp (mt (ho x) h)).symm
  choose g hg using branch
  refine ⟨n, w, ξ, hξ, ?_⟩
  intro A
  let v (l : Fin n) (a : A l) : Γ(a.1.1, ⊤)ˣ :=
    ⟨(g l).val.1 a, ((g l)⁻¹).val.1 a,
      congrArg (fun r : functionField N.X (ξ l) => r.1 a) (g l).mul_inv,
      congrArg (fun r : functionField N.X (ξ l) => r.1 a) (g l).inv_mul⟩
  refine ⟨fun _ a => a.1.1, fun _ a => 𝟙 a.1.1, v, fun _ _ => inferInstance,
    fun _ _ => inferInstance, ?_, ?_⟩
  · intro l a b r hr Z i j hij
    rw [Category.id_comp, Category.comp_id] at hij
    apply Units.ext
    change i.appTop ((g l).val.1 b) = j.appTop ((g l).val.1 a)
    rw [(mem_functionField_iff _ _ _).mp (g l).val.2 a b r hr, ← hij,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  · intro f hf η hη
    have hfg : f = g := by
      funext l
      apply Units.ext
      apply Subtype.ext
      funext a
      simpa only [Scheme.Hom.id_appTop, CommRingCat.id_apply] using hf l a
    obtain ⟨x, hx, eq⟩ := hc η hη
    subst f
    refine ⟨U, hU, t, x, ht, hx, ?_⟩
    simpa only [hg] using eq

end HodgeAtoms.Stack
