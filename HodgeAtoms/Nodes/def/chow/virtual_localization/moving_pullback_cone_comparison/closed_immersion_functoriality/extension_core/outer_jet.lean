module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chosen_jet
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.span_images

public section
open CategoryTheory HomologicalComplex
open Stacks.ComplexShape (upIntRelNegOneZero)
namespace HodgeAtoms.Stack

/-- Correct a prescribed ambient comparison by its differential and keep
both evaluations on the resulting transition frame modulo the product ideal. -/
theorem coneSpecialization_outerJet {k A R K σ τ : Type} [Field k] [CommRing A] [CommRing R]
    [Field K] [Algebra k R] [Algebra k A] [Algebra.Smooth k R]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R) (uv : U ≤ V)
    (α : σ → A) (γ : τ → R) (ha : I = Ideal.span (Set.range α))
    (gen : U = Ideal.span (Set.range γ))
    (g : R →ₐ[k] A)
    (hv : V.map ((Ideal.Quotient.mk I).comp g.toRingHom) = J.map (Ideal.Quotient.mk I))
    {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (F : C ⥤ B) [F.Additive] (Λ : DerivedCategory C ⥤ DerivedCategory B)
    (θ : DerivedCategory.Q ⋙ Λ ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {E H : C} (d₀ : E ⟶ H) [IsIso (θ.app (double d₀ upIntRelNegOneZero))]
    {M : B} {χ : Λ.obj (DerivedCategory.Q.obj (double d₀ upIntRelNegOneZero)) ⟶
      (DerivedCategory.singleFunctor B (-1)).obj M} {m : F.obj E ⟶ M}
    (hp : RepresentsInDegree F Λ θ (-1) (double d₀ upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d₀ upIntRelNegOneZero).hom ≫ m))
    (G : B ⥤ ModuleCat.{1} (A ⧸ I)) [G.Additive]
    (e : G.obj M →ₗ[A ⧸ I] I.Cotangent) (s : τ → G.obj (F.obj E))
    (ω : KaehlerDifferential k R →ₛₗ[(Ideal.Quotient.mk I).comp g.toRingHom] G.obj (F.obj H))
    (hd : ∀ i, ω (KaehlerDifferential.D k R (γ i)) = (G.map (F.map d₀)) (s i))
    (t : σ → G.obj (F.obj E))
    (ht : Submodule.span (A ⧸ I) (Set.range t) = ⊤)
    (hs : Submodule.span (A ⧸ I) (Set.range s) = ⊤)
    (hm : ∀ i, I.cotangentToQuotientSquare (e (G.map m (t i))) = Ideal.Quotient.mk (I ^ 2) (α i))
    (q : F.obj E ⟶ M)
    (hq : RepresentsInDegree F Λ θ (-1) (double d₀ upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d₀ upIntRelNegOneZero).hom ≫ q))
    (eq : ∀ i, I.cotangentToQuotientSquare (e (G.map q (s i))) = Ideal.Quotient.mk (I ^ 2) (g (γ i)))
    (y : A →+* K) (hy : I ≤ RingHom.ker y)
    (v : G.obj (F.obj E) →ₛₗ[Ideal.Quotient.lift I y hy] K)
    (x₁ : σ → K) (x₂ : τ → K) (vt : ∀ i, v (t i) = x₁ i) (vs : ∀ i, v (s i) = x₂ i) :
    ∃ u : R →ₐ[k] A ⧸ I ^ 2,
      (∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (u x) =
        Ideal.Quotient.mk I (g x)) ∧
      U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)) ∧
      V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)) ∧
    ∃ (D : Type 1) (_ : AddCommGroup D) (_ : Module A D)
      (l : D →ₛₗ[Ideal.Quotient.mk (J * I)] (A ⧸ (J * I))) (w : D →ₛₗ[y] K)
      (e₁ : σ → D) (e₂ : τ → D),
      Submodule.span A (Set.range e₁) = ⊤ ∧
      (∀ i, l (e₁ i) = Ideal.Quotient.mk _ (α i)) ∧ (∀ i, w (e₁ i) = x₁ i) ∧
      (∀ i, l (e₂ i) = Ideal.Quotient.factor
        (show I ^ 2 ≤ J * I by rw [pow_two]; exact Ideal.mul_mono le le_rfl) (u (γ i))) ∧
      (∀ i, w (e₂ i) = x₂ i) := by
  let ρ := (Ideal.Quotient.mkₐ k I).comp g
  let f := (Ideal.Quotient.mkₐ k (I ^ 2)).comp g
  let L := e.comp (G.map m).hom
  have span := coneSpecialization_spanImages I L _ ha t hm s hs
  obtain ⟨u, hu, gu, iu, ju⟩ :=
    coneSpecialization_chosenJet I J le U V uv γ gen ρ hv F Λ θ d₀ hp G e s ω hd span f rfl q hq eq
  refine ⟨u, fun z => DFunLike.congr_fun hu z, iu, ju, ?_⟩
  · let N := G.obj (F.obj E)
    let _ : Module A N := Module.compHom N (Ideal.Quotient.mk I)
    let h : I ^ 2 ≤ J * I := by rw [pow_two]; exact Ideal.mul_mono le le_rfl
    let z : N →ₛₗ[Ideal.Quotient.mk (J * I)] A ⧸ (J * I) :=
      { toFun := fun x => Ideal.Quotient.factor h (I.cotangentToQuotientSquare (L x))
        map_add' := by intros; simp only [map_add]
        map_smul' := by
          intro a x
          change Ideal.Quotient.factor h (I.cotangentToQuotientSquare (L (Ideal.Quotient.mk I a • x))) = _
          rw [map_smul]
          change Ideal.Quotient.factor h (I.cotangentToQuotientSquare (a • L x)) = _
          rw [map_smul, Algebra.smul_def, map_mul]
          rfl }
    let v' : N →ₛₗ[y] K :=
      { toFun := v
        map_add' := map_add v
        map_smul' := fun a x => v.map_smulₛₗ (Ideal.Quotient.mk I a) x }
    refine ⟨N, inferInstance, inferInstance, z, v', t, s, ?_, ?_, vt, ?_, vs⟩
    · apply top_unique
      intro x hx₀
      clear hx₀
      have hx : x ∈ Submodule.span (A ⧸ I) (Set.range t) := ht.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem _ h => exact Submodule.subset_span h
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h k => exact Submodule.add_mem _ h k
      | smul a x _ h =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact Submodule.smul_mem _ b h
    · intro i
      exact congrArg (Ideal.Quotient.factor h) (hm i)
    · intro i
      exact congrArg (Ideal.Quotient.factor h) (gu i).symm

end HodgeAtoms.Stack
