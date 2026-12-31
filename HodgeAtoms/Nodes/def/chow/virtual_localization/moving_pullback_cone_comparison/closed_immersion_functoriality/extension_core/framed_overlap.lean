module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.assemble_overlap
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chosen_jet
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.span_images

public section
open CategoryTheory AlgebraicGeometry HomologicalComplex
open Stacks.ComplexShape (upIntRelNegOneZero)
namespace HodgeAtoms.Stack

/-- A common comparison of two conormal representatives with compatible frame evaluations
gives an integral smooth overlap. The ambient comparison need only induce the second
representative, since its first order part can be corrected through the differential. -/
theorem coneSpecialization_framedOverlap {k A L : Type} [Field k] [CommRing A] [Field L]
    {P R : CommRingCat.{0}} [Algebra k R] [Algebra k A] [Algebra.Smooth k R] [IsNoetherianRing A]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k R)))]
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (I₀ J₀ : Ideal P) (U V : Ideal R)
    {σ δ τ ε : Type} [Fintype σ] [Fintype δ]
    (α : σ → P) (β : δ → P) (γ : τ → R) (η : ε → R)
    (a : Spec (.of L) ⟶ Spec (.of (MvPolynomial (σ ⊕ δ) (P ⧸ J₀))))
    (b : Spec (.of L) ⟶ Spec (.of (MvPolynomial (τ ⊕ ε) (R ⧸ V))))
    (p : P →+* A) [Etale (Spec.map (CommRingCat.ofHom p))]
    (I J : Ideal A) (le : I ≤ J) (ei : I₀.map p = I) (ej : J₀.map p = J)
    (ha : I₀ = Ideal.span (Set.range α)) (uv : U ≤ V)
    (gen : U = Ideal.span (Set.range γ))
    (c : R ⧸ U →+* A ⧸ I) [Etale (Spec.map (CommRingCat.ofHom c))]
    (ρ : R →ₐ[k] A ⧸ I) (hc : ∀ z, ρ z = c (Ideal.Quotient.mk U z))
    (hv : V.map ρ.toRingHom = J.map (Ideal.Quotient.mk I))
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
    (ω : KaehlerDifferential k R →ₛₗ[ρ.toRingHom] G.obj (F.obj H))
    (hd : ∀ i, ω (KaehlerDifferential.D k R (γ i)) = (G.map (F.map d₀)) (s i))
    (t : σ → G.obj (F.obj E))
    (ht : Submodule.span (A ⧸ I) (Set.range t) = ⊤)
    (hs : Submodule.span (A ⧸ I) (Set.range s) = ⊤)
    (hm : ∀ i, I.cotangentToQuotientSquare (e (G.map m (t i))) = Ideal.Quotient.mk (I ^ 2) (p (α i)))
    (f : R →ₐ[k] A ⧸ I ^ 2)
    (hf : (Ideal.Quotient.factorₐ k (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))).comp f = ρ)
    (q : F.obj E ⟶ M)
    (hq : RepresentsInDegree F Λ θ (-1) (double d₀ upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d₀ upIntRelNegOneZero).hom ≫ q))
    (eq : ∀ i, I.cotangentToQuotientSquare (e (G.map q (s i))) = f (γ i))
    {K : Type} [Field K] (r : Spec (.of K) ⟶ Spec (.of L)) (y : A →+* K) (hy : I ≤ RingHom.ker y) :
    let X := (Spec.preimage (r ≫ a)).hom
    let Y := (Spec.preimage (r ≫ b)).hom
    (∀ z : P, X (MvPolynomial.C (Ideal.Quotient.mk J₀ z)) = y (p z)) →
    (∀ z : R, Y (MvPolynomial.C (Ideal.Quotient.mk V z)) =
      Ideal.Quotient.lift I y hy (c (Ideal.Quotient.mk U z))) →
    (∃ v : G.obj (F.obj E) →ₛₗ[Ideal.Quotient.lift I y hy] K,
      (∀ i, v (t i) = X (MvPolynomial.X (.inl i))) ∧
      (∀ j, v (s j) = Y (MvPolynomial.X (.inl j)))) →
    (∃ (D : Type 1) (_ : AddCommGroup D) (_ : Module A D)
      (l : D →ₛₗ[Ideal.Quotient.mk (I ⊔ J ^ 2)] (A ⧸ (I ⊔ J ^ 2))) (w : D →ₛₗ[y] K)
      (b₁ : δ → D) (b₂ : ε → D),
      Submodule.span A (Set.range b₁) = ⊤ ∧
      (∀ i, l (b₁ i) = Ideal.Quotient.mk _ (p (β i))) ∧ (∀ i, w (b₁ i) = X (MvPolynomial.X (.inr i))) ∧
      (∀ j, l (b₂ j) = Ideal.Quotient.factor (show I ≤ I ⊔ J ^ 2 from le_sup_left) (ρ (η j))) ∧
      (∀ j, w (b₂ j) = Y (MvPolynomial.X (.inr j)))) →
    ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S) (f : P ⟶ S) (g : R ⟶ S),
      Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
      I₀.map f.hom = I' ∧ J₀.map f.hom = J' ∧ U.map g.hom = I' ∧ V.map g.hom = J' ∧
      ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (y : S →+* L'),
        let X := (Spec.preimage (r ≫ a)).hom
        let Y := (Spec.preimage (r ≫ b)).hom
        (∀ z : P, X (MvPolynomial.C (Ideal.Quotient.mk J₀ z)) = y (f z)) ∧
        (∀ z : R, Y (MvPolynomial.C (Ideal.Quotient.mk V z)) = y (g z)) ∧
        (∀ j, ∃ h : σ → S, g (γ j) - ∑ i, h i * f (α i) ∈ J' * I' ∧
          Y (MvPolynomial.X (.inl j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inl i))) ∧
        (∀ j, ∃ h : δ → S, g (η j) - ∑ i, h i * f (β i) ∈ I' ⊔ J' ^ 2 ∧
          Y (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inr i))) := by
  intro X Y hx hy' hv₁ hv₂
  obtain ⟨v, vt, vs⟩ := hv₁
  obtain ⟨D, _, _, l, w, b₁, b₂, hb, el, ew, el', ew'⟩ := hv₂
  let L := e.comp (G.map m).hom
  have hI : I = Ideal.span (Set.range (p ∘ α)) := by
    rw [← ei, ha, Ideal.map_span, Set.range_comp]
  have span := coneSpecialization_spanImages I L _ hI t hm s hs
  obtain ⟨u, hu, gu, iu, ju⟩ :=
    coneSpecialization_chosenJet I J le U V uv γ gen ρ hv F Λ θ d₀ hp G e s ω hd span f hf q hq eq
  have red (z : R) : Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
      (u z) = ρ z := DFunLike.congr_fun hu z
  refine coneSpecialization_assembleOverlap d I₀ J₀ U V α β γ η a b p I J le ei ej u c
    (fun z => (red z).trans (hc z)) iu ju r y hy hx hy' ?_ ?_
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
  · refine ⟨D, inferInstance, inferInstance, l, w, b₁, b₂, hb, el, ew, ?_, ew'⟩
    intro j
    rw [el', ← red]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u (η j))
    rw [← hx]
    rfl

end HodgeAtoms.Stack
