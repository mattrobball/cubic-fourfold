module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_form
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_algebra
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

/-- A form in quotient coordinates gives a semilinear form over the centre. -/
theorem regularSpecialization_formCoordinates {P Q R S D L : Type}
    [CommRing P] [CommRing Q] [CommRing R] [CommRing S]
    [AddCommGroup D] [Module R D] [AddCommGroup L] [Module Q L]
    [Algebra R S] (i : P →+* Q) (h : Function.Surjective i)
    (k : P →+* R) (p : Q →+* S) (hp : ∀ r, algebraMap R S (k r) = p (i r))
    (l : L →+ D) (hl : ∀ r x, l (i r • x) = k r • l x) (t : D →ₗ[R] S) :
    ∃ w : L →ₛₗ[p] S, ∀ x, w x = t (l x) := by
  refine ⟨{ toFun := fun x => t (l x)
            map_add' := fun x y => by rw [map_add, map_add]
            map_smul' := ?_ }, fun _ => rfl⟩
  intro s x
  obtain ⟨r, rfl⟩ := h s
  rw [hl, map_smul, Algebra.smul_def, hp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strict comparison in affine chart coordinates embeds the stabilized
normal cone. Its test for membership uses the original scheme cone, and
does not depend on the extra tangent coordinate. -/
theorem regularSpecialization_chartEmbedding
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (diff : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj diff) :
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let M : c.U.Modules := V.obj
    ∃ e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤),
      (∀ (r : P) (x : I.Cotangent), let s : Γ(c.U, ⊤) := c.i.appTop r
        e (r • x) = s • e x) ∧
      (∀ x : I, e (I.toCotangent x) =
        Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))) ∧
      ∀ {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
        [Module R A] [Module R B] [Module R D] [Module.Projective R D]
        (l : Γ(M, ⊤) →+ D)
        (_ : ∀ (r : P) (x : Γ(M, ⊤)), let s : Γ(c.U, ⊤) := c.i.appTop r
          l (s • x) = Ideal.Quotient.mk I r • l x)
        (δ : A →ₗ[R] B) (d : I.Cotangent →ₗ[R] D)
        (u : A →ₗ[R] I.Cotangent) (v : B →ₗ[R] D)
        (_ : ∀ y, d y = l (Scheme.Modules.Hom.app diff ⊤ (e y)))
        (_ : ∀ x, v (δ x) = d (u x))
        (_ : ∀ y, d y = 0 → ∃ x, δ x = 0 ∧ u x = y)
        (_ : ∀ b, v b ∈ LinearMap.range d → b ∈ LinearMap.range δ)
        (_ : ∀ y, ∃ b, v b - y ∈ LinearMap.range d),
      let f := δ.prod u
      ∃ (σ : D →ₗ[R] B × I.Cotangent)
        (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
        (v.coprod (-d)).comp σ = LinearMap.id ∧ Function.Surjective (f.coprod σ) ∧ Function.Surjective F ∧
        (∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
          SymmetricAlgebra.ι R B (f.coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
          (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I (f.coprod σ x).2) ∧
        ∀ (T : Over c.U) [Algebra R Γ(T.left, ⊤)]
          (_ : ∀ r : P, algebraMap R Γ(T.left, ⊤) (Ideal.Quotient.mk I r) = (T.hom ≫ c.i).appTop r)
          (m : A →ₗ[R] Γ(T.left, ⊤)) (q : D →ₗ[R] Γ(T.left, ⊤)),
          (∃ (z : T ⟶ Over.mk c.i.normalConeToBase) (b : B →ₗ[R] Γ(T.left, ⊤)),
            ∀ x, b (δ x) + normalConeSectionValue c.i T z (e (u x)) = m x) ↔
          ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(T.left, ⊤),
            h.comp F = SymmetricAlgebra.lift (m.coprod q) := by
  intro P I R M
  obtain ⟨e, her, he⟩ := regularSpecialization_conormalSections c.i
  refine ⟨e, her, he, ?_⟩
  intro A B D _ _ _ _ _ _ _ l hl δ d u v hdl comm ker inj surj f
  obtain ⟨σ, hs, hep⟩ := exists_stabilizedConormalComparison δ d u v comm ker inj surj
  obtain ⟨F, hF, heq⟩ := exists_stabilizedConeAlgebra I (f.coprod σ) hep
  refine ⟨σ, F, hs, hep, hF, heq, ?_⟩
  intro T _ hT m q
  have H := regularSpecialization_gradedCotangent c.i T e he hT
  have hz : ∀ x, v.coprod (-d) (f x) = 0 := by
    intro x
    change v (δ x) + -d (u x) = 0
    rw [comm, add_neg_cancel]
  refine Iff.trans ?_ (stabilizedCone_lift (R := R) (L := I.AssociatedGraded) (N := I.Cotangent)
    (M := Γ(T.left, ⊤)) (A := A) (B := B) (D := D) (Ideal.AssociatedGraded.ofCotangent I)
    f σ hep F heq m q)
  refine Iff.trans ?_ (stabilizedConePoint_iff I f (v.coprod (-d)) σ hz hs hep ?_ m q)
  · constructor
    · rintro ⟨z, b, hb⟩
      obtain ⟨ν, hν⟩ := (H (fun y => normalConeSectionValue c.i T z (e y))).mp ⟨z, fun _ => rfl⟩
      exact ⟨ν, b, fun x => (congrArg (b (δ x) + ·) (hν (u x))).trans (hb x)⟩
    · rintro ⟨ν, b, hb⟩
      obtain ⟨z, hz⟩ := (H (fun y => ν (Ideal.AssociatedGraded.ofCotangent I y))).mpr ⟨ν, fun _ => rfl⟩
      exact ⟨z, b, fun x => (congrArg (b (δ x) + ·) (hz (u x))).trans (hb x)⟩
  · intro ν t
    obtain ⟨w, hw⟩ := regularSpecialization_formCoordinates
      (L := Γ(M, ⊤)) (Q := Γ(c.U, ⊤)) (R := R) (S := Γ(T.left, ⊤))
      c.i.appTop.hom (c.i.app_surjective ⊤ (isAffineOpen_top c.P))
      (Ideal.Quotient.mk I) T.hom.appTop.hom hT l hl (-t)
    obtain ⟨ν', hν'⟩ := regularSpecialization_stableCoordinates hS a c hI V diff hd T I e H ν w
    refine ⟨ν', fun y => (hν' y).trans ?_⟩
    rw [hw]
    simp only [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.neg_apply, hdl, map_neg]
    rfl

end HodgeAtoms.Stack
