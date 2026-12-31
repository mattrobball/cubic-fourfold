module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_tangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_functional
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_tangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameValues {X : StackInGroupoids.{0}}
    {L₀ L : StackFiniteLocallyFreeModule X} (δ : L₀.carrier ⟶ L.carrier)
    {w z : X.toSchPseudofunctor.CoGrothendieck}
    (t : w ⟶ z) [IsAffine w.base] [IsAffine z.base]
    {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B] [Module Γ(z.base, ⊤) D]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (f : L₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    {n : ℕ} (s : Fin n → L.carrier.val.obj (op z)) (x : Fin n → A)
    (hx : ∀ a, ∑ i, e (s i) a • x i = a)
    {P : Scheme.{0}} [IsAffine P] (i : z.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] :
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    let R := Γ(P, ⊤) ⧸ I
    ∀ (k : R ≃+* Γ(z.base, ⊤)) (j : I.Cotangent ≃+ Γ(i.conormal.obj, ⊤)),
      (∀ a, k (Ideal.Quotient.mk I a) = i.appTop a) →
      (∀ y : I, j (I.toCotangent y) =
          Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
            (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk y
              ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤,isAffineOpen_top P⟩).ge y.property)))) →
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (σ : D →ₗ[R] B × I.Cotangent)
        (g : B × I.Cotangent →ₗ[R] D),
        Function.Surjective ((d.prod u).coprod σ) →
        (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
        (∀ a, g (d a, u a) = 0) → g.comp σ = LinearMap.id →
        ∀ (d₁ : Γ(i.conormal.obj, ⊤) →ₗ[Γ(z.base, ⊤)] D) (v : Fin n → Γ(i.conormal.obj, ⊤)),
          (∀ y, g (0,y) = -d₁ (j y)) → (∀ a, v a = j (u (x a))) →
          ∀ (m : L.carrier.val.obj (op w)) (β : I.Cotangent →ₗ[R] Γ(w.base, ⊤)),
          (∃ b, δ.val.app (op w) b = -(∑ a, β (u (x a)) •
            (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s a))) - m) →
          let rep := fun c : Γ(i.conormal.obj, ⊤) →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤) =>
            ∃ b, δ.val.app (op w) b = -(∑ a, c (v a) •
              (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s a))) - m
          let cl := fun r : Γ(i.ker.sheaf, ⊤) =>
            Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
              (i.pullbackSections i.ker.sheaf ⊤ r)
          ∃ c, rep c ∧
            (∀ r, ∃ hr : (show Γ(P, ⊤) from i.ker.sheafι.app ⊤ r) ∈ I,
              c (cl r) = β (I.toCotangent ⟨_,hr⟩)) ∧
            ∀ c', rep c' → ∃ τ : D →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤),
              ∀ r, τ (d₁ (cl r)) = c (cl r) - c' (cl r) := by
  intro I R k j hk hj
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  intro d u σ g sur hd hz hs d₁ v hg hv m β hβ rep cl
  obtain ⟨sc,funct⟩ := regularSpecialization_frameFunctional i t.base k j hk hj
  obtain ⟨c,hc,ev⟩ := funct β
  refine ⟨c,?_,?_,?_⟩
  · unfold rep
    obtain ⟨b,hb⟩ := hβ
    refine ⟨b,hb.trans (congrArg (fun q => -q - m) (Finset.sum_congr rfl ?_))⟩
    intro a _
    exact congrArg (fun q : Γ(w.base, ⊤) => q • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s a)))
      ((congrArg c (hv a)).trans (hc _)).symm
  · intro r
    obtain ⟨hr,er⟩ := ev r
    exact ⟨hr,(congrArg c er.symm).trans (hc _)⟩
  intro c' hc'
  unfold rep at hc'
  simp only [hv] at hc'
  obtain ⟨τ,hτ⟩ := regularSpecialization_symbolTangent δ t e f s x hx k d u σ g sur hd hz hs
    j sc d₁ hg m β hβ c' hc'
  refine ⟨τ,fun r => ?_⟩
  obtain ⟨hr,er⟩ := ev r
  unfold cl
  rw [← er,hτ,hc]
end HodgeAtoms.Stack
