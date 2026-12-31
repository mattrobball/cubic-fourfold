module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.Derivation.Basic
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_cartesian_chart_points
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_trivial_extension_thickening
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

namespace HodgeAtoms.Stack

/-- In a 2-cartesian square, a derivation of the ring of an affine étale chart of the fibre
product which vanishes on the functions of affine charts of the two factors is zero. -/
@[blueprint "dm_relative_derivation_chart_unique"]
theorem dmChartDerivation_eq_zero {X Y X' Y' : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f) {A B E : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine E]
    (w : StackInGroupoids.Hom (schemeStack A) Y')
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (v : StackInGroupoids.Hom (schemeStack B) Y) (c : StackInGroupoids.Hom (schemeStack E) X')
    (φ : A ⟶ B)
    (α : Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v) (w.vcomp g)))
    (ψ : A ⟶ E)
    (β : Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap ψ).vcomp c) (w.vcomp p')))
    {M : Type v} [AddCommGroup M] [Module Γ(A, ⊤) M] (δ : Derivation ℤ Γ(A, ⊤) M)
    (hφ : ∀ b : Γ(B, ⊤), δ (φ.appTop.hom b) = 0)
    (hψ : ∀ e : Γ(E, ⊤), δ (ψ.appTop.hom e) = 0) : δ = 0 := by
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  let C : Type u := Γ(A, ⊤)
  let S : Set C := Set.range φ.appTop.hom ∪ Set.range ψ.appTop.hom
  let K := Algebra.adjoin ℤ S
  let Ω := Ω[C⁄K]
  letI : Module Cᵐᵒᵖ Ω := Module.compHom _ ((RingHom.id C).fromOpposite fun _ _ => mul_comm _ _)
  have : IsCentralScalar C Ω := ⟨fun _ _ => rfl⟩
  let d : Derivation K C Ω := KaehlerDifferential.D K C
  let f₁ : C →+* TrivSqZeroExt C Ω := TrivSqZeroExt.inlHom C Ω
  let f₂ : C →+* TrivSqZeroExt C Ω :=
    { toFun := fun a => TrivSqZeroExt.inl a + TrivSqZeroExt.inr (d a)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp [d.leibniz]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  let π : TrivSqZeroExt C Ω →+* C := (TrivSqZeroExt.fstHom ℤ C Ω).toRingHom
  have hπ₁ : π.comp f₁ = RingHom.id C := by ext a; rfl
  have hπ₂ : π.comp f₂ = RingHom.id C := by
    ext a
    change a + 0 = a
    exact add_zero a
  have hthick := HodgeAtoms.specMap_thickening_of_sq_zero (CommRingCat.ofHom π)
    (fun a => ⟨f₁ a, RingHom.congr_fun hπ₁ a⟩) (fun x y hx hy => by
      change x.fst = 0 at hx
      change y.fst = 0 at hy
      ext <;> simp [hx, hy])
  have : Surjective (Spec.map (CommRingCat.ofHom π)) := hthick.2
  let j : Spec (.of C) ⟶ Spec (.of (TrivSqZeroExt C Ω)) := Spec.map (CommRingCat.ofHom π)
  have : Surjective j := hthick.2
  let pt : (C →+* TrivSqZeroExt C Ω) → (Spec (.of (TrivSqZeroExt C Ω)) ⟶ A) := fun f =>
    Spec.map (CommRingCat.ofHom f) ≫ A.isoSpec.inv
  have hsplit : ∀ f : C →+* TrivSqZeroExt C Ω, π.comp f = RingHom.id C →
      j ≫ pt f = A.isoSpec.inv := by
    intro f hf
    have h : j ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]
      exact Spec.map_id _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ A.isoSpec.inv) h).trans (Category.id_comp _))
  have hfac : ∀ {F : Scheme.{u}} [IsAffine F] (χ : A ⟶ F),
      (∀ b : Γ(F, ⊤), f₁ (χ.appTop.hom b) = f₂ (χ.appTop.hom b)) → pt f₁ ≫ χ = pt f₂ ≫ χ := by
    intro F _ χ hχ
    have h₁ : ∀ f : C →+* TrivSqZeroExt C Ω,
        pt f ≫ χ = Spec.map (χ.appTop ≫ CommRingCat.ofHom f) ≫ F.isoSpec.inv := by
      intro f
      dsimp only [pt]
      rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Spec.map_comp, Category.assoc]
    have h₂ : χ.appTop ≫ CommRingCat.ofHom f₁ = χ.appTop ≫ CommRingCat.ofHom f₂ :=
      CommRingCat.hom_ext (RingHom.ext hχ)
    exact (h₁ f₁).trans (h₂ ▸ (h₁ f₂).symm)
  have hd₀ : ∀ s ∈ S, d s = 0 := fun s hs => d.map_algebraMap ⟨s, Algebra.subset_adjoin hs⟩
  have hf : ∀ s ∈ S, f₁ s = f₂ s := by
    intro s hs
    have h := hd₀ s hs
    ext <;> simp [f₁, f₂, h]
  have huu : pt f₁ = pt f₂ :=
    dmCartesianChartPoints_eq_of_surjective hX cart w hw v c φ α ψ β j (pt f₁) (pt f₂)
      ((hsplit f₁ hπ₁).trans (hsplit f₂ hπ₂).symm)
      (hfac φ fun b => hf _ (Or.inl ⟨b, rfl⟩))
      (hfac ψ fun b => hf _ (Or.inr ⟨b, rfl⟩))
  have h₃ : f₁ = f₂ := by
    have h : Spec.map (CommRingCat.ofHom f₁) = Spec.map (CommRingCat.ofHom f₂) :=
      (cancel_mono A.isoSpec.inv).1 huu
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hd : ∀ a, d a = 0 := fun a => by
    have h₁ := congrArg (fun f : C →+* TrivSqZeroExt C Ω => (f a).snd) h₃
    simpa [f₁, f₂] using h₁.symm
  have h1 : δ 1 = 0 := δ.map_one_eq_zero
  have hK : ∀ a ∈ K, δ a = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
        rcases hx with ⟨b, rfl⟩ | ⟨e, rfl⟩
        · exact hφ b
        · exact hψ e
    | algebraMap r => exact δ.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  let δ' : Derivation K C M :=
    { toFun := fun a => δ a
      map_add' := fun a b => map_add δ a b
      map_smul' := fun r a => by
        change δ (r.1 * a) = r.1 • δ a
        rw [δ.leibniz, hK r.1 r.2, smul_zero, add_zero]
      map_one_eq_zero' := h1
      leibniz' := fun a b => δ.leibniz a b }
  refine Derivation.ext fun a => ?_
  have h₄ := δ'.liftKaehlerDifferential_comp_D a
  rw [show KaehlerDifferential.D K C a = 0 from hd a, map_zero] at h₄
  exact h₄.symm

end HodgeAtoms.Stack
