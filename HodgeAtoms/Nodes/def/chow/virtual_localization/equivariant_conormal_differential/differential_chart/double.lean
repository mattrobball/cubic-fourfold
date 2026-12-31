module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_pullback
import Mathlib.LinearAlgebra.Span.Basic

public noncomputable section
open CategoryTheory AlgebraicGeometry
universe u v
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Two successive affine pullbacks realize the extension of scalars for the
composite, including after identifying the final scalar ring and section group. -/
theorem affine_double_pullback_equiv {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (g : Y ⟶ X) (k : Z ⟶ Y) (P : X.Modules) [P.IsQuasicoherent]
    {A : Type v} [CommRing A] (σ : Γ(Z, ⊤) →+* A) (hσ : Function.Surjective σ)
    {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : Γ(P, ⊤) → M) (hf : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (a : Γ(X, ⊤)) x, f (a • x) = σ (k.appTop (g.appTop a)) • f x)
    (hu : ∀ (Q : Type v) [AddCommGroup Q] [Module A Q] (l : Γ(P, ⊤) → Q),
      (∀ x y, l (x + y) = l x + l y) →
      (∀ (a : Γ(X, ⊤)) x, l (a • x) = σ (k.appTop (g.appTop a)) • l x) →
      ∃! L : M →ₗ[A] Q, ∀ x, L (f x) = l x)
    (v : Γ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback g).obj P), ⊤) ≃+ N)
    (hv : ∀ (a : Γ(Z, ⊤)) x, v (a • x) = σ a • v x)
    {I : Type u} (s : I → Γ(P, ⊤)) (h : Submodule.span Γ(X, ⊤) (Set.range s) = ⊤) :
    Submodule.span A (Set.range fun i => f (s i)) = ⊤ ∧
    ∃ e : M ≃ₗ[A] N, ∀ i, e (f (s i)) =
      v (k.pullbackSections _ ⊤ (g.pullbackSections P ⊤ (s i))) := by
  let B := (Scheme.Modules.pullback g).obj P
  let C := (Scheme.Modules.pullback k).obj B
  let t : Γ(P, ⊤) → Γ(C, ⊤) := fun x => k.pullbackSections B ⊤ (g.pullbackSections P ⊤ x)
  have ht : Submodule.span Γ(Z, ⊤) (Set.range (t ∘ s)) = ⊤ :=
    affine_pullback_span_of_span k B (fun i => g.pullbackSections P ⊤ (s i))
      (affine_pullback_span_of_span g P s h)
  have htadd : ∀ x y, t (x + y) = t x + t y := by
    intro x y
    exact (congrArg (k.pullbackSections B ⊤) (map_add (g.pullbackSections P ⊤) x y)).trans
      (map_add (k.pullbackSections B ⊤) _ _)
  have hts : ∀ (a : Γ(X, ⊤)) x, t (a • x) = k.appTop (g.appTop a) • t x := by
    intro a x
    exact (congrArg (k.pullbackSections B ⊤) ((g.pullbackSections P ⊤).map_smulₛₗ a x)).trans
      ((k.pullbackSections B ⊤).map_smulₛₗ (g.appTop a) _)
  obtain ⟨L, hL, -⟩ := hu N (fun x => v (t x))
    (fun x y => (congrArg v (htadd x y)).trans (map_add v _ _))
    (fun a x => (congrArg v (hts a x)).trans (hv _ _))
  obtain ⟨l, hl, hl', hl''⟩ := affine_pullback_lift g P (σ.comp k.appTop.hom) f hf hs
  obtain ⟨r, hr, hr', hr''⟩ := affine_pullback_lift k B σ l hl hl'
  let H : Γ(C, ⊤) →ₛₗ[σ] M := { toFun := r, map_add' := hr, map_smul' := hr' }
  have hH : ∀ x, H (t x) = f x := fun x => (hr'' _).trans (hl'' x)
  let J : N →ₗ[A] M :=
    { toFun := fun n => H (v.symm n)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a n => by
        obtain ⟨b, rfl⟩ := hσ a
        obtain ⟨z, rfl⟩ := v.surjective n
        rw [← hv, v.symm_apply_apply, v.symm_apply_apply]
        exact H.map_smulₛₗ b z }
  have hJL : J.comp L = LinearMap.id := by
    apply (hu M f hf hs).unique _ (fun _ => rfl)
    intro x
    change H (v.symm (L (f x))) = _
    rw [hL, v.symm_apply_apply, hH]
  have hinj : Function.Injective L :=
    (show Function.LeftInverse J L from fun m => LinearMap.congr_fun hJL m).injective
  have hsurj : Function.Surjective L := by
    intro n
    obtain ⟨z, rfl⟩ := v.surjective n
    have hz : z ∈ Submodule.span Γ(Z, ⊤) (Set.range (t ∘ s)) := by rw [ht]; trivial
    change v z ∈ LinearMap.range L
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨f (s i), hL _⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a z _ hz => rw [hv]; exact Submodule.smul_mem _ _ hz
  refine ⟨?_, LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun i => hL _⟩
  have : RingHomSurjective σ := ⟨hσ⟩
  have eq : (fun i => f (s i)) = H ∘ (t ∘ s) := funext fun i => (hH _).symm
  rw [eq, Set.range_comp, Submodule.span_image, ht, Submodule.map_top, LinearMap.range_eq_top]
  exact fun m => ⟨v.symm (L m), LinearMap.congr_fun hJL m⟩

end HodgeAtoms
