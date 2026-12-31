module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inner_comparison
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.outer_comparison
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.paired_refinement
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ambient_scalars
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_ideals
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.assemble_overlap
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Classical AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false in
/-- Two marked polynomial presentations admit smooth maps from one integral
ambient, with the specified transition coefficients on both conormal summands. -/
theorem coneSpecialization_polynomialOverlap {k : Type} [Field k] {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (f : StackInGroupoids.Hom F X) (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (N : StackFiniteLocallyFreeModule F) (ν : StackConormalSurjection f N)
    {r : ℕ} (V : AlgebraicVectorBundleTotalSpaceZeroSection F hF r
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback f B)
        (stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N)))
    (hf : IsClosedImmersion f)
    (π : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of k))).toSchPseudofunctor) (d : ℕ)
    (W₁ : RelativeConeEmbeddingChart p) [IsAffine W₁.P] [Algebra k Γ(W₁.P, ⊤)]
    (I₁ J₁ : Ideal Γ(W₁.P, ⊤)) {n₁ l₁ : ℕ} (α₁ : Fin n₁ → Γ(W₁.P, ⊤)) (β₁ : Fin l₁ → Γ(W₁.P, ⊤))
    (τ₁ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n₁ ⊕ Fin l₁)
      (Γ(W₁.P, ⊤) ⧸ J₁))))) V.total)
    (hdata₁ : coneSpecialization_overlapData (k := k) hX hF hS A P m f B dual N ν V W₁ I₁ J₁ α₁ β₁ τ₁)
    (ha₁ : I₁ = Ideal.span (Set.range α₁))
    (q₁ : W₁.P ⟶ Spec (.of k)) (hq₁ : W₁.toTarget.vcomp π = schemeStackMap q₁)
    (W₂ : RelativeConeEmbeddingChart p) [IsAffine W₂.P] [Algebra k Γ(W₂.P, ⊤)]
    (I₂ J₂ : Ideal Γ(W₂.P, ⊤)) {n₂ l₂ : ℕ} (α₂ : Fin n₂ → Γ(W₂.P, ⊤)) (β₂ : Fin l₂ → Γ(W₂.P, ⊤))
    (τ₂ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n₂ ⊕ Fin l₂)
      (Γ(W₂.P, ⊤) ⧸ J₂))))) V.total)
    (hdata₂ : coneSpecialization_overlapData (k := k) hX hF hS A P m f B dual N ν V W₂ I₂ J₂ α₂ β₂ τ₂)
    (ha₂ : I₂ = Ideal.span (Set.range α₂))
    (q₂ : W₂.P ⟶ Spec (.of k)) (hq₂ : W₂.toTarget.vcomp π = schemeStackMap q₂)
    [SmoothOfRelativeDimension d q₁]
    (halg : ∀ x, algebraMap k Γ(W₂.P, ⊤) x = q₂.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
    [Algebra.Smooth k Γ(W₂.P, ⊤)]
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k Γ(W₂.P, ⊤))))]
    (L : Type) [Field L]
    (x₁ : Spec (.of L) ⟶ Spec (.of (MvPolynomial (Fin n₁ ⊕ Fin l₁) (Γ(W₁.P, ⊤) ⧸ J₁))))
    (x₂ : Spec (.of L) ⟶ Spec (.of (MvPolynomial (Fin n₂ ⊕ Fin l₂) (Γ(W₂.P, ⊤) ⧸ J₂))))
    (iso : Nonempty ((τ₁.app ⟨op (Spec (.of L))⟩).toFunctor.obj ⟨⟨x₁⟩⟩ ≅
      (τ₂.app ⟨op (Spec (.of L))⟩).toFunctor.obj ⟨⟨x₂⟩⟩)) :
    ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S) (f : Γ(W₁.P, ⊤) ⟶ S) (g : Γ(W₂.P, ⊤) ⟶ S),
      Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
      I₁.map f.hom = I' ∧ J₁.map f.hom = J' ∧ I₂.map g.hom = I' ∧ J₂.map g.hom = J' ∧
      ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (y : S →+* L'),
        let X := (Spec.preimage (r ≫ x₁)).hom
        let Y := (Spec.preimage (r ≫ x₂)).hom
        (∀ z : Γ(W₁.P, ⊤), X (MvPolynomial.C (Ideal.Quotient.mk J₁ z)) = y (f z)) ∧
        (∀ z : Γ(W₂.P, ⊤), Y (MvPolynomial.C (Ideal.Quotient.mk J₂ z)) = y (g z)) ∧
        (∀ j, ∃ h : Fin n₁ → S, g (α₂ j) - ∑ i, h i * f (α₁ i) ∈ J' * I' ∧
          Y (MvPolynomial.X (.inl j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inl i))) ∧
        (∀ j, ∃ h : Fin l₁ → S, g (β₂ j) - ∑ i, h i * f (β₁ i) ∈ I' ⊔ J' ^ 2 ∧
          Y (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inr i))) := by
  let Q := stackFiniteLocallyFree_pullback f B
  let U := stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N
  obtain ⟨z₁, az₁, a₁, ca₁, ht₁, sm₁, e₁, w₁, d₁, y₁, M₁, ω₁, v₁, b₀₁, b₁, c₁, s₁, ub₁,
    θ₁, t₁, au₁, hi₁, hj₁, he₁, hw₁, hd₁, hν₁, hb₁, hl₁, hr₁, hub₁, pair₁, hθ₁,
    hv₁, hω₁, hbase₁, ev₁, hrep₁⟩ :=
    (coneSpecialization_overlapData_iff (k := k) hX hF hS A P m f B dual N ν V W₁ I₁ J₁ α₁ β₁ τ₁).mp hdata₁
  let _ := W₁.isClosedImmersion
  obtain ⟨z₂, az₂, a₂, ca₂, ht₂, sm₂, e₂, w₂, d₂, y₂, M₂, ω₂, v₂, b₀₂, b₂, c₂, s₂, ub₂,
    θ₂, t₂, au₂, hi₂, hj₂, he₂, hw₂, hd₂, hν₂, hb₂, hl₂, hr₂, hub₂, pair₂, hθ₂,
    hv₂, hω₂, hbase₂, ev₂, hrep₂⟩ :=
    (coneSpecialization_overlapData_iff (k := k) hX hF hS A P m f B dual N ν V W₂ I₂ J₂ α₂ β₂ τ₂).mp hdata₂
  let _ := W₂.isClosedImmersion
  obtain ⟨W, sq₁, sq₂, aff, er, eh₁, eh₂, pb, z, a, l₁', l₂', ca, ht, h₁, h₂, pb₁, pb₂,
    K', fld, v, r, n, hx₁, hx₂, sum₁, sum₂⟩ :=
    coneSpecialization_pairedRefinement f hf W₁ W₂ a₁ a₂ ht₁ ht₂ Q U V
      J₁ e₁ he₁ b₁ c₁ τ₁ t₁ hbase₁
        (coneSpecialization_projectedLaw Q U V z₁ b₁ c₁ τ₁ t₁ s₁ hl₁ hr₁ ev₁) x₁ J₂ e₂ he₂ b₂ c₂ τ₂ t₂ hbase₂
        (coneSpecialization_projectedLaw Q U V z₂ b₂ c₂ τ₂ t₂ s₂ hl₂ hr₂ ev₂) x₂ iso
  let _ := W.isClosedImmersion
  have au : IsAffine W.U := (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine W.i).1
  have az : IsAffine z.base :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
      (show z.base ⟶ W.U from a.base)).1
  obtain ⟨alg, noeth, et, dim, g, hg⟩ :=
    coneSpecialization_ambientScalars π q₁ q₂ hq₁ hq₂ halg d sq₁ sq₂
  subst hi₂
  subst hj₂
  obtain ⟨e, c, he, ec, red, hv⟩ := coneSpecialization_chartIdeals W₂.i
    (show z₂.base ⟶ W₂.U from a₂.base) W.i (show z.base ⟶ W.U from a.base)
    sq₂.r sq₂.h l₂'.base sq₂.comm pb₂
  let I := RingHom.ker W.i.appTop.hom
  let J := RingHom.ker (a.base ≫ W.i).appTop.hom
  let y := (Scheme.ΓSpecIso (.of K')).hom.hom.comp (n.base ≫ a.base ≫ W.i).appTop.hom
  have le : I ≤ J := by
    intro x hx
    change W.i.appTop x = 0 at hx
    change (a.base ≫ W.i).appTop x = 0
    simp [hx]
  have uv : RingHom.ker W₂.i.appTop.hom ≤ RingHom.ker (a₂.base ≫ W₂.i).appTop.hom := by
    intro x hx
    change W₂.i.appTop x = 0 at hx
    change (a₂.base ≫ W₂.i).appTop x = 0
    simp [hx]
  have ei : I₁.map sq₁.r.appTop.hom = I := by
    rw [hi₁]
    exact (Stacks.AlgebraicGeometry.surjective_and_ker_appTop_of_isPullback pb).2.symm
  have ej : J₁.map sq₁.r.appTop.hom = J := by
    rw [hj₁]
    exact (Stacks.AlgebraicGeometry.surjective_and_ker_appTop_of_isPullback
      (pb₁.flip.paste_horiz pb)).2.symm
  have gen : I = Ideal.span (Set.range fun i => sq₁.r.appTop (α₁ i)) := by
    rw [← ei, ha₁, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨u, hu, ui, uj, fr₁⟩ := coneSpecialization_outerComparison (k := k) hX hS A P m f B dual
    sq₁ sq₂ a a₁ a₂ l₁' l₂' h₁ h₂ v n (r ≫ x₁) (r ≫ x₂) g hg α₁ α₂
    (fun i => MvPolynomial.X (.inl i)) (fun i => MvPolynomial.X (.inl i)) b₁ b₂
    ⟨w₁, y₁, M₁, ω₁, v₁, b₀₁, ub₁, hw₁, hb₁, hub₁, pair₁, hv₁, hω₁, hrep₁⟩
    ⟨w₂, y₂, M₂, ω₂, v₂, b₀₂, ub₂, hw₂, hb₂, hub₂, pair₂, hv₂, hω₂, hrep₂⟩
    sum₁ le uv gen ha₂ (by rw [hg]; exact hv)
  obtain ⟨D, ad, md, l, w, b, b', span, el, ew, el', ew'⟩ :=
    coneSpecialization_innerComparison f N ν sq₁ sq₂ a a₁ a₂ l₁' l₂' h₁ h₂ v n
      (r ≫ x₁) (r ≫ x₂) ht ht₁ ht₂ β₁ β₂
      (fun i => MvPolynomial.X (.inr i)) (fun i => MvPolynomial.X (.inr i)) c₁ c₂
      ⟨sm₁, d₁, θ₁, hd₁, hν₁, hθ₁⟩ ⟨sm₂, d₂, θ₂, hd₂, hν₂, hθ₂⟩ sum₂
  have hy : I ≤ RingHom.ker y := by
    intro x hx
    change W.i.appTop x = 0 at hx
    rw [RingHom.mem_ker]
    simp [y, hx]
  have red' (x) : Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (u x) =
      Ideal.Quotient.mk I (sq₂.r.appTop x) :=
    (hu x).trans (congrArg (Ideal.Quotient.mk I) (DFunLike.congr_fun hg x))
  have et₁ : Etale (Spec.map (CommRingCat.ofHom sq₁.r.appTop.hom)) := et
  refine coneSpecialization_assembleOverlap d I₁ J₁ _ _ α₁ β₁ α₂ β₂ x₁ x₂ sq₁.r.appTop.hom
    I J le ei ej u c (fun x => (red' x).trans (red x)) ui uj r y hy hx₁ ?_ fr₁ ?_
  · intro x
    rw [← red]
    exact hx₂ x
  · refine ⟨D, ad, md, l, w, b, b', span, el, ew, ?_, ew'⟩
    intro j
    rw [el']
    change Ideal.Quotient.factor (show I ≤ I ⊔ J ^ 2 from le_sup_left)
      (Ideal.Quotient.mk I (sq₂.r.appTop (β₂ j))) = _
    rw [← red']
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u (β₂ j))
    rw [← hx]
    rfl

end HodgeAtoms.Stack
