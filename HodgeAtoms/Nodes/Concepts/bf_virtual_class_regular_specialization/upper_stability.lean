module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_cover
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_correction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.translation_descent

public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- For an ambient base change that pulls back from the base of each smooth
chart, the changed graded cone is stable under the original tangent action. -/
theorem regularSpecialization_upperStability
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    {T : Scheme.{0}} (m : T ⟶ c.U) (t : Γ(M, ⊤) →ₛₗ[m.appTop.hom] Γ(T, ⊤))
    {P' : Scheme.{0}} [IsAffine P'] (k : P' ⟶ c.P)
    (base : ∀ (A : CommRingCat.{0}) (W : Scheme.{0}) (eW : W ≅ Spec A)
      (Q : Scheme.{0}) [IsAffine Q] (r : Q ⟶ c.P) [Flat r] (u : Q ⟶ W) [Smooth u]
      (v : StackInGroupoids.Hom (schemeStack W) S),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp c.toTarget) ((schemeStackMap u).vcomp v)) →
      letI : Q.Over (Spec A) := ⟨u ≫ eW.hom⟩
      ∃ (V C : Scheme.{0}) (_ : IsAffine V) (b : C ⟶ Q) (g : C ⟶ P') (s : C ⟶ V)
        (a : V ⟶ Spec A), IsPullback b g r k ∧ IsPullback b s (Q ↘ Spec A) a)
    (y : T ⟶ P') (hy : m ≫ c.i = y ≫ k) (J : Ideal Γ(P', ⊤)) :
    let I := IT c.i
    let val := fun x : I => t (Scheme.Modules.Hom.app d ⊤
      (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
          ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))))
    ∀ (hk : I ≤ J.comap k.appTop.hom) [Algebra (Γ(c.P, ⊤) ⧸ I) J.AssociatedGraded]
      (r : I.AssociatedGraded →ₐ[Γ(c.P, ⊤) ⧸ I] J.AssociatedGraded)
      (_ : r.toRingHom = Ideal.AssociatedGraded.map k.appTop.hom hk) (_ : Function.Surjective r)
      [Algebra (Γ(c.P, ⊤) ⧸ I) Γ(T, ⊤)] (ν : J.AssociatedGraded →ₐ[Γ(c.P, ⊤) ⧸ I] Γ(T, ⊤))
      (_ : ∀ x : Γ(P', ⊤), ν (algebraMap _ _ x) = y.appTop x)
      (δ : I.Cotangent →ₗ[Γ(c.P, ⊤) ⧸ I] Γ(T, ⊤)) (_ : ∀ x, δ (I.toCotangent x) = val x),
    ∃ w : J.AssociatedGraded →ₐ[Γ(c.P, ⊤) ⧸ I] Γ(T, ⊤),
      ∀ x, w (r (Ideal.AssociatedGraded.ofCotangent I x)) =
        ν (r (Ideal.AssociatedGraded.ofCotangent I x)) + δ x := by
  intro I val hk _ r he hr _ ν hν δ hδ
  obtain ⟨R, hR, H⟩ := regularSpecialization_ordinaryCover hS a c M d hd m t
  refine regularSpecialization_upperTranslation k.appTop.hom hk r he hr ν δ R hR ?_
  intro U f hf hu
  obtain ⟨A, W, eW, Q, hQ, r₀, fl, u, sm, v, hv, z, hz, D, hD⟩ := H f hf hu
  let : Q.Over (Spec A) := ⟨u ≫ eW.hom⟩
  have : Smooth (Q ↘ Spec A) := inferInstanceAs (Smooth (u ≫ eW.hom))
  obtain ⟨V, C, hV, b, g, s, a₀, sq, change⟩ := base A W eW Q r₀ u v hv
  have eq : z ≫ r₀ = (f ≫ y) ≫ k := by rw [hz, hy, Category.assoc]
  let F := f.appTop.hom.comp ν.toRingHom
  have hF : ∀ x : Γ(P', ⊤), F (algebraMap _ _ x) = (f ≫ y).appTop x := by
    intro x
    change f.appTop (ν _) = _
    rw [hν, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨L, B, hl, hb, alg, al, ab, tower, smooth, K, l, le, u, D', h₁, h₂⟩ :=
    regularSpecialization_chartCorrection sq change z (f ≫ y) eq J F hF D
  refine ⟨L, B, hl, hb, alg, al, ab, tower, smooth, K, l, le, u, D', h₁, fun x => ?_⟩
  rw [h₂, hδ]
  exact hD x

end HodgeAtoms.Stack
