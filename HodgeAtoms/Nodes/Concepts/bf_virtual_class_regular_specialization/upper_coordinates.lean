module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_stability
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_base

public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The quotient graded algebra for a closed change of stack base admits
the tangent correction required by the stabilized presentation. -/
theorem regularSpecialization_upperCoordinates
    {X S S' : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    (j : StackInGroupoids.Hom S' S) (hj : IsClosedImmersion j)
    {P' : Scheme.{0}} [IsAffine P'] (p' : StackInGroupoids.Hom (schemeStack P') S')
    (k : P' ⟶ c.P) [AlgebraicGeometry.IsClosedImmersion k]
    (sq : IsTwoCartesian p' (schemeStackMap k) j c.toTarget)
    {T : Scheme.{0}} (m : T ⟶ c.U) (y : T ⟶ P') (hy : m ≫ c.i = y ≫ k)
    (J : Ideal Γ(P', ⊤)) :
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    ∀ (hk : I ≤ J.comap k.appTop.hom) [Algebra R J.AssociatedGraded]
      (r : I.AssociatedGraded →ₐ[R] J.AssociatedGraded)
      (_ : r.toRingHom = Ideal.AssociatedGraded.map k.appTop.hom hk) (_ : Function.Surjective r)
      [Algebra R Γ(T, ⊤)]
      (_ : ∀ x : P, algebraMap R Γ(T, ⊤) (Ideal.Quotient.mk I x) = (m ≫ c.i).appTop x)
      {D : Type} [AddCommGroup D] [Module R D]
      (l : Γ(M, ⊤) →+ D)
      (_ : ∀ (x : P) (z : Γ(M, ⊤)), let s : Γ(c.U, ⊤) := c.i.appTop x
        l (s • z) = Ideal.Quotient.mk I x • l z)
      (d' : I.Cotangent →ₗ[R] D)
      (_ : ∀ x : I, d' (I.toCotangent x) = l (Scheme.Modules.Hom.app d ⊤
        (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property))))))
      (ν : J.AssociatedGraded →ₐ[R] Γ(T, ⊤)) (t : D →ₗ[R] Γ(T, ⊤)),
    ∃ w : J.AssociatedGraded →ₐ[R] Γ(T, ⊤),
      ∀ x, w (r (Ideal.AssociatedGraded.ofCotangent I x)) =
        ν (r (Ideal.AssociatedGraded.ofCotangent I x)) + t (d' x) := by
  intro P I R hk _ r he hr _ hm D _ _ l hl d' hd' ν t
  obtain ⟨w, hw⟩ := regularSpecialization_formCoordinates c.i.appTop.hom
    (c.i.app_surjective ⊤ (isAffineOpen_top c.P)) (Ideal.Quotient.mk I) m.appTop.hom hm l hl t
  refine regularSpecialization_upperStability hS a c M d hd m w k
    (fun A W eW Q _ r _ u _ v cell =>
      regularSpecialization_chartBase j hj c.toTarget p' k sq A W eW Q r u v cell)
    y hy J hk r he hr ν ?_ (t.comp d') ?_
  · intro x
    obtain ⟨b, rfl⟩ := k.app_surjective ⊤ (isAffineOpen_top c.P) x
    have hb : algebraMap R J.AssociatedGraded (Ideal.Quotient.mk I b) =
        algebraMap Γ(P', ⊤) J.AssociatedGraded (k.appTop b) := by
      rw [← r.commutes, Ideal.AssociatedGraded.algebraMap_quotient_mk]
      exact (DFunLike.congr_fun he _).trans (Ideal.AssociatedGraded.map_algebraMap _ hk b)
    change ν (algebraMap Γ(P', ⊤) J.AssociatedGraded (k.appTop b)) = y.appTop (k.appTop b)
    rw [← hb, AlgHom.commutes, hm, hy, Scheme.Hom.comp_appTop]
    rfl
  · intro x
    rw [LinearMap.comp_apply, hd']
    exact (hw _).symm

end HodgeAtoms.Stack
