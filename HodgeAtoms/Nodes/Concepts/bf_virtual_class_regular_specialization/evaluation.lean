module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_evaluation
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The chart equations and the conormal values over the point's coordinate ring
give the evaluation over any identified residue field. -/
theorem regularSpecialization_evaluation {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    {hB : IsAlgebraicStack B.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W : SpecializationFrame D t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (u : x ⟶ W.W.point)
    (m : N.carrier.val.obj (op x)) {y : D.total.X.toSchPseudofunctor.CoGrothendieck}
    (θ : (map D.projection.left).obj y ⟶ (map t.left).obj ((map p).obj x))
    {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F)
    (z : (W.A.AssociatedGraded ⊗[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded) →+* F) 
    {S : Type} [CommRing S]
    [Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) S]
    (F' : S →ₐ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded) :
    let R := MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)
    letI : CommRing (W.A.AssociatedGraded ⊗[R] S) :=
      Algebra.TensorProduct.instCommRing (R := R) (A := W.A.AssociatedGraded) (B := S)
    letI : CommRing (W.A.AssociatedGraded ⊗[R] W.G.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := R) (A := W.A.AssociatedGraded) (B := W.G.AssociatedGraded)
    let j := (x.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom z) ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id R W.A.AssociatedGraded) F').toRingHom)
    let y₂ := ν.symm.toRingHom.comp z
    ((∀ a : Γ(W.W.P, ⊤), y₂ (algebraMap (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded (MvPolynomial.C a) ⊗ₜ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)]
    (1 : W.G.AssociatedGraded)) = (u.base ≫ W.W.i).appTop a) ∧

    letI := W.W.isClosedImmersion
    let rep := fun c : Γ(W.W.i.conormal.obj, ⊤) →ₛₗ[u.base.appTop.hom] Γ(x.base, ⊤) =>
      ∃ b, δ.val.app (op x) b = -(∑ a, c (W.w a) •
        (show N.carrier.val.obj (op x) from N.carrier.val.map u.op (W.s a))) - m
    let cl := fun r : Γ(W.W.i.ker.sheaf, ⊤) =>
      Scheme.Modules.Hom.app W.W.i.conormalObjIsoPullbackKer.inv ⊤
        (W.W.i.pullbackSections W.W.i.ker.sheaf ⊤ r)
    ∃ c, rep c ∧
      (∀ r, ∃ hr : MvPolynomial.C (show Γ(W.W.P, ⊤) from W.W.i.ker.sheafι.app ⊤ r) ∈ W.G ^ 1,
        c (cl r) = y₂ ((1 : W.A.AssociatedGraded) ⊗ₜ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] Ideal.AssociatedGraded.mk W.G 1 ⟨_,hr⟩)) ∧
      ∀ c', rep c' → ∃ τ : Γ(W.Ω, ⊤) →ₛₗ[u.base.appTop.hom] Γ(x.base, ⊤),
        ∀ r, τ (Scheme.Modules.Hom.app W.δ ⊤ (cl r)) = c (cl r) - c' (cl r)) →
    letI := W.affT
    let I := W.k.ker.ideal ⟨⊤, isAffineOpen_top W.T.left⟩
    let f := (MvPolynomial.C (σ := Fin W.q)).comp W.r.appTop.hom
    let hf : I ≤ W.A.comap f := Ideal.map_le_iff_le_comap.mp (by
      rw [show I.map f = W.A by unfold f I; rw [← Ideal.map_map, W.centre, W.first]])
    let edge : (map p).obj W.W.point ⟶ schemePointObject W.W.toTarget :=
      (ι B.X.toSchPseudofunctor W.W.U).map ((W.W.overTarget.inv.as.app ⟨op W.W.U⟩).toNatTrans.app ⟨⟨𝟙 W.W.U⟩⟩) ≫
        (map W.W.toTarget).map (schemeStackHomT W.W.U (𝟙 W.W.U ≫ W.W.i))
    let c := (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered W.k.ker)).cover.f ⟨⊤, isAffineOpen_top W.T.left⟩

    ∀ e : y ⟶ schemePointObject W.aD,
      (map D.projection.left).map e ≫ W.l = θ ≫ (map t.left).map ((map p).map u ≫ edge) ≫ W.R →

      e.base = (θ.base ≫ j) ≫ (Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded ⊗[R] S)
        (Algebra.TensorProduct.includeLeftRingHom : W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[R] S)) ≫
        Spec.map (CommRingCat.ofHom (S := W.A.AssociatedGraded) (Ideal.AssociatedGraded.map f hf))) ≫
        Spec.map (CommRingCat.ofHom (S := I.AssociatedGraded) (extendedReesAlgebra.symbol I).toRingHom) ≫ c →
      SpecializationFrameEvaluation W δ u m θ ν z := by
  intro R j y₂ hv I f hf edge c e he hb
  let : CommRing (W.A.AssociatedGraded ⊗[R] S) :=
      Algebra.TensorProduct.instCommRing (R := R) (A := W.A.AssociatedGraded) (B := S)
  let : CommRing (W.A.AssociatedGraded ⊗[R] W.G.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := R) (A := W.A.AssociatedGraded) (B := W.G.AssociatedGraded)
  obtain ⟨hs, d, hd, hdv, ht⟩ := hv
  refine ⟨fun a => ν.symm_apply_eq.mp (hs a), ⟨e, he, ?_⟩, d, hd, ?_, ht⟩
  · rw [hb]
    unfold j
    simp only [Category.assoc]
    have heq : (Algebra.TensorProduct.map (AlgHom.id R W.A.AssociatedGraded) F').toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[R] S) =
        Algebra.TensorProduct.includeLeftRingHom := by
      apply RingHom.ext
      intro r
      change Algebra.TensorProduct.map (AlgHom.id R W.A.AssociatedGraded) F' (r ⊗ₜ[R] (1 : S)) =
        r ⊗ₜ[R] (1 : W.G.AssociatedGraded)
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    rw [← RingHom.comp_assoc _ (Algebra.TensorProduct.includeLeftRingHom :
      W.A.AssociatedGraded →+* W.A.AssociatedGraded ⊗[R] S)
      (Algebra.TensorProduct.map (AlgHom.id R W.A.AssociatedGraded) F').toRingHom, heq]
    rfl
  · intro r
    obtain ⟨hr, eq⟩ := hdv r
    exact ⟨hr, ν.eq_symm_apply.mp eq⟩
end HodgeAtoms.Stack
