module
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.specialization_frame
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The scalar, deformation and conormal values of a tensor point in a marked frame. -/
structure SpecializationFrameEvaluation {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    {hB : IsAlgebraicStack B.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W : SpecializationFrame D t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (u : x ⟶ W.W.point)
    (m : N.carrier.val.obj (op x)) {y : D.total.X.toSchPseudofunctor.CoGrothendieck}
    (θ : (map D.projection.left).obj y ⟶ (map t.left).obj ((map p).obj x))
    {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F)
    (z : (W.A.AssociatedGraded ⊗[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] W.G.AssociatedGraded) →+* F) :
    Prop where
  scalar : ∀ a : Γ(W.W.P, ⊤), z (algebraMap (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded (MvPolynomial.C a) ⊗ₜ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)]
    (1 : W.G.AssociatedGraded)) = ν ((u.base ≫ W.W.i).appTop a)
  deformation :
    letI := W.affT
    let I := W.k.ker.ideal ⟨⊤, isAffineOpen_top W.T.left⟩
    let f := (MvPolynomial.C (σ := Fin W.q)).comp W.r.appTop.hom
    let hf : I ≤ W.A.comap f := Ideal.map_le_iff_le_comap.mp (by
      rw [show I.map f = W.A by unfold f I; rw [← Ideal.map_map, W.centre, W.first]])
    let a := (z.comp Algebra.TensorProduct.includeLeftRingHom).comp (Ideal.AssociatedGraded.map f hf)
    let edge : (map p).obj W.W.point ⟶ schemePointObject W.W.toTarget :=
      (ι B.X.toSchPseudofunctor W.W.U).map ((W.W.overTarget.inv.as.app ⟨op W.W.U⟩).toNatTrans.app ⟨⟨𝟙 W.W.U⟩⟩) ≫
        (map W.W.toTarget).map (schemeStackHomT W.W.U (𝟙 W.W.U ≫ W.W.i))
    let c := (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered W.k.ker)).cover.f ⟨⊤, isAffineOpen_top W.T.left⟩
    ∃ e : y ⟶ schemePointObject W.aD,
      (map D.projection.left).map e ≫ W.l = θ ≫ (map t.left).map ((map p).map u ≫ edge) ≫ W.R ∧
      e.base = (θ.base ≫ x.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded) (S := F) a) ≫
        Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom) ≫ c
  conormal :
    letI := W.W.isClosedImmersion
    let rep := fun c : Γ(W.W.i.conormal.obj, ⊤) →ₛₗ[u.base.appTop.hom] Γ(x.base, ⊤) =>
      ∃ b, δ.val.app (op x) b = -(∑ a, c (W.w a) •
        (show N.carrier.val.obj (op x) from N.carrier.val.map u.op (W.s a))) - m
    let cl := fun r : Γ(W.W.i.ker.sheaf, ⊤) =>
      Scheme.Modules.Hom.app W.W.i.conormalObjIsoPullbackKer.inv ⊤
        (W.W.i.pullbackSections W.W.i.ker.sheaf ⊤ r)
    ∃ c, rep c ∧
      (∀ r, ∃ hr : MvPolynomial.C (show Γ(W.W.P, ⊤) from W.W.i.ker.sheafι.app ⊤ r) ∈ W.G ^ 1,
        ν (c (cl r)) = z ((1 : W.A.AssociatedGraded) ⊗ₜ[MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)] Ideal.AssociatedGraded.mk W.G 1 ⟨_,hr⟩)) ∧
      ∀ c', rep c' → ∃ τ : Γ(W.Ω, ⊤) →ₛₗ[u.base.appTop.hom] Γ(x.base, ⊤),
        ∀ r, τ (Scheme.Modules.Hom.app W.δ ⊤ (cl r)) = c (cl r) - c' (cl r)
end HodgeAtoms.Stack
