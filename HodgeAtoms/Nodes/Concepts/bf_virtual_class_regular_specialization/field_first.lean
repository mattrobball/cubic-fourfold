module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_transfer
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_equation

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct Classical
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- Read the first Laurent coefficient on the second frame from two compatible
marked evaluations over a common refinement. -/
theorem regularSpecialization_fieldFirst {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    {hB : IsAlgebraicStack B.X} {N N₀ : StackFiniteLocallyFreeModule X}
    (W V : SpecializationFrame D t p hB N) (δ : N₀.carrier ⟶ N.carrier)
    (C : RelativeConeEmbeddingChart p)
    (a : NormalSheafChartChange p coneSchemeMapComp C W.W)
    (b : NormalSheafChartChange p coneSchemeMapComp C V.W)
    {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (r : x ⟶ C.point)
    {H : Scheme.{0}} [IsAffine H] (h : H ⟶ C.P) (l : x.base ⟶ H) (hl : l ≫ h = r.base ≫ C.i) :
    let pt := fun (Z : RelativeConeEmbeddingChart p)
      (q : NormalSheafChartChange p coneSchemeMapComp C Z) =>
      (show C.point ⟶ Z.point from
        (ι X.toSchPseudofunctor C.U).map ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (map Z.toSource).map (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)))
    let f := h ≫ a.ambient.ambientMap
    let g := h ≫ b.ambient.ambientMap
    let L := RingHom.ker (pullback.fst h C.i).appTop.hom
    let I := RingHom.ker W.W.i.appTop.hom
    let J := RingHom.ker V.W.i.appTop.hom
    ∀ (M : Ideal Γ(H, ⊤)), W.I.map f.appTop.hom = M → V.I.map g.appTop.hom = M →
    ∀ (φ : doubleExtRees W.I I →+* doubleExtRees M L)
      (ψ : doubleExtRees V.I J →+* doubleExtRees M L)
      (α : doubleExtRees W.I I →+* doubleExtRees W.A W.G),
    (∀ z d, (φ z).val.coeff d = f.appTop (z.val.coeff d)) →
    (∀ z d, (ψ z).val.coeff d = g.appTop (z.val.coeff d)) →
    (∀ z d, (α z).val.coeff d = MvPolynomial.C (z.val.coeff d)) →
    ∀ {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F)
      (p₁ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) →+* F)
      (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* F)
      (m : N.carrier.val.obj (op x)) {y : D.total.X.toSchPseudofunctor.CoGrothendieck}
      (θ : (map D.projection.left).obj y ⟶ (map t.left).obj ((map p).obj x)) [IsIso θ.base],
    SpecializationFrameEvaluation W δ (r ≫ pt W.W a) m θ ν (p₁.comp (tensorToQuot W.A W.G).toRingHom) →
    SpecializationFrameEvaluation V δ (r ≫ pt V.W b) m θ ν z₂ →
    ∀ (χ : doubleExtRees M L →+* F),
    χ.comp φ = (p₁.comp (Ideal.Quotient.mk _)).comp α →
    χ.comp (algebraMap _ _) = ν.toRingHom.comp l.appTop.hom →
    ∀ z ∈ V.I, ∀ w : doubleExtRees V.I J,
      w.val = AddMonoidAlgebra.single (1,0) z → χ (ψ w) =
        if hz : MvPolynomial.C z ∈ V.A ^ 1 then
          z₂ (Ideal.AssociatedGraded.mk V.A 1 ⟨MvPolynomial.C z,hz⟩ ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
            (1 : V.G.AssociatedGraded)) else 0 := by
  intro pt f g L I J M ef eg φ ψ α cφ cψ cα F _ ν p₁ z₂ m y θ _ ew ev χ eq hχ
  have := W.affT
  have := V.affT
  obtain ⟨e₁,eq₁,he₁⟩ := ew.deformation
  obtain ⟨e₂,eq₂,he₂⟩ := ev.deformation
  have tr := regularSpecialization_firstTransfer D W.T.hom V.T.hom W.k.ker V.k.ker W.a V.a
    W.aD V.aD W.parameter V.parameter W.l V.l W.projection V.projection V.terminal
    t.left W.W V.W C a b r W.R V.R θ h l hl e₁ e₂ eq₁ eq₂
  dsimp only at tr
  rw [W.base,V.base,← Category.assoc h,← Category.assoc h,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at tr
  have kf : I ≤ L.comap f.appTop.hom := by
    intro s hs
    change W.W.i.appTop s = 0 at hs
    change (pullback.fst h C.i).appTop (f.appTop s) = 0
    have sq : pullback.fst h C.i ≫ f = (pullback.snd h C.i ≫ a.ambient.chartMap) ≫ W.W.i := by
      unfold f
      rw [← Category.assoc,pullback.condition,Category.assoc,a.ambient.commutingSquare,Category.assoc]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,sq,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,hs,map_zero]
  have kg : I.map (MvPolynomial.C (σ := Fin W.q)) ≤ W.G := W.second ▸ le_sup_left
  have hs : ∀ s, z₂ (algebraMap (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded
      (MvPolynomial.C s) ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] (1 : V.G.AssociatedGraded)) =
      χ (algebraMap _ _ (g.appTop s)) := by
    intro s
    have ep : (pt V.W b).base = b.ambient.chartMap :=
      (regularSpecialization_pointSquare C V.W b).1
    have sq : (r ≫ pt V.W b).base ≫ V.W.i = l ≫ g := by
      change (r.base ≫ (pt V.W b).base) ≫ V.W.i = _
      unfold g
      rw [ep,Category.assoc,← b.ambient.commutingSquare,← Category.assoc,← hl,Category.assoc]
    rw [ev.scalar, sq,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    exact (DFunLike.congr_fun hχ (g.appTop s)).symm
  have incl {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {A : Ideal R} {B : Ideal S}
      {C : Ideal T} {r : R →+* S} {s : S →+* T} (h₁ : A.map r = B) (h₂ : B.map s = C) :
      A ≤ C.comap (s.comp r) := Ideal.map_le_iff_le_comap.mp (by rw [← Ideal.map_map,h₁,h₂])
  have hrf := incl W.centre ef
  have hsf := incl V.centre eg
  refine regularSpecialization_firstEquation W.I I W.A W.G M L f.appTop.hom MvPolynomial.C
    (Ideal.map_le_iff_le_comap.mp ef.le) (Ideal.map_le_iff_le_comap.mp W.first.le) kf
    (Ideal.map_le_iff_le_comap.mp kg) φ α cφ cα p₁ χ eq V.I J V.A V.G g.appTop.hom MvPolynomial.C
    ψ cψ z₂ hs _ _ _ _ W.centre V.centre V.first.le eg.le hrf (incl W.centre W.first)
    hsf (incl V.centre V.first) ?_
  intro z h₁ h₂
  exact tr M hrf hsf ν _ _ he₁ he₂ z (h₁.trans hχ) h₂
end HodgeAtoms.Stack
