module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {Q D : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
  {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}
local notation "pt" => schemeStack (Spec (.of ℂ))

/-- Over a one-node matching family the source restriction can be taken
over the actual clutching map, with the same identification of curves that
matches both inclusions of the normalization. -/
theorem bigJFixed_glued_source
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (hQ : IsDeligneMumford Q.X) (hD : IsAlgebraicStack D.X) (hS : IsAlgebraicStack pt)
    (F₁ : RelativeDmCotangentPresentation (T.p.vcomp T.theory.b))
    (F₂ : RelativeDmCotangentPresentation (q.left.vcomp D.toBase))
    (R : RelativeDmCotangentPresentation q.left)
    (U : StackCotangentTransitivityForComposite T.p T.theory.b T.theory.hM T.theory.hB hS
      T.theory.pot.presentation F₁)
    (V : StackCotangentTransitivityForComposite q.left D.toBase hQ hD hS R F₂)
    [Functor.CommShift (dmStackDerivedPullback g.left T.theory.hM hQ) ℤ]
    [Functor.IsTriangulated (dmStackDerivedPullback g.left T.theory.hM hQ)] :
    let L := dmStackDerivedPullback g.left T.theory.hM hQ
    ∃ (γ : StackOver.Hom D T.base)
      (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
        (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
        (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
      (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)),
      IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c ∧
      ∃ r : L.obj (U.pullback⟦(1 : ℤ)⟧) ⟶ V.pullback⟦(1 : ℤ)⟧,
        L.map U.transitivity ≫ r =
          (RelativeDmCotangentDescent T.theory.hM hQ T.theory.hB hD T.p q.left g.left γ.left c
            T.theory.pot.presentation R).val ≫ V.transitivity := by
  intro L
  obtain ⟨γ, ⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c, hc⟩ := exists_gluedCell μ μ₁ μ₂ G H e₁ e₂
  let j := 𝟙 (pt).toSchPseudofunctor
  have hi : Cell(D.X, pt; γ.left.vcomp T.theory.b, D.toBase.vcomp j) :=
    eqToIso (Over.w γ) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) D.toBase).symm
  have t : Cell(Q.X, pt; g.left.vcomp (T.p.vcomp T.theory.b), (q.left.vcomp D.toBase).vcomp j) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) g.left T.p T.theory.b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c T.theory.b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) q.left γ.left T.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left hi ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q.left D.toBase j).symm
  obtain ⟨r, hr, _⟩ := bigJFixed_source_restriction T.theory.hM hQ T.theory.hB hD hS hS
    T.p q.left T.theory.b D.toBase g.left γ.left j hi c t F₁ F₂ T.theory.pot.presentation R U V
  exact ⟨γ, H, c, hc, r, hr⟩

end HodgeAtoms.Stack
