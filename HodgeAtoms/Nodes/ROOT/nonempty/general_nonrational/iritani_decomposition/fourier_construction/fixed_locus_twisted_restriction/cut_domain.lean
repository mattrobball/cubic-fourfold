module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {Q D : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
  {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- Realize the ordered domain triangle on an actual cut, using the same
gluing cell for the two arm inclusions and the smoothing chart. -/
theorem bigJFixed_cut_domain
    (cut : OneNodeCutGluing Y i₁ i₂ e x y g)
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    {b : ℤ} (hdim : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (hQ : IsDeligneMumford Q.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (hs : IsSmoothOver ⟨T.B, T.theory.b⟩)
    {J : RelativeDmCotangentPresentation (T.p.vcomp T.theory.b)}
    (U₀ : StackCotangentTransitivityForComposite T.p T.theory.b T.theory.hM T.theory.hB hS
      T.theory.pot.presentation J)
    (hj : J.base = schemeStackSmoothAtlas (Spec (.of ℂ)))
    (U₁ : StableMapMarkedCotangentPresentation Y k β T.theory.hM)
    (π : StackOver.Hom curve(U₁,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U₁.π) :
    ∃ (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
      (γ : StackOver.Hom D T.base)
      (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
        (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
        (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
      (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left))
      (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)),
      IsGluedCell μ μ₁ μ₂ cut H e₁ e₂ c ∧
      N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H ∧
    ∃ (A : GWSmoothingAmbient π) (h₀ : StackOver.Hom A.base T.base)
      (P : StackInGroupoids.{0}) (n : StackInGroupoids.Hom P A.nodes.X)
      (p : StackInGroupoids.Hom P D.X),
      IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      ∃ (κ : StackOver.Hom curve(U₁,M(Y,k,β)) curves(T)) (h : StackOver.Hom A.total curves(T)),
        IsTwoCartesian U₁.π κ.left T.p T.q ∧
        IsTwoCartesian h.left A.family.left T.q h₀.left ∧
        Nonempty (Cell(U₁.U, T.C; A.toTotal.left.vcomp h.left, κ.left)) ∧
        let v := n.vcomp A.inc.left
        let u := node(N,γ,T)
        ∃ (x : Cell(P, T.C; p.vcomp u,v.vcomp h.left))
          (y : Cell(A.total.X, T.B; h.left.vcomp T.q,A.family.left.vcomp h₀.left)),
          IsTwoCartesianWithCell u h.left p v x ∧
          IsTwoCartesianWithCell T.q h₀.left h.left A.family.left y ∧
          ∃ (c₀ : Cell(D.X,T.B;u.vcomp T.q,γ.left))
            (d : Cell(P,T.B;p.vcomp γ.left,(v.vcomp A.family.left).vcomp h₀.left)),
            IsTwoCartesianWithCell γ.left h₀.left p (v.vcomp A.family.left) d ∧
            (∀ V z, cellAt d.hom V z = cellAt c₀.inv V ((p.app V).toFunctor.obj z) ≫
              (T.q.app V).toFunctor.map (cellAt x.hom V z) ≫
              cellAt y.hom V ((v.app V).toFunctor.obj z)) ∧
            ∃ (z : StackInGroupoids.Hom Q.X P)
              (B : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left)),
              Nonempty (Cell(Q.X,D.X;z.vcomp p,q.left)) ∧
              Nonempty (Cell(Q.X,A.base.X;z.vcomp (v.vcomp A.family.left),g.left.vcomp A.toBase.left)) ∧
              let K := B.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
              let L := (DerivedCategory.homologyFunctor _ (-1)).obj K
              let hD := hdim.1
              let M := (dmStackDerivedPullback g.left T.theory.hM hQ).obj (U₀.pullback⟦(1 : ℤ)⟧)
              let p := q.left ≫ γ.left
              let s := T.theory.b
              ∃ (E : p ≫ s = q.left ≫ D.toBase)
                (F : RelativeDmCotangentPresentation (p ≫ s))
                (G : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q.left)
                (U : StackCotangentTransitivityForComposite p s hQ T.theory.hB hS G F)
                (V : StackCotangentTransitivityForComposite q.left D.toBase hQ hD hS R
                  (E ▸ F : RelativeDmCotangentPresentation (q.left ≫ D.toBase)))
                (W : StackCotangentTransitivityForComposite q.left γ.left hQ hD T.theory.hB R G)
                (j : M ≅ U.pullback⟦(1 : ℤ)⟧)
                (r : M ⟶ V.pullback⟦(1 : ℤ)⟧)
                (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
                F.base = schemeStackSmoothAtlas (Spec (.of ℂ)) ∧
                Nonempty (W.pullback ≅ ((DerivedCategory.singleFunctor _ 0).obj
                  ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L))⟦(1 : ℤ)⟧) ∧
                U.transitivity ≫ j.inv ≫ r =
                  relativeDmCotangentChangeBaseMap γ.left _ W.chartComparison hQ hD T.theory.hB ≫ V.transitivity ∧
                V.transitivity ≫ δ = W.transitivity ∧
                Triangle.mk (W.first ≫ U.transitivity ≫ j.inv) r δ ∈ distTriang (DerivedCategory (DifferentialStackModules Q.X)) := by
  obtain ⟨μ₁⟩ := T₁.exists_curveModel
  obtain ⟨μ₂⟩ := T₂.exists_curveModel
  obtain ⟨μ⟩ := T.exists_curveModel
  obtain ⟨γ, ⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c, hc⟩ := exists_gluedCell μ μ₁ μ₂ cut H e₁ e₂
  obtain ⟨N, hN⟩ := exists_nodeFamily hdim.1 ⟨eqToIso ((Over.w a₁).trans (Over.w γ).symm)⟩
    ⟨eqToIso ((Over.w a₂).trans (Over.w γ).symm)⟩ H
  exact ⟨μ,μ₁,μ₂,γ,H,c,N,hc,hN,bigJFixed_domain_triangle μ μ₁ μ₂ hdim hb cart H N hN U₁ π hπ
    q.left hQ hS hs U₀ hj g.left c⟩

end HodgeAtoms.Stack
