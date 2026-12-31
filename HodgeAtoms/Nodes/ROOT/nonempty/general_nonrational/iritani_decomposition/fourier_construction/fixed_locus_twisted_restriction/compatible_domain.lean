module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.compatible_uncut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descent_clutch
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_triangle
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_matching
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_chart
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
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- The domain normalization triangle of an ordered cut on the matching
stack. Its first object is the ordinary pullback of the smoothing
conormal in degree minus one. Both boundary identities are retained. -/
theorem bigJFixed_compatible_domain
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    {b : ℤ} (hdim : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {hM : IsDeligneMumford M(Y,k,β).X} (U₁ : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U₁,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U₁.π)
    {Q : StackInGroupoids.{0}} (q : Q.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
    (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (hs : IsSmoothOver ⟨T.B, T.theory.b⟩)
    {J : RelativeDmCotangentPresentation (T.p.vcomp T.theory.b)}
    (U₀ : StackCotangentTransitivityForComposite T.p T.theory.b T.theory.hM T.theory.hB hS
      T.theory.pot.presentation J)
    (hj : J.base = schemeStackSmoothAtlas (Spec (.of ℂ)))
    (τ : StackInGroupoids.Hom Q (stableMapDMRealization Y k β).X)
    (c : (τ ≫ T.p : Q.toSchPseudofunctor ⟶ T.B.toSchPseudofunctor) ≅ q ≫ γ.left) :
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
            ∃ (z : StackInGroupoids.Hom Q P)
              (B : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left)),
              Nonempty (Cell(Q,D.X;z.vcomp p,q)) ∧
              Nonempty (Cell(Q,A.base.X;z.vcomp (v.vcomp A.family.left),τ.vcomp A.toBase.left)) ∧
              let K := B.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
              let L := (DerivedCategory.homologyFunctor _ (-1)).obj K
              let hD := hdim.1
              let M := (dmStackDerivedPullback τ T.theory.hM hQ).obj (U₀.pullback⟦(1 : ℤ)⟧)
              let p := q ≫ γ.left
              let s := T.theory.b
              ∃ (E : p ≫ s = q ≫ D.toBase)
                (F : RelativeDmCotangentPresentation (p ≫ s))
                (G : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q)
                (U : StackCotangentTransitivityForComposite p s hQ T.theory.hB hS G F)
                (V : StackCotangentTransitivityForComposite q D.toBase hQ hD hS R
                  (E ▸ F : RelativeDmCotangentPresentation (q ≫ D.toBase)))
                (W : StackCotangentTransitivityForComposite q γ.left hQ hD T.theory.hB R G)
                (j : M ≅ U.pullback⟦(1 : ℤ)⟧)
                (r : M ⟶ V.pullback⟦(1 : ℤ)⟧)
                (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
                F.base = schemeStackSmoothAtlas (Spec (.of ℂ)) ∧
                Nonempty (W.pullback ≅ ((DerivedCategory.singleFunctor _ 0).obj
                  ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L))⟦(1 : ℤ)⟧) ∧
                U.transitivity ≫ j.inv ≫ r =
                  relativeDmCotangentChangeBaseMap γ.left _ W.chartComparison hQ hD T.theory.hB ≫ V.transitivity ∧
                (dmStackDerivedPullback τ T.theory.hM hQ).map U₀.transitivity ≫ r =
                  (RelativeDmCotangentDescent T.theory.hM hQ T.theory.hB hD T.p q τ γ.left c
                    T.theory.pot.presentation R).val ≫ V.transitivity ∧
                V.transitivity ≫ δ = W.transitivity ∧
                Triangle.mk (W.first ≫ U.transitivity ≫ j.inv) r δ ∈ distTriang (DerivedCategory (DifferentialStackModules Q)) := by
  obtain ⟨A,h₀,X,n,b₀,sm,het,κ,h,hκ,sq,⟨tot⟩,x,y,hx,hy,⟨c₀⟩,hc⟩ :=
    bigJFixed_ordered_cartesian μ μ₁ μ₂ hdim hb cart H N gl U₁ π hπ
  obtain ⟨d,hd,hdc⟩ := hc c₀
  have car := isTwoCartesian_swap (isTwoCartesian_of_withCell hd)
  have hk : IsTwoCartesian π.left κ.left T.p T.q := by rw [hπ]; exact hκ
  obtain ⟨z,⟨zt⟩,⟨zp⟩⟩ := bigJFixed_clutching_lift car hk sq A.cartesian tot
    node(N,γ,T) c₀ τ q c
  obtain ⟨a⟩ := A.baseDM.1.isAlgebraicStack.nonempty_smoothAtlas
  let B := RelativeDmCotangentPresentation.ofSmoothAtlas (f := A.inc.left.vcomp A.family.left)
    A.nodesDM.1 A.baseDM.1.isAlgebraicStack a
  refine ⟨A,h₀,X,n,b₀,sm,het,κ,h,hκ,sq,⟨tot⟩,x,y,hx,hy,c₀,d,hd,hdc,z,B,⟨zp⟩,⟨zt⟩,?_⟩
  intro K L hD M p s
  let i : D.X.toSchPseudofunctor ⟶ T.B.toSchPseudofunctor := γ.left
  let t : D.X.toSchPseudofunctor ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor := D.toBase
  have hγ : i ≫ s ≅ t := eqToIso (show i ≫ s = t from Over.w γ)
  have E : p ≫ s = q ≫ D.toBase :=
    hom_schemeStack_eq_of_iso (X := Q) (Bicategory.associator (B := SchPseudofunctor.{0}) q γ.left s ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q hγ)
  obtain ⟨G,F,U,hG,hF,j,hjmap⟩ := bigJFixed_compatible_uncut (f := p)
    s T.theory.hM hQ T.theory.hB hS hs τ U₀ hj
    (c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm)
  obtain ⟨P,hP⟩ := (bigJFixed_clutching_presentation μ μ₁ μ₂ cart H hD).2 G.base
  obtain ⟨R,W,hW⟩ := bigJFixed_smoothing_matching A B hQ hD T.theory.hB car sm het
    z zp G P hP.symm
  obtain ⟨V,r,δ,hr,hδ,htri⟩ := bigJFixed_prescribed_triangle hQ T.theory.hB hD hS
    q γ.left s D.toBase E F G U R W hF hγ
  refine ⟨E,F,G,R,U,V,W,j,j.hom ≫ r,δ,hF,hW,?_,?_,hδ,?_⟩
  · rw [j.inv_hom_id_assoc, hr]
  · rw [← Category.assoc, hjmap, Category.assoc, hr, ← Category.assoc]
    exact congrArg (fun f => f ≫ V.transitivity) (bigJFixed_descent_clutch T.theory.hM hQ T.theory.hB hD T.p q γ.left τ c
        T.theory.pot.presentation G R W.chartComparison)
  · refine isomorphic_distinguished _ htri _ (Triangle.isoMk _ _ (Iso.refl _) j (Iso.refl _) ?_ ?_ ?_)
    · simp
    · simp
    · simp

end HodgeAtoms.Stack
