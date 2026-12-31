module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.compatible_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_matching
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_chart

import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_node_class_steps

public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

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


open Opposite CategoryTheory.Bicategory TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory ZeroObject
local notation "Ground" => Spec (CommRingCat.of ℂ)
attribute [local irreducible] stackFiniteLocallyFree_toEtale

variable {Q : StackOver Ground} (hQ : IsDeligneMumford Q.X)
    (g : StackOver.Hom Q M(Y,k,β)) (q : StackOver.Hom Q D)
    (c : Cell(Q.X,T.B;g.left.vcomp T.p,q.left.vcomp γ.left))
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (hdim : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)))
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    (pt : Over.mk (𝟙 Ground) ⟶ (splitTorusOver Ground (ULift.{0} (Fin 1))).X)
    (hpt : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map pt.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (η : Cell(Q.X,D.X;q.left,q.left))
    {x₁ : StackInGroupoids.Hom Q.X T₁.B} {x₂ : StackInGroupoids.Hom Q.X T₂.B}
    (e₁ : Cell(Q.X,T₁.B;x₁,q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X,T₂.B;x₂,q.left.vcomp a₂.left))
    (η₁ : Cell(Q.X,T₁.B;x₁,x₁)) (η₂ : Cell(Q.X,T₂.B;x₂,x₂))
    (he₁ : e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = η₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = η₂ ≪≫ e₂)
    (A₁ A₂ : StackFiniteLocallyFreeModule Q.X) (κ : Fin 1 →₀ ℤ)
    (s₁' : BigJFixedSurvivor x₁ η₁ μ₁.b i₁ A₁ (fun _ _ => 1))
    (s₂' : BigJFixedSurvivor x₂ η₂ μ₂.b i₂ A₂ (fun R u =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap pt.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ)))

include c cart H gl hpt he₁ he₂ s₁' s₂' in
seal stableMapDMRealization in
/-- Choose the two transitivity triangles over the bases of the
uncut curve and the cut curve simultaneously with the smoothing
transition. Keep the absolute boundary square for the trivial weight. -/
theorem bigJFixed_joint_transition :
    let p : Q.X.toSchPseudofunctor ⟶ T.B.toSchPseudofunctor := q.left.vcomp γ.left
    let s : T.B.toSchPseudofunctor ⟶ (schemeStack Ground).toSchPseudofunctor := T.theory.b
    let hD := hdim.1
    let hB := T.theory.hB
    let hS := (algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj Ground)).isAlgebraicStack
    let V₀ := fun (M : StackFiniteLocallyFreeModule Q.X) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    ∃ (E : p ≫ s = q.left ≫ D.toBase)
      (F : RelativeDmCotangentPresentation (p ≫ s))
      (G : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q.left)
      (U : StackCotangentTransitivityForComposite p s hQ hB hS G F)
      (V : StackCotangentTransitivityForComposite q.left D.toBase hQ hD hS R
        (E ▸ F : RelativeDmCotangentPresentation (q.left ≫ D.toBase)))
      (W : StackCotangentTransitivityForComposite q.left γ.left hQ hD hB R G)
      (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧),
      F.base = schemeStackSmoothAtlas Ground ∧
      (E ▸ F : RelativeDmCotangentPresentation (q.left ≫ D.toBase)).base = schemeStackSmoothAtlas Ground ∧
      (∃ eF : F.cotangentObject hQ hS = (E ▸ F :
          RelativeDmCotangentPresentation (q.left ≫ D.toBase)).cotangentObject hQ hS,
        r ≫ V.middle = U.middle ≫ (eqToHom eF)⟦(1 : ℤ)⟧') ∧
    bigJFixed_domain_transition (Q := Q.X) (I := Fin 1 →₀ ℤ)
      (fun ι X => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) ι) X)
      (fun ι => ((DerivedCategory.singleFunctor _ 0).obj
        (if ι = κ then V₀ A₁ ⊗ V₀ A₂ else 0))⟦(1 : ℤ)⟧)
      U.transitivity (bigJFixed_loop_map (X := Q.X) (C := T.B) (D := T.B)
        (p := p) (q := p) hQ hB hB (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p) ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) G G)
      V.transitivity (bigJFixed_loop_map (X := Q.X) (C := D.X) (D := D.X)
        (p := q.left) (q := q.left) hQ hD hD (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left) ≪≫ η ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q.left).symm) R R)
      (relativeDmCotangentChangeBaseMap γ.left _ W.chartComparison hQ hD hB) r := by
  intro p s hD hB hS V₀
  have hb : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + 2 = (k : ℤ) - 2 := by
    have := oneNodeMarks_card e
    omega
  let U₁ := chosenStableMapMarkedCotangentPresentation Y k β T.theory.hM
  let π : StackOver.Hom curve(U₁,M(Y,k,β)) M(Y,k,β) := Over.homMk U₁.π rfl
  obtain ⟨A,h₀,X,n,b₀,sm,het,bκ,h,hκ,sq,⟨tot⟩,x,y,hx,hy,⟨c₀⟩,hc⟩ :=
    bigJFixed_ordered_cartesian μ μ₁ μ₂ hdim hb cart H N gl U₁ π rfl
  obtain ⟨d,hd,hdc⟩ := hc c₀
  have car := isTwoCartesian_swap (isTwoCartesian_of_withCell hd)
  have hk : IsTwoCartesian π.left bκ.left T.p T.q := hκ
  obtain ⟨z,⟨zt⟩,⟨zp⟩⟩ := bigJFixed_clutching_lift car hk sq A.cartesian tot
    node(N,γ,T) c₀ g.left q.left c
  obtain ⟨a⟩ := A.baseDM.1.isAlgebraicStack.nonempty_smoothAtlas
  let B := RelativeDmCotangentPresentation.ofSmoothAtlas (f := A.inc.left.vcomp A.family.left)
    A.nodesDM.1 A.baseDM.1.isAlgebraicStack a
  let i : D.X.toSchPseudofunctor ⟶ T.B.toSchPseudofunctor := γ.left
  let t : D.X.toSchPseudofunctor ⟶ (schemeStack Ground).toSchPseudofunctor := D.toBase
  have hγ : i ≫ s ≅ t := eqToIso (show i ≫ s = t from Over.w γ)
  have E : p ≫ s = q.left ≫ D.toBase :=
    hom_schemeStack_eq_of_iso (X := Q.X)
      (Bicategory.associator (B := SchPseudofunctor.{0}) q.left γ.left s ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left hγ)
  obtain ⟨aG⟩ := T.theory.hB.nonempty_smoothAtlas
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hQ hB aG
  obtain ⟨F,hF,⟨U⟩⟩ := bigJFixed_evaluation_transitivity hQ hB hS p s aG
  obtain ⟨P,hP⟩ := (bigJFixed_clutching_presentation μ μ₁ μ₂ cart H hD).2 G.base
  obtain ⟨R,W,hW⟩ := bigJFixed_smoothing_matching A B hQ hD T.theory.hB car sm het
    z zp G P hP.symm
  obtain ⟨V,eF,r,δ,hr,hmid,_,htri⟩ := bigJFixed_prescribed_triangle_middle hQ hB hD hS
    q.left γ.left s D.toBase E F G U R W hF hγ
  refine ⟨E,F,G,R,U,V,W,r,hF,?_,⟨eF,hmid⟩,?_⟩
  · have aux {f f' : StackInGroupoids.Hom Q.X (schemeStack Ground)} (e : f = f')
        (M : RelativeDmCotangentPresentation f) :
        (e ▸ M : RelativeDmCotangentPresentation f').base = M.base := by cases e; rfl
    exact (aux E F).trans hF
  obtain ⟨w⟩ := hW
  exact bigJFixed_survivor_transition (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel)
    (m₂ := μ₂.toCurveStackModel) N H gl A het z zp hy sm hQ hB η G hD R W B pt hpt
    e₁ e₂ η₁ η₂ he₁ he₂ A₁ A₂ κ s₁' s₂' x hS s D.toBase T.theory.hB_dim.2.1 hdim.2.1
    F U _ V w r δ hr htri

end HodgeAtoms.Stack
