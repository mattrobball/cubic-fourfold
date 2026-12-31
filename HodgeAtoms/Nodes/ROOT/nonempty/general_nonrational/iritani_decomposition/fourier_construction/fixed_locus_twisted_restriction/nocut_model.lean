module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_nocut_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_retract
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option backward.isDefEq.respectTransparency false
/-- Construct the no-arm input from a single global relative splitting and
an absolute splitting only on the ordering chart. The central comparison
uses the identity on the target of the proper equivalence. -/
theorem bigJFixed_nocut_model
    {X U : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hB : SmoothAlgebraicStackOfDimension pt 0) {r₁ r₀ : ℕ}
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom U Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (F : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    {Q C : StackOver S₀} {c : ℤ} {s₁ s₀ : ℕ}
    (hQ : IsSeparatedDMFiniteType Q)
    (e : StackOver.Hom X Q) (ee : e.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hQ e)
    (hC : SmoothAlgebraicStackOfDimension C c) (q : StackOver.Hom Q C)
    (G : RelativePerfectObstructionTheory (X := Q.X) (Y := C.X) q.left hQ.1 hC.1)
    (J : BehrendFantechiConeWitness hQ hC q G s₁ s₀)
    (hk : κ = c + (s₀ : ℤ) - s₁)
    (model : chowProperPushforward ℂ _ hX hQ e hp (rationalChowReindex hk A) =
      behrendFantechiVirtualClass hQ hC q G J)
    (_x : GeometricPoint U.X)
    (p : StackOver.Hom U pt)
    (_e₀ : (l.left ≫ z.left : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))

    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (u : StackInGroupoids.Hom Z C.X) (p₀ : StackInGroupoids.Hom Z (schemeStack S₀))
    (hu : p₀ = u.vcomp C.toBase)
    (R : RelativePerfectObstructionTheory (X := Z) (Y := C.X) u hZ hC.1)
    (J₀ : RelativeDmCotangentPresentation p₀)
    (V₀ : StackCotangentTransitivityForComposite (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase hZ hC.1 hB.1 R.presentation (hu ▸ J₀))
    (A₀ : StableMapAbsoluteObstructionTheory (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase p₀ hu hZ hC.1 hB.1 R J₀ V₀)
    (_hj₀ : J₀.base = schemeStackSmoothAtlas S₀)
    {N : DerivedCategory (DifferentialStackModules Z)}
    (_hm : PerfectAmplitudeComplex Z hZ N)
    (e₁ : N ≅ A₀.homotopyFiber.fiber)
    (r : N ⟶ J₀.cotangentObject hZ hB.1)
    (_hr : HEq r (e₁.hom ≫ A₀.morphism))
    (τ : StackInGroupoids.Hom U.X Z)
    {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T)
    (pr act : StackInGroupoids.Hom T Z)
    (i : StackInGroupoids.Hom Q.X T) (t : StackInGroupoids.Hom Q.X Z)
    (ep : Cell(Q.X,Z;i.vcomp pr,t)) (ea : Cell(Q.X,Z;i.vcomp act,t))
    (k : StackInGroupoids.Hom U.X T)
    (jp : Cell(U.X,Z;k.vcomp pr,τ)) (ja : Cell(U.X,Z;k.vcomp act,τ))
    (ct : Cell(U.X,Z;(j.left.vcomp e.left).vcomp t,τ))
    (lift : ∀ (w : StackInGroupoids.Hom U.X Q.X) (b : Cell(U.X,Z;w.vcomp t,τ)),
      ∃ α : Cell(U.X,T;k,w.vcomp i),
        jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α pr ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) w i pr ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ b ∧
        ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α act ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) w i act ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ b)
    (base : Cell(Q.X,C.X;t.vcomp u,q.left.vcomp (𝟙 C.X.toSchPseudofunctor)))
    (δ : (dmStackDerivedPullback pr hZ hT).obj N ≅ (dmStackDerivedPullback act hZ hT).obj N) :
    let H := dmStackDerivedPullback t hZ hQ.1
    let V := dmStackDerivedPullback τ hZ hU.1
    let L := dmStackDerivedPullback l.left hY.1 hU.1
    let y := e₁.hom ≫ A₀.homotopyFiber.inclusion
    let d₀ := ((dmEtaleDerivedTriangleComparison pr i t ep hT hZ hQ.1).inv.app N ≫
      (dmStackDerivedPullback i hT hQ.1).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison act i t ea hT hZ hQ.1).hom.app N) - 𝟙 _
    let d₁ := ((dmEtaleDerivedTriangleComparison pr k τ jp hT hZ hU.1).inv.app N ≫
      (dmStackDerivedPullback k hT hU.1).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison act k τ ja hT hZ hU.1).hom.app N) - 𝟙 _
    ∀ {O : D[Q.X]} (D : Retract O (H.obj (DerivedCategory.Q.obj R.resolution)))
      (d : H.obj (DerivedCategory.Q.obj R.resolution) ⟶ H.obj (DerivedCategory.Q.obj R.resolution))
      (a : DerivedCategory.Q.obj G.resolution ≅ O),
      H.map R.morphism ≫ (RelativeDmCotangentDescent hZ hQ.1 hC.1 hC.1 u q.left t (𝟙 _) base
        R.presentation G.presentation).val = D.r ≫ a.inv ≫ G.morphism →
      D.i ≫ d = 0 → d ≫ D.r = 0 → IsIso (d + D.r ≫ D.i) →
      d₀ ≫ H.map y = H.map y ≫ d →
    ∀ (P : Retract (L.obj (DerivedCategory.Q.obj F.resolution)) (V.obj N)),
      P.i ≫ d₁ = 0 → d₁ ≫ P.r = 0 → IsIso (d₁ + P.r ≫ P.i) →
    let B := (hu ▸ J₀ : RelativeDmCotangentPresentation (u.vcomp C.toBase)).cotangentObject hZ hB.1
    ∀ m : V.obj B ⟶ V.obj B,
      d₁ ≫ V.map (e₁.hom ≫ A₀.morphism) = V.map (e₁.hom ≫ A₀.morphism) ≫ m →
      V.map V₀.first ≫ m = 0 →
      BigJFixedNocutInput hX hU j hj A hB hY z l I v hv hs rep split F HG flat pure := by
  intro H V L y d₀ d₁ O D d a hR hi hd hiso hy P h₁ h₂ h₃ B m hm hm₀
  let f := 𝟙 Q.toOver
  have ef : f.left.IsFiberwiseEquiv := by
    apply StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_left ee
    exact Eq.mpr (congrArg (StackInGroupoids.Hom.IsFiberwiseEquiv (X := X.X) (Y := Q.X))
      (Category.comp_id (obj := StackInGroupoids.{0}) e.left)) ee
  refine ⟨fun goal use => use hQ hQ e f ee ef hp (dmStackProperIdentity Q hQ) hC q G J hk ?_
    _x p _e₀ hZ u p₀ hu R J₀ V₀ A₀ _hj₀ _hm e₁ r _hr τ ?_⟩
  · rw [model, (chowProperPushforward_id ℂ _ hQ).2]
    rfl
  intro w hw _
  let b := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) w.left).symm ≪≫ hw.some
  let bc := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b t ≪≫ ct
  obtain ⟨α,hp',ha⟩ := lift w.left bc
  let g : StackOver.Hom U C := Over.homMk (w.left.vcomp q.left) ((Category.assoc (obj := StackInGroupoids.{0}) w.left q.left C.toBase).trans ((congrArg (Pseudofunctor.StrongTrans.vcomp w.left) (Over.w q)).trans (Over.w w)))
  let cf := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left).symm
  obtain ⟨c₀,D',ho,hcot⟩ := bigJFixed_chart_retract hZ hT hQ.1 hU.1 pr act i t ep ea w.left k τ bc
    α jp ja hp' ha hC.1 u q.left g.left base cf R G δ y D d a hR hi hd hiso hy P h₁ h₂ h₃
  have eq : p.left = g.left.vcomp C.toBase :=
    (Category.comp_id (obj := StackInGroupoids.{0}) p.left).symm.trans ((Over.w p).trans (Over.w g).symm)
  refine ⟨g,cf,eq,c₀,?_,P,D',ho,?_,hcot⟩
  · exact (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ (eqToIso hu)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) τ u C.toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (c₀ ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left) C.toBase ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp C.toBase)).symm
  · exact bigJFixed_domain_pullback C.toBase hZ hU.1 hC.1 hB.1 hC.2.1 τ hu R J₀ V₀ A₀ _hm e₁
      P D' ho d₁ h₁ h₃ m hm hm₀
end HodgeAtoms.Stack
