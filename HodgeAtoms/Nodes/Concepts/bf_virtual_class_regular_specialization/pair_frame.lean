module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pair_refinement
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_frame
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_pairFrame {k₀ : Type} [Field k₀]
    {Y' Y B B' : StackOver (Spec (.of k₀))} {n₀ : ℕ} {d : ℤ}
    (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' (d - n₀))
    (i : StackOver.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension n₀ i.left)
    (b : StackOver.Hom B Y) (j : StackOver.Hom B' B) (hj : IsClosedImmersion j.left)
    {X : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hB.1) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual) (c : RelativeConeEmbeddingChart p) (x : c.U)
    (U : c.U.Opens) (hxU : x ∈ U)
    (hx : StackPoints.ofScheme c.toTarget (c.i x) ∈ Set.range (stackPointsMap j.left))
    (hy : StackPoints.ofScheme (c.toTarget.vcomp b.left) (c.i x) ∈ Set.range (stackPointsMap i.left))
    (hfree : Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.neg.over (normalSheafChartEtaleObject c).object) ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.zero.over (normalSheafChartEtaleObject c).object)) :
    ∃ (W : RelativeConeEmbeddingChart p) (θ : W.point ⟶ c.point),
      IsAffine W.U ∧ IsAffine W.P ∧ x ∈ Set.range θ.base ∧ Set.range θ.base ⊆ U ∧
      (IsIntegral W.P ∧
      (∃ (C : Scheme.{0}) (k : C ⟶ W.P) (m : StackInGroupoids.Hom (schemeStack C) B'.X),
        IsIntegral C ∧ AlgebraicGeometry.IsClosedImmersion k ∧
        IsTwoCartesian m (schemeStackMap k) j.left W.toTarget) ∧
      ∃ (T : Over (Spec (.of k₀))) (t : StackOver.Hom (schemeOverStack T) Y)
        (U : Scheme.{0}) (k : U ⟶ T.left) (q : StackInGroupoids.Hom (schemeStack U) Y'.X)
        (r : W.P ⟶ T.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t.left) (W.toTarget.vcomp b.left)) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t.left ∧
        ∃ hT : IsAffine T.left, ∃ v : Fin n₀ → Γ(T.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v)) ∧
      (∃ (n : ℕ) (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op W.point)),
        IsConormalFrame hX hB.1 A P.differential (P.iso.hom ≫ m) N dualIso W w s) ∧
      let Z := (normalSheafChartEtaleObject W).object
      let R := structureSheafCommRing X.toSchPseudofunctor
      ∃ (k : ℕ)
        (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin k → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _ := by
  let := c.isClosedImmersion
  obtain ⟨T,ho,he⟩ := c.i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let V : c.P.Opens := ⟨T,ho⟩
  have hv : c.i x ∈ V := show x ∈ c.i ⁻¹' T from he.symm ▸ hxU
  let GoodP := fun (H : Scheme.{0}) (r₀ : H ⟶ c.P) =>
    Set.range r₀ ⊆ V ∧
      IsIntegral H ∧
      (∃ (C : Scheme.{0}) (k : C ⟶ H) (m : StackInGroupoids.Hom (schemeStack C) B'.X),
        IsIntegral C ∧ AlgebraicGeometry.IsClosedImmersion k ∧
        IsTwoCartesian m (schemeStackMap k) j.left ((schemeStackMap r₀).vcomp c.toTarget)) ∧
      ∃ (T : Over (Spec (.of k₀))) (t : StackOver.Hom (schemeOverStack T) Y)
        (U : Scheme.{0}) (k : U ⟶ T.left) (q : StackInGroupoids.Hom (schemeStack U) Y'.X)
        (r : H ⟶ T.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t.left) ((schemeStackMap r₀).vcomp (c.toTarget.vcomp b.left))) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t.left ∧
        ∃ hT : IsAffine T.left, ∃ v : Fin n₀ → Γ(T.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v)
  obtain ⟨W,θ,sq,hW,hP,_,hy',eq,⟨hr,hI,⟨C,k,m',hC,hk,hs⟩,D,t,L,l,q,r,⟨er⟩,ht,hc,hl,hD,v,hh⟩,fr,sp⟩ :=
    regularSpecialization_chosenFrame hX hB.1 A P m N dualIso c x GoodP
      (regularSpecialization_pairRefinement hY hB hB' i hi b j hj c.toTarget c.smooth
        (c.i x) hx hy V hv) hfree
  let e : @Iso _ Pseudofunctor.StrongTrans.homCategory W.toTarget
      ((schemeStackMap sq.r).vcomp c.toTarget) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) W.toTarget).symm ≪≫ sq.c₂
  refine ⟨W,θ,hW,hP,hy',?_,⟨hI,⟨C,k,m',hC,hk,isTwoCartesian_of_iso_bottom e.symm hs⟩,
    D,t,L,l,q,r,?_,ht,hc,hl,hD,v,hh⟩,fr,sp⟩
  · rw [eq]
    rintro _ ⟨z,rfl⟩
    change sq.h z ∈ (U : Set c.U)
    rw [← he]
    exact hr ⟨W.i z, congrArg (fun f : W.U ⟶ c.P => f z) sq.isPullback.w⟩
  · exact ⟨er ≪≫ (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e.symm b.left⟩
end HodgeAtoms.Stack
