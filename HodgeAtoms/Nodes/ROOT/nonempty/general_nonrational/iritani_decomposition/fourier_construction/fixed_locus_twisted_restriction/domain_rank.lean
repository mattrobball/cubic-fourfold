module
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_geometry

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The dimension correction in a triangle ending in the shifted domain
term persists after arbitrary pullback to a pointed DM stack. -/
theorem bigJFixed_domain_rank
    {X : StackInGroupoids.{0}} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom X B.X)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp B.toBase))
    (trans : StackCotangentTransitivityForComposite g B.toBase hX hB hS pG pF)
    (hj : pF.base = schemeStackSmoothAtlas _)
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (τ : StackInGroupoids.Hom Y X)
    (x : GeometricPoint Y)
    (E G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ℤ)
    (φ : DerivedCategory.Q.obj G ⟶ (dmStackDerivedPullback τ hX hY).obj (trans.pullback⟦(1 : ℤ)⟧)) (A : HomotopyFiberOfMorphism φ)
    (e : Nonempty (DerivedCategory.Q.obj E ≅ A.fiber)) (r₁ r₀ s₁ s₀ : ℕ)
    (hE : E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X 0)) r₀)
    (hG : G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (G.X (-1))) s₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (G.X 0)) s₀) :
    (r₀ : ℤ) - r₁ = ((s₀ : ℤ) - s₁) + d := by
  let f := τ.vcomp g
  let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  let w : (τ ≫ (g.vcomp B.toBase) : Y.toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor) ≅
      (f.vcomp B.toBase) ≫ 𝟙 _ := (Bicategory.associator (B := SchPseudofunctor.{0}) τ g B.toBase).symm ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (f.vcomp B.toBase)).symm
  obtain ⟨F,K,V,hk,P,ha,hp,he,_⟩ := bigJFixed_uncut_geometry (f := f) B.toBase hX hY hB hS
    τ trans hj c w
  obtain ⟨j⟩ := bigJFixed_uncut_pullback B.toBase hX hY hB hS hsm.2.1 τ trans V hj hk P ha hp he
  have tri : Triangle.mk A.inclusion (φ ≫ j.hom) (j.inv ≫ A.out) ∈ distTriang _ :=
    isomorphic_distinguished _ A.distinguished _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) j.symm (by simp) (by simp) (by simp))
  exact rank_sub_eq_of_homotopyFiber hsm f hY hB hS F K V x E G _ ⟨_,_,_,tri⟩ e
    r₁ r₀ s₁ s₀ hE hG

end HodgeAtoms.Stack
