module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_theory
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- Pull the absolute fixed obstruction theory back along a finite cover split
on an étale atlas, with the cotangent presentation and transitivity triangle
for a prescribed smooth atlas of the product of prestable bases. -/
theorem bigJFixed_split_theory {B D Z₀ : StackOver S₀} {t : ℤ} {m₁ m₀ : ℕ}
    (hB : IsSeparatedDMFiniteType B) (hD : SmoothAlgebraicStackOfDimension D t)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (H₀ : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ m₁ m₀)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Z₀.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (R : SpaceRep f₀.left v)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk R.toBase))
    (q : StackOver.Hom B D) (a : SmoothAtlas D.X.toSchPseudofunctor) :
    let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := q.left) hB.1 hD.1 a
    ∃ (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
      (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
      (_HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
      (_Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
        q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
      (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
      F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀ ∧
      F.presentation.base = schemeStackSmoothAtlas S₀ := by
  intro P₀
  let p : StackOver.Hom B pt₀ := Over.homMk (q.left.vcomp D.toBase)
    ((Category.comp_id _).trans (Over.w q))
  have e : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)) := by
    have hp : p₀.left = Z₀.toBase := (Category.comp_id _).symm.trans (Over.w p₀)
    exact eqToIso ((congrArg (fun f => f₀.left.vcomp f) hp).trans
      ((Over.w f₀).trans (Over.w p).symm))
  obtain ⟨J,hJ,⟨Tr⟩⟩ := bigJFixed_evaluation_transitivity hB.1 hD.1 hpt.1 q.left D.toBase a
  obtain ⟨F,hr,hc,_,⟨H⟩⟩ := bigJFixed_ordered_theory p₀ p f₀ I v hv hs R hR e hZ₀ hB hpt F₀ H₀ J
  refine ⟨p,rfl,F,H,?_,e,hc,?_⟩
  · exact hr.symm ▸ Tr
  · rw [hr]
    exact hJ

end HodgeAtoms.Stack
