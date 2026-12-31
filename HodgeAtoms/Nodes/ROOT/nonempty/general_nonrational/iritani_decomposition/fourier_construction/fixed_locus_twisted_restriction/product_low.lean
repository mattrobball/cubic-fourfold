module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.low_tower

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.low_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_tower

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- In degrees zero and minus one the two product projections
supply the cotangent comparison for a product obstruction theory. -/
theorem bigJFixed_product_low {K : Type} [Field K]
    {W X Y A B D : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (hA : IsAlgebraicStack A.X) (hB : IsAlgebraicStack B.X) (hD : IsAlgebraicStack D.X)
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left)
    (P : RelativeDmCotangentPresentation p.left) (Q : RelativeDmCotangentPresentation q.left)
    (L : RelativeDmCotangentPresentation k.left) :
    let α := (RelativeDmCotangentDescent hX hW hA hD p.left k.left x.left u.left e P L).val
    let β := (RelativeDmCotangentDescent hY hW hB hD q.left k.left y.left v.left f Q L).val
    IsIso ((homologyFunctor _ 0).map (biprod.desc α β)) ∧
      Epi ((homologyFunctor _ (-1)).map (biprod.desc α β)) := by
  obtain ⟨C,hC,c,h,g,η,gx,gk,hc,he,hq⟩ := bigJFixed_middle_product hX.isAlgebraicStack
    hA hD x y xy u v uv p q k e f
  obtain ⟨R,⟨H⟩⟩ := bigJFixed_middle_dm hX hA hD hc P
  obtain ⟨G,F,T,hv,rfl⟩ := bigJFixed_chart_tower hW hC hD g h R
  obtain ⟨i,hi,h₀,h₁⟩ := bigJFixed_tower_first hW hX hA hC hD hc g P G F T hv H
  let e₀ := (α_ g c p.left) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u.left).symm
  let f₀ : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ (g ≫ h) ≫ v.left :=
    f ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) gk.symm v.left
  obtain ⟨a,b⟩ := bigJFixed_low_tower hW hY hC hD hB g h y.left q.left v.left
    f₀ Q G F T (hq f₀) _ i hi h₀ h₁
  exact bigJFixed_low_transport hW hX hY hA hB hD p.left q.left (g ≫ h) k.left
    (g ≫ c) x.left y.left u.left v.left e₀ f₀ e f gx gk
    (by simpa only [e₀,Iso.trans_hom,Bicategory.whiskerLeftIso_hom,Iso.symm_hom,
      Category.assoc] using he)
    (by simp [f₀,← Bicategory.comp_whiskerRight]) P Q F L a b

end HodgeAtoms
