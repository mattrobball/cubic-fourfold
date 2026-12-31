module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_composite
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] ringedToposTotalLeftPullback unboundedTotalDirectImage
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- Pull back a source triangle to an arbitrary DM stack over the same
smooth base. Choose both presentations compatibly, obtaining the square
on change of base as well as the square on connecting morphisms. -/
theorem bigJFixed_compatible_source
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor)
    (w : (τ ≫ (g.vcomp h) : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    {M N : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M) (hn : PerfectAmplitudeComplex X hX N)
    (r : M ⟶ J.cotangentObject hX hS) (z : N ⟶ G.cotangentObject hX hB)
    (o : M ⟶ N) (v : U.pullback⟦(1 : ℤ)⟧ ⟶ M⟦(1 : ℤ)⟧)
    (ht : Triangle.mk o (z ≫ U.transitivity) v ∈ distTriang _)
    (hv : v ≫ r⟦(1 : ℤ)⟧' = -U.first⟦(1 : ℤ)⟧') :
    let H := dmStackDerivedPullback τ hX hY
    ∃ (F : RelativeDmCotangentPresentation f) (K : RelativeDmCotangentPresentation (f.vcomp h))
      (V : StackCotangentTransitivityForComposite f h hY hB hS F K),
      K.base = schemeStackSmoothAtlas S ∧
      let m := (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val
      let n := (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val
      H.map (relativeDmCotangentChangeBaseMap h _ U.chartComparison hX hB hS) ≫ m =
        n ≫ relativeDmCotangentChangeBaseMap h _ V.chartComparison hY hB hS ∧
      ∃ j : V.pullback⟦(1 : ℤ)⟧ ⟶ (H.obj M)⟦(1 : ℤ)⟧,
        Triangle.mk (H.map o) ((H.map z ≫ m) ≫ V.transitivity) j ∈ distTriang _ ∧
        j ≫ (H.map r ≫ n)⟦(1 : ℤ)⟧' = -V.first⟦(1 : ℤ)⟧' := by
  obtain ⟨F,K,V,hk,P,ha,hp,he,A,hA,hcomp⟩ := bigJFixed_uncut_geometry h hX hY hB hS τ U hj c w
  refine ⟨F,K,V,hk,?_,?_⟩
  · exact relativeDmCotangentChangeBaseMap_baseChange_square hX hY hB hB hS hS
      (g.vcomp h) (f.vcomp h) g f h h _ _ τ (𝟙 _) (𝟙 _)
      ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h).trans
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h).symm)
      c w J K G F U.chartComparison V.chartComparison
  let n := (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val
  let idCell := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).trans
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have hd := (relativeDmCotangent_pasting hX hY hY hB hB hB τ (𝟙 _) (𝟙 _) (𝟙 _) c idCell G F F).2.2 P
  rw [hd, P.cotangentMap_def hX hY hB hB]
  exact bigJFixed_uncut_source h hX hY hB hS hs τ U V hj hk P ha hp hm hn r z o v ht hv he n
    (bigJFixed_absolute_composite h hX hY hB hS τ U V hj hk P ha hp he A hA hcomp)

end HodgeAtoms.Stack
