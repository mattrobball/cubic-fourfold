module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.geometric_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- Two maps over the prestable stack that agree at a test point with
the prescribed base cell have equal differentials on the base term there. -/
theorem bigJFixed_graph_equality
    {X B Z Q : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hZ : IsDeligneMumford Z)
    (hQ : IsDeligneMumford Q)
    {g : St X ⟶ St B} {h : St B ⟶ St (schemeStack S)}
    {G : RelativeDmCotangentPresentation g} {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (pr act : St Z ⟶ St X) (τ : St Q ⟶ St Z) (i : St Q ⟶ St X)
    (ep : τ ≫ pr ≅ i) (ea : τ ≫ act ≅ i) (c : pr ≫ g ≅ act ≫ g)
    (hc : (α_ τ pr g).inv ≫ ep.hom ▷ g = τ ◁ c.hom ≫ (α_ τ act g).inv ≫ ea.hom ▷ g)
    (z : St Z ⟶ St (schemeStack S)) (N : RelativeDmCotangentPresentation z)
    (cp : pr ≫ (g ≫ h) ≅ z ≫ 𝟙 _) (ca : act ≫ (g ≫ h) ≅ z ≫ 𝟙 _) :
    let F := dmStackDerivedPullback i hX hQ
    let R := dmStackDerivedPullback τ hZ hQ
    let e := dmEtaleDerivedTriangleComparison (X := Z) (S := X) (T := Q) pr τ i ep hZ hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := Z) (S := X) (T := Q) act τ i ea hZ hX hQ
    let K := J.cotangentObject hX hS
    let Dp := (RelativeDmCotangentDescent hX hZ hS hS _ z pr (𝟙 _) cp J N).val
    let Da := (RelativeDmCotangentDescent hX hZ hS hS _ z act (𝟙 _) ca J N).val
    F.map U.first ≫ e.inv.app K ≫ R.map Dp =
      F.map U.first ≫ d.inv.app K ≫ R.map Da := by
  intro F R e d K Dp Da
  obtain ⟨W,hW,p,q,b,s,w,σ,ρ,u,v,t,hp,hq⟩ :=
    bigJFixed_geometric_graph g hX hB pr act τ i ep ea c hc
  let x := g ≫ h
  let y := p ≫ x
  let pe := (ρ_ y).symm
  let qe := (α_ q g h).symm ≪≫ whiskerRightIso b.symm h ≪≫ (α_ p g h) ≪≫ pe
  obtain ⟨L,a,ha⟩ := bigJFixed_graph_factor hX hB hS hW U p q b pe qe
  let ce := (λ_ x) ≪≫ (ρ_ x).symm
  let se := (α_ s p x).symm ≪≫ whiskerRightIso σ x ≪≫ ce
  let we := (α_ w p x).symm ≪≫ whiskerRightIso u x ≪≫ cp
  let P := dmStackDerivedPullback p hX hW
  let A := dmStackDerivedPullback q hX hW
  let I := dmStackDerivedPullback (𝟙 (St X)) hX hX
  let H := dmStackDerivedPullback s hW hX
  let T := dmStackDerivedPullback w hW hZ
  let D := dmEtaleDerivedTriangleComparison (X := Z) (S := W) (T := Q) w τ (i.vcomp s) t hZ hW hQ ≪≫
    dmDerivedPullbackCompIso s i hW hX hQ
  let E := dmEtaleDerivedTriangleComparison (X := X) (S := X) (T := Q) (𝟙 (St X)) i i (ρ_ i) hX hX hQ
  let ps := dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := X) p s (𝟙 (St X)) σ hW hX hX
  let qs := dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := X) q s (𝟙 (St X)) ρ hW hX hX
  let pw := dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := Z) p w pr u hW hX hZ
  let qw := dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := Z) q w act v hW hX hZ
  have diag := bigJFixed_graph_diagonal (P := P) (Q := A) H I ps qs U.first _ _ a ha _ _
    (relativeDmCotangentIdentityDescent_isIso hX hS x J J)
    (bigJFixed_graph_paste hX hW hX hS s p (𝟙 _) σ pe se ce J L J)
    (bigJFixed_graph_paste hX hW hX hS s q (𝟙 _) ρ qe se ce J L J)
  have left := bigJFixed_graph_transport P H I T R F (dmStackDerivedPullback pr hX hZ)
    ps pw e E D U.first _ _ Dp (bigJFixed_graph_paste hX hW hZ hS w p pr u pe we cp J L N)
    (bigJFixed_graph_coherence hX hW hZ hQ p pr s w τ i σ u ep t hp K)
  have right := bigJFixed_graph_transport A H I T R F (dmStackDerivedPullback act hX hZ)
    qs qw d E D U.first _ _ Da (bigJFixed_graph_paste hX hW hZ hS w q act v qe we ca J L N)
    (bigJFixed_graph_coherence hX hW hZ hQ q act s w τ i ρ v ea t hq K)
  rw [left, right, diag]

end HodgeAtoms
