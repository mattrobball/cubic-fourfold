module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_shift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.cotangent_object_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X

/-- In étale coordinates on both the node locus and the base, the relative
cotangent complex restricts to the shifted kernel of the chart differential. -/
theorem bigJFixed_smoothing_etale {N B : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hB : IsAlgebraicStack B)
    (v : StackInGroupoids.Hom N B) (E : RelativeDmCotangentPresentation v)
    {X Y S : Scheme.{0}} (i : X ⟶ Y) (p : Y ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] [Smooth p] [Smooth (i ≫ p)]
    (n : StackInGroupoids.Hom (schemeStack X) N) (b : StackInGroupoids.Hom (schemeStack Y) B)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack X).toSchPseudofunctor)
      (G := B.toSchPseudofunctor)) (n.vcomp v) ((schemeStackMap i).vcomp b)) :
    let g := schemeStackMap i
    let h := schemeStackMap p
    let q := g.vcomp h
    let U := (dmModulePullback g (dm Y) (dm X)).obj (dmBaseDifferentials (dm Y) h)
    let V := dmBaseDifferentials (dm X) q
    ∃ d : U ⟶ V, DmRelativeDifferentialOnSections (dm S) (dm Y) (dm S) (dm X) h q g d ∧
      Epi d ∧ Nonempty ((dmStackDerivedPullback n hN (dm X)).obj (E.cotangentObject hN hB) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (kernel d))⟦(1 : ℤ)⟧) := by
  intro g h q U V
  let F := RelativeDmCotangentPresentation.ofSmoothAtlas (f := n.vcomp v) (dm X) hB E.base
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) (dm X)
    (dm Y).isAlgebraicStack (schemeStackSmoothAtlas Y)
  let a := (RelativeDmCotangentDescent hN (dm X) hB hB v (n.vcomp v) n
    (𝟙 B.toSchPseudofunctor) (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (n.vcomp v)).symm E F).val
  have : IsIso a := relativeDmCotangent_etale_isIso hN (dm X) hB v n hn E F
  let k := (cotangentObject_etaleBase_iso (dm X) hB (dm Y).isAlgebraicStack (n.vcomp v) g b
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (n.vcomp v) ≪≫ e) hb F G).some
  exact (bigJFixed_smoothing_shift i p G).elim fun d hd =>
    ⟨d,hd.1,hd.2.1,⟨asIso a ≪≫ k ≪≫ hd.2.2.some⟩⟩

end HodgeAtoms
