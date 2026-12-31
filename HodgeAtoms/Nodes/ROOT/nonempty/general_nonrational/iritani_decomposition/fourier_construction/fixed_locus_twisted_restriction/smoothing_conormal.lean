module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X
local notation "S" => Spec (CommRingCat.of ℂ)

/-- On a closed smooth chart the relative cotangent complex of the node
stratum restricts to its conormal module placed in degree minus one. -/
theorem bigJFixed_smoothing_conormal {N B : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hB : IsAlgebraicStack B)
    (v : StackInGroupoids.Hom N B) (E : RelativeDmCotangentPresentation v)
    {X Y : Scheme.{0}} (i : X ⟶ Y) (p : Y ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] [Smooth p] [Smooth (i ≫ p)]
    (n : StackInGroupoids.Hom (schemeStack X) N) (b : StackInGroupoids.Hom (schemeStack Y) B)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack X).toSchPseudofunctor)
      (G := B.toSchPseudofunctor)) (n.vcomp v) ((schemeStackMap i).vcomp b)) :
    Nonempty ((dmStackDerivedPullback n hN (dm X)).obj (E.cotangentObject hN hB) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (dmConormalModule (schemeStackMap i) (dm Y) (dm X)))⟦(1 : ℤ)⟧) := by
  let g := schemeStackMap i
  let h := schemeStackMap p
  let W : StackOver S := ⟨schemeStack Y,h⟩
  let Z : StackOver S := ⟨schemeStack X,g.vcomp h⟩
  have hi : Stack.IsClosedImmersion g := schemeStackMap_isClosedImmersion i
  have hm : Mono (dmConormalDifferential (dm X) (dm Y) (dm S) g h) := by
    apply bigJFixed_conormal_mono h (dm Y) (dm X) g hi
    intro c _ _
    refine ⟨bigJFixed_chart_smooth p c.target, ?_⟩
    rw [chartSchemeMap_comp_toBase (toBaseX := h) (schemeStackMap_comp_eq i p).symm c]
    exact bigJFixed_chart_smooth (i ≫ p) c.source
  refine (bigJFixed_smoothing_etale hN hB v E i p n b hn hb e).elim fun d hd => ?_
  obtain ⟨_,w,hw⟩ := dmConormal_differential_exact_right W Z (dm Y) (dm X) g hi
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm (dm S) d hd.1
  let j : kernel d ≅ dmConormalModule g (dm Y) (dm X) :=
    (kernelIsKernel d).conePointUniqueUpToIso hw.fIsKernel
  exact ⟨hd.2.2.some ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso j)⟩

end HodgeAtoms
