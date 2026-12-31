module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pinned_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_presentations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- For any lift of the matching stack into a smooth Cartesian chart,
the pulled clutching cotangent in transitivity is the derived pullback
of the chart cotangent. The uncut presentation is kept fixed. -/
theorem bigJFixed_matching_pullback {X S D C Q : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hX : IsDeligneMumford X) (hD : IsAlgebraicStack D)
    (hS : IsDeligneMumford S) (hC : IsAlgebraicStack C)
    {w : St X ⟶ St S} {p : St X ⟶ St D} {γ : St D ⟶ St C} {h : St S ⟶ St C}
    {e : p ≫ γ ≅ w ≫ h} (hc : IsTwoCartesianWithCell γ h p w e)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) h)
    {q : St Q ⟶ St D} (z : St Q ⟶ St X) (c : z ≫ p ≅ q)
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (T : RelativeDmCotangentPresentation γ) (hT : G.base = T.base) :
    ∃ (J : RelativeDmCotangentPresentation w) (R : RelativeDmCotangentPresentation q)
      (W : StackCotangentTransitivityForComposite q γ hQ hD hC R G),
      Nonempty ((dmStackDerivedPullback z hX hQ).obj (J.cotangentObject hX hS.isAlgebraicStack) ≅
        W.pullback) := by
  have hc' : IsTwoCartesianWithCell h γ w p e.symm := by
    obtain ⟨⟨_,_,_,A,k,l,d,hd⟩,ha,hk,hl,he⟩ := hc.exists_square
    change A = St X at ha
    subst A
    have : k = p := eq_of_heq hk
    subst k
    have : l = w := eq_of_heq hl
    subst l
    have : d = e := eq_of_heq he
    subst d
    obtain ⟨Y,hY,h₁,h₂,h₃⟩ := twoCartesianSquare_swap_exact
      (right := γ) (bottom := h) (⟨D.isGroupoid,C.isGroupoid,S.isGroupoid,St X,p,w,e,hd⟩)
    exact IsTwoCartesianWithCell.of_square Y hY h₁ h₂ h₃
  obtain ⟨J,⟨b,v,k,d,o⟩,H,hl,hb,hv,hk,hd⟩ := bigJFixed_chart_presentations hc' T
    (RelativeDmCotangentPresentation.ofSmoothAtlas hS hC T.base)
    (RelativeDmCotangentPresentation.ofSmoothAtlas_base hS hC T.base)
  change b = T.source at hb
  change v = J.source at hv
  subst b v
  have : k = H.sourceMap := eq_of_heq hk
  subst k
  have : d = H.sourceComm := eq_of_heq hd
  subst d
  let I : RelativeDmCotangentPresentation p := ⟨T.source,J.source,H.sourceMap,H.sourceComm,o⟩
  obtain ⟨R₀,L,ha,hp,he⟩ := relativeDmCotangentSameBaseLift I
    (RelativeDmCotangentPresentation.ofSmoothAtlas hQ hD T.source)
    (RelativeDmCotangentPresentation.ofSmoothAtlas_base hQ hD T.source) z
    (c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm)
  obtain ⟨⟨a₁,_⟩,⟨_,_,cmp,_⟩⟩ := L.totalSquares hX hQ hD hD
  have eq := (relativeCechSquareSourceMap_identityAtlas hD (stackIdentity_isRepresentable D)
    I.base R₀.base ha L.baseMap hp L.baseComm he).1
  have eq' := eq_of_heq (eq.trans (eqToHom_heq_id_cod _ _
    (congrArg (representedSmoothCech D hD) ha)).symm)
  rw [eq'] at a₁
  obtain ⟨R,W,ht,m,hm,et,a₂,⟨cmp'⟩⟩ := bigJFixed_pinned_refinement hQ hC hD q γ T G R₀ hT ha
  refine ⟨J,R,W,?_⟩
  subst T
  obtain ⟨i⟩ := bigJFixed_cech_baseChange hs hc H hl hD hX.isAlgebraicStack hC hS.isAlgebraicStack
  let l := smoothAtlasCechMap z hQ.isAlgebraicStack hX.isAlgebraicStack J.source R₀.source
    L.sourceMap L.sourceComm
  let v := smoothAtlasCechMap p hX.isAlgebraicStack hD R.base J.source H.sourceMap H.sourceComm
  refine bigJFixed_refined_descent hQ hD hC hX hS.isAlgebraicStack W J z R₀.source m l v ?_ cmp cmp' i
  change l ≫ v = presentationCechMap hQ hD R₀ ≫ eqToHom (congrArg (representedSmoothCech D hD) ha) at a₁
  rw [Category.assoc,a₁,← Category.assoc,a₂,Category.assoc,eqToHom_trans]
  simp

end HodgeAtoms.Stack
