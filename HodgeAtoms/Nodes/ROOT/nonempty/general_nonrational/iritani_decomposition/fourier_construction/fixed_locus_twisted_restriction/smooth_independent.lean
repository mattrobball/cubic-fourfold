module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arrow_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_nerve
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

set_option quotPrecheck false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Coeff" A:arg => DerivedCategory (SheafOfModules.{1}
  (TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf A)))
local notation "Aug" G:arg h:arg => relativeCotangentAugmentation
  (IsDeligneMumford.isAlgebraicStack h) (𝟙 _) (stackIdentity_isRepresentable _)
  (RelativeDmCotangentPresentation.source G) h
local notation "Base" hB:arg G:arg => representedSmoothCech _ hB
  (RelativeDmCotangentPresentation.base G)
local notation "Site" hX:arg hB:arg G:arg => Ringed (presentationCechMap hX hB G)
local notation "Obj" hX:arg hB:arg G:arg L:arg =>
  (unboundedTotalDirectImage (Aug G hX)).obj
    ((ringedToposTotalLeftPullback _ _ (Site hX hB G)).obj L)
local notation "BaseMap" B:arg hB:arg G:arg F:arg P:arg =>
  smoothAtlasCechMap (𝟙 (St B)) hB hB
    (RelativeDmCotangentPresentation.base G) (RelativeDmCotangentPresentation.base F)
    (RelativeDmCotangentPresentationMap.baseMap P) (RelativeDmCotangentPresentationMap.baseComm P)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] ringedToposTotalLeftPullback unboundedTotalDirectImage


open CategoryTheory.Bicategory
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Independence of the lift of a stack square. The two source
comparisons agree by cancellation against the same invertible fold. -/
theorem bigJFixed_smooth_independent
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : St X ⟶ St B} {f : St Y ⟶ St B}
    (h : St B ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    {G : RelativeDmCotangentPresentation g}
    {F : RelativeDmCotangentPresentation f} {K : RelativeDmCotangentPresentation (f.vcomp h)}
    (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
    {τ : St Y ⟶ St X} {c : τ ≫ g ≅ f ≫ 𝟙 (St B)}
    (P₀ P₁ : RelativeDmCotangentPresentationMap G F τ (𝟙 (St B)) c)
    (ha : F.base = G.base)
    (hm : P₀.baseMap = P₁.baseMap) (hz : HEq P₀.baseComm P₁.baseComm)
    (hx : HEq (BaseMap B hB G F P₀) (𝟙 (Base hB G)))
    (hy : HEq (BaseMap B hB G F P₁) (𝟙 (Base hB G)))
    (L : Coeff (Base hB G)) (M : Coeff (Base hB F)) (hl : HEq M L)
    (hM : M = DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS K.base F.base
      V.chartComparison.baseMap V.chartComparison.baseComm))
    {A : DerivedCategory (DifferentialStackModules X)}
    {D : DerivedCategory (DifferentialStackModules Y)}
    (i : A = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB G))).obj L))
    (j : D = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hB F))).obj M)) :
    bigJFixed_smooth_arrow hX hY hB hB P₀ (congrArg (representedSmoothCech B hB) ha) hx L M hl i j =
      bigJFixed_smooth_arrow hX hY hB hB P₁ (congrArg (representedSmoothCech B hB) ha) hy L M hl i j := by
  obtain ⟨O,R,I,J,E,P,hb,hr,hi,hj,he,hp,hI,hJ,hi',hj'⟩ :=
    bigJFixed_double_nerve hB P₀ P₁ hm hz hx
  obtain ⟨N,hn⟩ : ∃ N : Coeff (Base hB O), HEq N M := by
    let e := congrArg (fun a => Coeff (representedSmoothCech B hB a)) hb.symm
    exact ⟨cast e M, cast_heq e M⟩
  have iso := bigJFixed_smooth_arrow_iso h hY hB hS hs V hY R hb hr M N hn hM j rfl
  have eq := (bigJFixed_arrow_pair hY hY hB I J R E E hI hJ hb hb.symm hr hi hj he he
    M N M hn hn.symm j rfl j).2 iso rfl
  exact (bigJFixed_arrow_pair hX hY hB I J P P₀ P₁ hi' hj' (hb.trans ha) hb.symm hp hi hj hx hy
    L N M (hn.trans hl) hn.symm i rfl j).1 eq

end HodgeAtoms.Stack
