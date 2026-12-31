module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_iso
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

/-- The smooth comparison at the canonical total squares of a lift
of a stack square over the identity. -/
noncomputable abbrev bigJFixed_smooth_value
    {X Y B : StackInGroupoids.{0}} {g : St X ⟶ St B} {f : St Y ⟶ St B}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    {τ : St Y ⟶ St X}
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {c : τ ≫ g ≅ f ≫ 𝟙 (St B)}
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 (St B)) c)
    (ha : F.base = G.base) (hq : HEq (BaseMap B hB G F P) (𝟙 (Base hB G)))
    (L : Coeff (Base hB G)) (M : Coeff (Base hB F)) (hl : HEq M L) :=
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) G.source hX
  let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) F.source hY
  let p := Ringed (smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
    P.sourceMap P.sourceComm)
  let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
  let D := Ringed (presentationCechMap hX hB G)
  let D' := Ringed (presentationCechMap hY hB F)
  let e := (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
  let d := (P.totalSquares hX hY hB hB).1.choose_spec.choose
  bigJFixed_smooth_map hX hY τ ε ε' p e D D' q d (congrArg (representedSmoothCech B hB) ha) hq L M hl

end HodgeAtoms.Stack
