module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.affine_frame_cover
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- A finite-rank bundle admits a basis on an affine surjective étale atlas. -/
theorem trivializingAffineAtlas {S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
    (X : StackOver S) (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {r : ℕ} {E : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U)
      (t : StackInGroupoids.Hom (schemeStack U) X.X),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      let x : X.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
      Nonempty (Module.Basis (Fin r) Γ(x.base, ⊤) (E.carrier.val.obj (op x))) := by
  obtain ⟨U,p,hU,_,het,hsur⟩ := exists_affine_etale_atlas X hX hft
  let x : X.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨U.left, (p.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩
  let : CompactSpace x.base := inferInstanceAs (CompactSpace U.left)
  obtain ⟨Y,g,hY,hg,sg,⟨b⟩⟩ := affineFrameCover (E.pullback x) (V.rank_eq x)
  obtain ⟨ht,hs⟩ := isRepresentableWith_etale_surjective_comp_scheme g p.left het hsur
  refine ⟨Y,hY,(schemeStackMap g).vcomp p.left,ht,hs,?_⟩
  rw [schemeStackMap_def]
  intro y
  let a : (⟨Y,⟨⟨𝟙 Y ≫ g⟩⟩⟩ : (schemeStack U.left).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨U.left,⟨⟨𝟙 U.left⟩⟩⟩ :=
    ⟨g, eqToHom (ULift.ext (Discrete.ext ((Category.id_comp g).trans (Category.comp_id g).symm)))⟩
  let φ : y ⟶ x := (Pseudofunctor.CoGrothendieck.map p.left).map a
  let e := (PresheafOfModules.evaluation _ (op (Over.mk φ))).mapIso (E.pullbackIso x)
  let l : Γ((Scheme.Modules.pullback g).obj (E.pullback x).obj, ⊤) ≃ₗ[Γ(y.base, ⊤)]
      E.carrier.val.obj (op y) :=
    LinearEquiv.ofBijective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv)
  exact ⟨b.map l⟩
end HodgeAtoms.Stack
