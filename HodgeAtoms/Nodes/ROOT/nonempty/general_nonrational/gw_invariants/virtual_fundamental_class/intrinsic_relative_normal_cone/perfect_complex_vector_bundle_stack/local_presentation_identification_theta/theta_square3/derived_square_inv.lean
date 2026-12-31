module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square

public section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- Rearrangement of the comparison of derived pullbacks around a square, solved for the inverse
of the square isomorphism. -/
theorem derived_square_inv_rearrange {𝒜 : Type*} [Category* 𝒜]
    {E₀ E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ E₉ : 𝒜} {su : E₀ ⟶ E₁} {bi : E₁ ⟶ E₂} {bh : E₂ ⟶ E₁}
    {kh : E₂ ⟶ E₃} {ln : E₃ ⟶ E₄} {k₄ : E₄ ⟶ E₅} {k₃ : E₃ ⟶ E₆} {qn : E₆ ⟶ E₅}
    {qt : E₆ ⟶ E₇} {qw : E₇ ⟶ E₅} {y : E₁ ⟶ E₈} {k₇ : E₈ ⟶ E₇} {ym : E₀ ⟶ E₈}
    {k₀ : E₀ ⟶ E₉} {qm : E₉ ⟶ E₇} {l : E₂ ⟶ E₄} {q : E₉ ⟶ E₅}
    (hsq : kh ≫ k₃ ≫ qt = (bh ≫ y) ≫ k₇) (hb : bi ≫ bh = 𝟙 _) (hl : l = kh ≫ ln)
    (nat : ln ≫ k₄ = k₃ ≫ qn) (hqn : qn = qt ≫ qw) (hy : su ≫ y = ym)
    (nat' : ym ≫ k₇ = k₀ ≫ qm) (hq : q = qm ≫ qw) :
    su ≫ bi ≫ l ≫ k₄ = k₀ ≫ q := by
  subst hl hqn hy hq
  simp only [Category.assoc] at hsq nat' ⊢
  rw [nat, reassoc_of% hsq, reassoc_of% hb, reassoc_of% nat']

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The inverse of the comparison of derived pullbacks around a square, computed on complexes. Let
`u` be a map in the derived category which becomes the map of complexes `m` after the termwise
pullback of `P` is replaced by the isomorphic complex `P'`, and let `n` be a map of complexes from
the other termwise pullback of `P` to `Z`. If `w` is the map of complexes which `n` induces around
the square, then the comparison around the square is given by `m` followed by `w`. -/
theorem ringedToposDerivedPullbackSquareIso_inv_cochain
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (P' X' : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (Z : CochainComplex (SheafOfModules.{w} (ringCatSheaf R')) ℤ)
    (r : ((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ≅ P')
    (u : DerivedCategory.Q.obj X' ⟶
      (ringedToposTotalLeftPullback R S f).obj (DerivedCategory.Q.obj P))
    (m : X' ⟶ P')
    (hu : u ≫ (ringedToposPullbackCochainComparison R S f).app P ≫ DerivedCategory.Q.map r.hom =
      DerivedCategory.Q.map m)
    (n : ((modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ Z)
    (w : ((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P' ⟶
      ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)
    (hw : ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).map n =
      ((mapCochainSquare ((modulePullbackCompIso h f').symm ≪≫
        (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
          modulePullbackCompIso f g).hom).app P ≫
        ((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).map r.hom) ≫ w) :
    (ringedToposTotalLeftPullback S S' g).map u ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app (DerivedCategory.Q.obj P) ≫
          (ringedToposTotalLeftPullback R' S' f').map
              ((ringedToposPullbackCochainComparison R R' h).app P ≫ DerivedCategory.Q.map n) ≫
            (ringedToposPullbackCochainComparison R' S' f').app Z =
      (ringedToposPullbackCochainComparison S S' g).app X' ≫
        DerivedCategory.Q.map
          (((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).map m ≫ w) :=
  derived_square_inv_rearrange
    (ringedToposDerivedPullbackSquareIso_cochain_iso f f' h g e P P' r)
    (Iso.inv_hom_id_app (ringedToposDerivedPullbackSquareIso f f' h g e) (DerivedCategory.Q.obj P))
    (Functor.map_comp _ _ _)
    ((ringedToposPullbackCochainComparison R' S' f').naturality n)
    ((congrArg DerivedCategory.Q.map hw).trans (Functor.map_comp _ _ _))
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg (ringedToposTotalLeftPullback S S' g).map hu))
    ((ringedToposPullbackCochainComparison S S' g).naturality m)
    (Functor.map_comp _ _ _)

end HodgeAtoms.Stack
