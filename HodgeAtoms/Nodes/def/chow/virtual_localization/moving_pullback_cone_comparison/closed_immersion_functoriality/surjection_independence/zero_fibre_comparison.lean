module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.identity_point
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cell_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cone_chart
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_cells

/-!
# The zero fibres of two deformation spaces of the same immersion
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition of the squares which compare two charts. -/
private theorem comparison_chase {𝒵 : Type*} [Category 𝒵] {A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ E₀ E₁ T : 𝒵}
    {wk : A₀ ⟶ A₁} {a : A₀ ⟶ A₂} {h' : A₀ ⟶ B₀} {hh' : A₁ ⟶ B₁} {h : A₂ ⟶ B₂} {pig : B₀ ⟶ B₂}
    {p₁ : B₂ ⟶ C₁} {ct : C₁ ⟶ T} {e : B₀ ⟶ C₀} {md : C₀ ⟶ E₀} {mD : E₀ ⟶ C₁} {u₀ : C₀ ⟶ B₁}
    {u₁ : E₀ ⟶ E₁} {pd' : B₁ ⟶ E₁} {ct' : E₁ ⟶ T}
    (nat₁ : a ≫ h = h' ≫ pig) (hC : pig ≫ p₁ = e ≫ md ≫ mD) (hD : mD ≫ ct = u₁ ≫ ct')
    (nat₂ : md ≫ u₁ = u₀ ≫ pd') (hκ : wk ≫ hh' = h' ≫ e ≫ u₀) :
    a ≫ h ≫ p₁ ≫ ct = wk ≫ hh' ≫ pd' ≫ ct' := by
  calc a ≫ h ≫ p₁ ≫ ct = (a ≫ h) ≫ p₁ ≫ ct := (Category.assoc _ _ _).symm
    _ = h' ≫ (pig ≫ p₁) ≫ ct := by rw [nat₁]; simp only [Category.assoc]
    _ = h' ≫ e ≫ md ≫ (mD ≫ ct) := by rw [hC]; simp only [Category.assoc]
    _ = h' ≫ e ≫ (md ≫ u₁) ≫ ct' := by rw [hD]; simp only [Category.assoc]
    _ = (h' ≫ e ≫ u₀) ≫ pd' ≫ ct' := by rw [nat₂]; simp only [Category.assoc]
    _ = wk ≫ hh' ≫ pd' ≫ ct' := by rw [← hκ]; simp only [Category.assoc]

/-- **Two deformation spaces of the same immersion have the same zero fibre.** Let `D` and `D'` be deformation
spaces of a closed immersion `w : W ⟶ Z`. There is an equivalence `c` from the zero fibre of `D'` to the zero
fibre of `D`, over `W`, whose flat pullback carries the specialization of `D` to that of `D'`. For charts of
`D` and `D'` over the same chart of `w`, `c` carries the chart of the zero fibre of `D'` to that of `D` by
an arrow over the identity, and this arrow is compatible with the arrows to the chart of `W`. -/
theorem exists_zeroFibre_comparison {K : Type u} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (hZ : IsSeparatedDMFiniteType Z) (hw : IsClosedImmersion w.left)
    (D D' : StackDeformationSpace w)
    (hD : IsSeparatedDMFiniteType D.total) (hD' : IsSeparatedDMFiniteType D'.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht' : IsFlatMorphismDMStacks D'.parameter)
    (hop : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hop' : IsFlatMorphismDMStacks D'.openProjection.left)
    (hopdim' : IsPureRelativeDimensionDMStacks D'.openProjection.left 1)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hC' : IsSeparatedDMFiniteType (D'.zero.toStackOver D'.total))
    (hcomm : @Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (D.zeroProjection.left.vcomp w.left)
      ((D.zero.inclusionOver D.total).left.vcomp D.projection.left))
    (hcomm' : @Iso ((D'.zero.toStackOver D'.total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (D'.zeroProjection.left.vcomp w.left)
      ((D'.zero.inclusionOver D'.total).left.vcomp D'.projection.left)) :
    ∃ (c : StackOver.Hom (D'.zero.toStackOver D'.total) (D.zero.toStackOver D.total))
      (_ : c.left.IsFiberwiseEquiv) (hcf : IsFlatMorphismDMStacks c.left)
      (hcd : IsPureRelativeDimensionDMStacks c.left 0)
      (κ : @Iso ((D'.zero.toStackOver D'.total).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (c.left.vcomp D.zeroProjection.left)
        D'.zeroProjection.left),
      (∀ (k : ℤ) (x : rationalChowGroup Z.X k),
        rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hC' hC c hcf 0 hcd k
          (stackDeformationSpecialization D hZ hD ht hop hopdim k x)) =
        stackDeformationSpecialization D' hZ hD' ht' hop' hopdim' k x) ∧
      ∀ (B : ClosedBaseChangeChart w.left)
        (s s' : (Over.mk B.immersion.normalConeToBase).left ⟶
          (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
        (_ : IsCanonicalDeformationSpecialFibre B.immersion s)
        (_ : IsCanonicalDeformationSpecialFibre B.immersion s')
        (dB : StackInGroupoids.Hom
          (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) D.total.X)
        (dB' : StackInGroupoids.Hom
          (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) D'.total.X)
        (_ : dB.vcomp D.parameter =
          schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            AffineSpace.map PUnit.{u + 1} (show B.T ⟶ Spec (CommRingCat.of K) from
              Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))))
        (_ : dB'.vcomp D'.parameter =
          schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            AffineSpace.map PUnit.{u + 1} (show B.T ⟶ Spec (CommRingCat.of K) from
              Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))))
        (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
          (D.zero.toStackOver D.total).X)
        (cB' : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
          (D'.zero.toStackOver D'.total).X)
        (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (dB.vcomp D.projection.left)
          ((schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
        (σ' : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (dB'.vcomp D'.projection.left)
          ((schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
        (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            D.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (cB.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp dB))
        (θ' : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            D'.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (cB'.vcomp (D'.zero.inclusionOver D'.total).left) ((schemeStackMap s').vcomp dB'))
        (δ : (map (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶ schemePointObject dB)
        (_ : δ = (coGrothendieckMapIso θ).hom.app
          ⟨(Over.mk B.immersion.normalConeToBase).left, homPoint (𝟙 _)⟩ ≫ evalArrow dB s)
        (δ' : (map (D'.zero.inclusionOver D'.total).left).obj (schemePointObject cB') ⟶
          schemePointObject dB')
        (_ : δ' = (coGrothendieckMapIso θ').hom.app
          ⟨(Over.mk B.immersion.normalConeToBase).left, homPoint (𝟙 _)⟩ ≫ evalArrow dB' s')
        (r : (map D.projection.left).obj (schemePointObject dB) ⟶ schemePointObject B.t)
        (_ : r = (coGrothendieckMapIso σ).hom.app
            ⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left, homPoint (𝟙 _)⟩ ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)))
        (r' : (map D'.projection.left).obj (schemePointObject dB') ⟶ schemePointObject B.t)
        (_ : r' = (coGrothendieckMapIso σ').hom.app
            ⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left, homPoint (𝟙 _)⟩ ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)))
        (n : (map D.zeroProjection.left).obj (schemePointObject cB) ⟶ B.u)
        (_ : (map w.left).map n ≫ B.arrow = (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
          (map D.projection.left).map δ ≫ r)
        (n' : (map D'.zeroProjection.left).obj (schemePointObject cB') ⟶ B.u)
        (_ : (map w.left).map n' ≫ B.arrow =
          (coGrothendieckMapIso hcomm').hom.app (schemePointObject cB') ≫
          (map D'.projection.left).map δ' ≫ r'),
        ∃ g : (map c.left).obj (schemePointObject cB') ⟶ schemePointObject cB, g.base = 𝟙 _ ∧
          (coGrothendieckMapIso κ).hom.app (schemePointObject cB') ≫ n' =
            (map D.zeroProjection.left).map g ≫ n := by
  let idZ : StackOver.Hom Z Z := 𝟙 (StackOver.toOver Z)
  let idW : StackOver.Hom W W := 𝟙 (StackOver.toOver W)
  let sq : (show W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from idW.left) ≫
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
    (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
      (show Z.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from idZ.left) :=
    λ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≪≫
      (ρ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left)).symm
  have hsq : IsTwoCartesianWithCell (F := W.X) (X := Z.X) (F' := W.X) (X' := Z.X)
      w.left idZ.left idW.left w.left sq :=
    HodgeAtoms.isTwoCartesianWithCell_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
  obtain ⟨-, hIf, hId⟩ := equiv_isProper_flat_pureDimensionZero hZ hZ idZ
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ := exists_deformation_baseChange_flat idZ idW
    (isTwoCartesian_of_withCell hsq) D D' hZ hZ hD hD' hIf hId
  obtain ⟨c, hc⟩ := exists_zero_fibre_map D D' m hmpar
  obtain ⟨hcf, hcd⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  obtain ⟨μ, hμ⟩ := exists_twoCartesianCell hmsq
  obtain ⟨η, hη⟩ := exists_twoCartesianCell hc
  obtain ⟨κ₀, -, hκ₀⟩ := exists_zeroProjection_cell_isTwoCartesian hw hsq hcomm hcomm' hμ hη
  obtain ⟨κ, hκ⟩ := exists_cell_comp_id κ₀
  have hce : c.left.IsFiberwiseEquiv := isFiberwiseEquiv_of_isTwoCartesian_bottom hc
    (isFiberwiseEquiv_of_isTwoCartesian_bottom hmsq (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X))
  -- the comparison of cells
  have key : ∀ y : (D'.zero.toStackOver D'.total).X.toSchPseudofunctor.CoGrothendieck,
      (map w.left).map ((coGrothendieckMapIso κ).hom.app y) ≫ (coGrothendieckMapIso hcomm').hom.app y =
        (coGrothendieckMapIso hcomm).hom.app ((map c.left).obj y) ≫
          (map D.projection.left).map ((coGrothendieckMapIso η).hom.app y) ≫
          (coGrothendieckMapIso μ).hom.app ((map (D'.zero.inclusionOver D'.total).left).obj y) := by
    intro y
    refine Eq.trans ?_ (hκ₀ y)
    rw [hκ y]
    refine congrArg ((map w.left).map ((coGrothendieckMapIso κ₀).hom.app y) ≫ ·) ?_
    refine Eq.symm ((congrArg₂ (· ≫ ·) (squareCellComponent_unitors w.left
      ((map D'.zeroProjection.left).obj y)) (Pseudofunctor.CoGrothendieck.map_id_map
        ((coGrothendieckMapIso hcomm').hom.app y))).trans (Category.id_comp _))
  refine ⟨c, hce, hcf, hcd, κ, fun k x => ?_, ?_⟩
  · -- specialization
    have h := stackDeformationSpecialization_flatPullback_of_isTwoCartesian idZ D D' hZ hZ hD hD' ht ht'
      hop hopdim hop' hopdim' hIf 0 hId hC hC' m hmpar hmsq hm hmn c hc hcf hcd k x
    have hid : rationalChowFlatPullback hZ hZ idZ hIf 0 hId k x =
        rationalChowReindex (Int.add_zero k).symm x := rationalChowFlatPullback_id_eq_reindex hZ hIf hId k x
    have hcast : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂) (x : rationalChowGroup Z.X k₁),
        rationalChowReindex h.symm (stackDeformationSpecialization D' hZ hD' ht' hop' hopdim' k₂
          (rationalChowReindex h x)) = stackDeformationSpecialization D' hZ hD' ht' hop' hopdim' k₁ x := by
      intro k₁ k₂ h x; subst h
      simp [rationalChowReindex_rfl]
    rw [h, hid]
    exact hcast (Int.add_zero k).symm x
  · intro B s s' hs hs' dB dB' par par' cB cB' σ σ' θ θ' δ hδ δ' hδ' r hr r' hr' n hn n' hn'
    let DJ := Scheme.IdealSheafData.deformationSpace B.immersion.ker
    let gZ : (map idZ.left).obj (schemePointObject B.t) ⟶ schemePointObject B.t :=
      𝟙 (schemePointObject B.t)
    have hgZ : (show B.T ⟶ B.T from gZ.base) = 𝟙 B.T := rfl
    have : Flat (show B.T ⟶ B.T from gZ.base) := hgZ.symm ▸ inferInstance
    have : IsIso (show B.T ⟶ B.T from gZ.base) := hgZ.symm ▸ IsIso.id B.T
    have sqB : IsPullback B.immersion (𝟙 B.u.base) (show B.T ⟶ B.T from gZ.base) B.immersion :=
      IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
    obtain ⟨φ_D, m_D, hφ_D, hm_D, hm_D_eq⟩ := exists_arrow_deformation_baseChange D D' hZ idZ m hmpar μ
      B B gZ sqB dB' par' dB par σ' σ r' hr' r hr
    obtain ⟨φ_C, m_C, -, hφ_C, hm_C, hm_C_eq⟩ := exists_arrow_normalCone_baseChange
      D.zero.isClosedImmersion η B B sqB s' hs' s hs φ_D hφ_D dB' dB m_D hm_D cB' cB θ' θ δ' hδ' δ hδ
    have h₁ : φ_D = 𝟙 DJ.left := by
      refine deformationSpace_endo_eq_id B.immersion.ker φ_D (hφ_D.trans ?_)
      rw [hgZ, AffineSpace.map_id, Category.comp_id]
    have h₂ : φ_C = 𝟙 _ := by
      have := mono_of_isPullback_zeroSection (isCanonicalDeformationSpecialFibre_isPullback B.immersion s hs)
      refine (cancel_mono s).1 ?_
      rw [hφ_C, h₁, IsCanonicalDeformationSpecialFibre.unique B.immersion hs' hs]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    refine ⟨m_C, hm_C.trans h₂, eq_of_map_comp_chartArrow_eq B ?_⟩
    have nat₁ := coGrothendieckMapIso_naturality_comp D.zeroProjection.left w.left
      (D.zero.inclusionOver D.total).left D.projection.left hcomm m_C
    have nat₂ := coGrothendieckMapIso_naturality_comp m.left D.projection.left D'.projection.left idZ.left
      μ δ'
    have hC := (((map D.projection.left).map_comp _ _).symm.trans
      (congrArg (map D.projection.left).map hm_C_eq)).trans (((map D.projection.left).map_comp _ _).trans
        (congrArg ((map D.projection.left).map ((coGrothendieckMapIso η).hom.app (schemePointObject cB')) ≫ ·)
          ((map D.projection.left).map_comp _ _)))
    have hD₁ : (map D.projection.left).map m_D ≫ r =
        (coGrothendieckMapIso μ).hom.app (schemePointObject dB') ≫ r' :=
      hm_D_eq.trans (congrArg ((coGrothendieckMapIso μ).hom.app (schemePointObject dB') ≫ ·)
        ((Category.comp_id _).trans (Pseudofunctor.CoGrothendieck.map_id_map r')))
    have nat₂' : (map D.projection.left).map ((map m.left).map δ') ≫
        (coGrothendieckMapIso μ).hom.app (schemePointObject dB') =
        (coGrothendieckMapIso μ).hom.app ((map (D'.zero.inclusionOver D'.total).left).obj
          (schemePointObject cB')) ≫ (map D'.projection.left).map δ' :=
      nat₂.trans (congrArg ((coGrothendieckMapIso μ).hom.app _ ≫ ·)
        (Pseudofunctor.CoGrothendieck.map_id_map ((map D'.projection.left).map δ')))
    have fin := comparison_chase nat₁ hC hD₁ nat₂' (key (schemePointObject cB'))
    refine ((congrArg (· ≫ B.arrow) ((map w.left).map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ B.arrow) ((map w.left).map_comp _ _)).trans
      (Category.assoc _ _ _)).symm
    exact (congrArg (_ ≫ ·) hn').trans (fin.symm.trans (congrArg (_ ≫ ·) hn).symm)

end HodgeAtoms.Stack
