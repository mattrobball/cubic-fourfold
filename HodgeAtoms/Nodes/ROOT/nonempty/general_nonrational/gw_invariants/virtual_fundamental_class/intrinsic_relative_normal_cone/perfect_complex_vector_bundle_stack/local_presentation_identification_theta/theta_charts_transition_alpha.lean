module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_module_restriction_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition

public noncomputable section

set_option backward.isDefEq.respectTransparency false


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}



/-- The slice comparison between the global derived dual and restriction, at a chart. -/
def thetaAlpha (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    letI := thetaLocA (F := F)
    letI := thetaLocB (F := F) (site := site)
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))) := thetaLocA (F := F)
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) :=
      thetaLocB (F := F) (site := site)
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) :=
      thetaLocEt Z
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
          ((thetaQ (F := F)).obj Z))) :=
      thetaLocFl (site := site) Z
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaR (F := F))) ((thetaP (F := F)).obj Z)).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaR (F := F))) ((thetaP (F := F)).obj Z)).1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaT (F := F) (site := site))) ((thetaQ (F := F)).obj Z)).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaT (F := F) (site := site))) ((thetaQ (F := F)).obj Z)).1.2
    letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (thetaR (F := F))) ((thetaP (F := F)).obj Z)).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (thetaT (F := F) (site := site))) ((thetaQ (F := F)).obj Z)).Additive :=
      { map_add := by intros; rfl }
    (@DmStackDualComplex S F hF hStk site _ _ _ (thetaLocA (F := F))
      (thetaLocB (F := F) (site := site)) hX (thetaVmap (site := site) hStk hX)
      ((derivedSheafMonoidalClosed (thetaT (F := F) (site := site))).some)) ⋙
      (SheafOfModules.overFunctor.{1} (ringCatSheaf (thetaT (F := F) (site := site)))
        ((thetaQ (F := F)).obj Z)).mapDerivedCategory ≅
    (SheafOfModules.overFunctor.{1} (ringCatSheaf (thetaR (F := F)))
      ((thetaP (F := F)).obj Z)).mapDerivedCategory.op ⋙
      thetaDslice (site := site) hStk hX Z := by
  letI := thetaLocA (F := F)
  letI := thetaLocB (F := F) (site := site)
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))) := thetaLocA (F := F)
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) :=
    thetaLocB (F := F) (site := site)
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) :=
    thetaLocEt Z
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
        ((thetaQ (F := F)).obj Z))) :=
    thetaLocFl (site := site) Z
  simp only [thetaDslice_eq]
  rw [thetaVZ_eq_dat]
  exact chartSliceAlphaLoc (thetaR (F := F)) (thetaT (F := F) (site := site)) (thetaVmap (site := site) hStk hX) ((thetaP (F := F)).obj Z) ((thetaQ (F := F)).obj Z)
    (thetaDat (site := site) hStk hX Z).rEt (thetaDat (site := site) hStk hX Z).rFl (thetaDat (site := site) hStk hX Z).vA
    (thetaDat (site := site) hStk hX Z).square
    (thetaDat (site := site) hStk hX Z).eEt (thetaDat (site := site) hStk hX Z).eFl (thetaDat (site := site) hStk hX Z).hStructEt
    (thetaDat (site := site) hStk hX Z).hStructFl

/-- The square for the transpose base-change isomorphism: the two composites built
from the inverse pullback-dual isomorphisms and the components of `β` at the duals
agree, by naturality of `pullbackDualIso` inverted and naturality of `β`. -/
theorem thetaBetaDualSquare
    {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    (G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫
        β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.right))) ≫
      (G ⋙ s).map ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op) =
    G'.map ((FiniteLocallyFreeSheaf.dualFunctor (X := V')).map
        ((FiniteLocallyFreeSheaf.pullback f).map P.hom).op) ≫
      (G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).inv ≫
        β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.left))) := by
  have hn := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f P.hom
  have key : ∀ {X Y Z W : FiniteLocallyFreeSheaf V'} (i : X ≅ Y) (j : Z ≅ W)
      {a : Z ⟶ X} {b : W ⟶ Y}, a ≫ i.hom = j.hom ≫ b →
      b ≫ i.inv = j.inv ≫ a := by
    intro X Y Z W i j a b h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hinv := key (FiniteLocallyFreeSheaf.pullbackDualIso f P.left)
    (FiniteLocallyFreeSheaf.pullbackDualIso f P.right) hn
  have hβ := β.hom.naturality
    ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (fun t =>
    G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫ t) hβ.symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => t ≫
    β.hom.app ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).obj (op P.left))) ?_)
    (Category.assoc _ _ _)
  exact (G'.map_comp _ _).symm.trans
    ((congrArg G'.map hinv.symm).trans (G'.map_comp _ _))

/-- The transpose base-change isomorphism for a presentation arrow, componentwise
the inverse pullback-dual isomorphism followed by `β` at the dual. -/
def thetaBetaDualOf {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    G'.mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V')).map
          ((FiniteLocallyFreeSheaf.pullback f).mapArrow.obj P).hom.op)) ≅
      s.mapArrow.obj (G.mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := V)).map P.hom.op))) :=
  Arrow.isoMk
    (G'.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).symm ≪≫
      β.app (FiniteLocallyFreeSheaf.dual P.right))
    (G'.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).symm ≪≫
      β.app (FiniteLocallyFreeSheaf.dual P.left))
    (thetaBetaDualSquare f β P)

/-- Left component formula for `thetaBetaDualOf`. -/
theorem thetaBetaDualOf_hom_left {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    (thetaBetaDualOf f β P).hom.left =
      G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.right).inv ≫
        β.hom.app (FiniteLocallyFreeSheaf.dual P.right) := by
  simp [thetaBetaDualOf]

/-- Right component formula for `thetaBetaDualOf`. -/
theorem thetaBetaDualOf_hom_right {V V' : Scheme} (f : V' ⟶ V)
    {B B' : Type*} [Category B] [Category B']
    {G : FiniteLocallyFreeSheaf V ⥤ B} {G' : FiniteLocallyFreeSheaf V' ⥤ B'}
    {s : B ⥤ B'} (β : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ s)
    (P : Arrow (FiniteLocallyFreeSheaf V)) :
    (thetaBetaDualOf f β P).hom.right =
      G'.map (FiniteLocallyFreeSheaf.pullbackDualIso f P.left).inv ≫
        β.hom.app (FiniteLocallyFreeSheaf.dual P.left) := by
  simp [thetaBetaDualOf]

/-- The canonical identification of iterated arrow functors with the arrow functor
of a composite. -/
def thetaMapArrowCompIso {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) :
    F.mapArrow ⋙ G.mapArrow ≅ (F ⋙ G).mapArrow :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro P P' f
    apply Arrow.hom_ext _ _ <;> simp)

/-- Transport an isomorphism of composites to arrow functors. -/
def thetaMapArrowIsoOfCompIso {C D D' E : Type*} [Category C] [Category D]
    [Category D'] [Category E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ D'} {K : D' ⥤ E}
    (e : F ⋙ G ≅ H ⋙ K) :
    F.mapArrow ⋙ G.mapArrow ≅ H.mapArrow ⋙ K.mapArrow :=
  thetaMapArrowCompIso F G ≪≫ (Functor.mapArrowFunctor _ _).mapIso e ≪≫
    (thetaMapArrowCompIso H K).symm

/-- The flat vector-module base-change isomorphism along a chart arrow. -/
def thetaBetaFl {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    FiniteLocallyFreeSheaf.pullback ((thetaB.map g).left) ⋙ thetaPFl (site := site) Z' ≅
      thetaPFl (site := site) Z ⋙ SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g) :=
  (flatSlice_vectorModuleBaseChange F site (thetaQ.map g)).choose

/-- Naturality of the chart comparison along a chart arrow, for use in the
transition square and the direct-image base change. -/
theorem thetaChartMap_natural (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    (thetaVmap (site := site) hStk hX).geometric.L.map
        ((presheafToSheaf _ (Type 1)).map (yoneda.map (thetaP.map g))) ≫
        thetaChartMap (site := site) hStk hX Z =
      thetaChartMap (site := site) hStk hX Z' ≫
        (presheafToSheaf _ (Type 1)).map (yoneda.map (thetaQ.map g)) := by
  letI : IsIso (thetaChartMap (site := site) hStk hX Z) := by
    exact (thetaChart (site := site) hStk hX Z).1
  letI : IsIso (thetaChartMap (site := site) hStk hX Z') := by
    exact (thetaChart (site := site) hStk hX Z').1
  simp only [thetaChartMap_eq]
  exact geometricChartComparison_natural (thetaP (F := F)) (thetaQ (F := F))
    (thetaVmap (site := site) hStk hX).geometric (thetaD (site := site) hStk hX) Z' Z g

end HodgeAtoms.Stack
