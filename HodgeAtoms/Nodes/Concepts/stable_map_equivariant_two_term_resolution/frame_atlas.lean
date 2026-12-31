module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.dual_stage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.affine_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_filtration

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- An affine atlas whose function algebra is a pure filtered union of duals of bundles satisfying Q lifts sections of pulled-back quasi-coherent modules from those bundles. -/
theorem atlasSectionsOfDualFiltration
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (ha : IsRepresentableWith affineOverTest p.map)
    (Q : DifferentialStackModules M.X → Prop) :
    let F := Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))
    let A := F.obj (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    let R := ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)
    let P := dmModulePullback p.map hM (schemeStack_isDeligneMumford p.U)
    ∀ (I : Type 1) [SmallCategory I] [IsFiltered I]
      (D : I ⥤ DifferentialStackModules M.X) (ι : D ⟶ (Functor.const I).obj A),
      IsColimit (Cocone.mk A ι) →
      (∀ i, ∃ B : DifferentialStackModules M.X,
        (SheafOfModules.isFiniteLocallyFree R B ∧ Q B) ∧ Nonempty (ExactPairing (D.obj i) B)) →
      ∀ (Z : DifferentialStackModules M.X), SheafOfModules.isQuasicoherent R Z →
        (∀ i, Mono (ι.app i ▷ Z)) →
        ∀ s : (P.obj Z).sections, ∃ B, (SheafOfModules.isFiniteLocallyFree R B ∧ Q B) ∧
          ∃ (u : B ⟶ Z), ∃ t, SheafOfModules.sectionsMap (P.map u) t = s := by
  intro F A R P I cat fil D ι hc hd Z hZ hm s
  obtain ⟨e,he⟩ := sectionOfAffineProjection hM (U := p.U) p.map ha
  let Q' := fun B => SheafOfModules.isFiniteLocallyFree R B ∧ Q B
  have lift := factorThroughDualStage (X := M) hM hft Q' (c := Cocone.mk A ι) hc hd Z hm
  obtain ⟨B,hb,u,t,hu⟩ := lift ((e Z hZ).symm s)
  have hB : SheafOfModules.isQuasicoherent R B := by
    have : B.IsFinitePresentation := hb.1.2
    exact inferInstanceAs B.IsQuasicoherent
  refine ⟨B,hb,u,e B hB t,?_⟩
  exact (he B Z hB hZ u t).trans
    ((congrArg (e Z hZ) hu).trans ((e Z hZ).apply_symm_apply s))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A finite type complex Deligne–Mumford stack with a quasi-affine smooth atlas affine over the stack whose function algebra is a pure filtered union of duals of vector bundles carrying given extra structures admits such an atlas on which each section of a pulled-back quasi-coherent module lifts from a bundle with that structure. -/
theorem atlasOfFilteredFunctions
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (L : DifferentialStackModules M.X → Type*) (h :
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (AffineFrameFiltration hM L p)) :
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      let P := dmModulePullback p.map hM (schemeStack_isDeligneMumford p.U)
      let R := ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)
      ∀ (Z : DifferentialStackModules M.X), SheafOfModules.isQuasicoherent R Z →
        ∀ s : (P.obj Z).sections,
        ∃ (B : DifferentialStackModules M.X) (_ : SheafOfModules.isFiniteLocallyFree R B)
          (_ : L B)
          (u : B ⟶ Z), ∃ t, SheafOfModules.sectionsMap (P.map u) t = s := by
  obtain ⟨p,hp,ha,⟨@⟨I,cat,fil,D,ι,hc,hd,hm⟩⟩⟩ := h
  refine ⟨p,hp,?_⟩
  intro P R Z hZ s
  obtain ⟨B,⟨hb,⟨lin⟩⟩,u,t,hu⟩ :=
    atlasSectionsOfDualFiltration (M := M) hM hft p ha (fun B => Nonempty (L B))
      I D ι hc hd Z hZ (hm Z hZ) s
  exact ⟨B,hb,lin,u,t,hu⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The fixed-degree genus-zero stable map stack with the given split torus postcomposition action has a quasi-affine smooth atlas with the following property. Every global section on the atlas of a pulled-back quasi-coherent module is the image of a global section of the pullback of a torus-linearized finite locally free module under an ordinary module map downstairs. The action and triple products are Deligne–Mumford. -/
theorem quasiAffineFrame (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let G := groupSchemeActionProduct T.X M
    let hG := groupSchemeActionProduct_isDeligneMumford T M hM
    let a := act.descendedAction
    ∀ (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase)),
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      let P := dmModulePullback p.map hM (schemeStack_isDeligneMumford p.U)
      let R := ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)
      ∀ (Z : DifferentialStackModules M.X), SheafOfModules.isQuasicoherent R Z →
        ∀ s : (P.obj Z).sections,
        ∃ (B : DifferentialStackModules M.X) (_ : SheafOfModules.isFiniteLocallyFree R B)
          (_ : DmStackModuleLinearization S T.X hM a hG ht B)
          (u : B ⟶ Z), ∃ t, SheafOfModules.sectionsMap (P.map u) t = s := by
  intro S M hM _G hG a ht
  let L := fun B : DifferentialStackModules M.X =>
    DmStackModuleLinearization S T.X hM a hG ht B
  have hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.1
  have h := stableFrameFiltration Y T hT n β act ht
  have go := atlasOfFilteredFunctions (M := M) hM hft L
  exact go h

end HodgeAtoms
