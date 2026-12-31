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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.regular_exhaustion

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- For an affine atlas of a Deligne–Mumford stack, a filtered diagram of left duals of vector bundles with specified extra structure, equipped with a colimit cocone to the direct image of the structure sheaf whose legs remain monomorphisms after tensoring with any quasi-coherent module. -/
structure AffineFrameFiltration {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (L : DifferentialStackModules M.X → Type*)
    (p : SmoothAtlas M.X.toSchPseudofunctor) where
  /-- The filtered index category. -/
  I : Type 1
  [cat : SmallCategory I]
  [fil : IsFiltered I]
  /-- The finite stages. -/
  D : I ⥤ DifferentialStackModules M.X
  /-- The inclusions into the atlas algebra. -/
  ι : D ⟶ (Functor.const I).obj ((Sheaf.moduleDirectImage
    (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U))))
  /-- The stages exhaust the algebra. -/
  colim : IsColimit (Cocone.mk _ ι)
  /-- The dual bundle at each stage carries the required structure. -/
  dual : ∀ i, ∃ B : DifferentialStackModules M.X,
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
      (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧ Nonempty (L B)) ∧
    Nonempty (ExactPairing (D.obj i) B)
  /-- The inclusion remains injective with quasi-coherent coefficients. -/
  pure : ∀ (Z : DifferentialStackModules M.X), SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) Z →
    ∀ i, Mono (ι.app i ▷ Z)

open TauCeti (ComoduleCat)

set_option backward.isDefEq.respectTransparency false in
/-- An associated module functor preserving directed unions, sending injections to tensor monomorphisms and finite comodules to duals of structured vector bundles, gives a frame filtration whenever the regular comodule corresponds to the atlas algebra. -/
theorem affineFrameFiltrationOfComodules
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (L : DifferentialStackModules M.X → Type*)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (K H : Type) [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    (F : ComoduleCat.{0,0,0} K H ⥤ DifferentialStackModules M.X)
    (e : F.obj (ComoduleCat.regular K H) ≅ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
        (𝟙_ (DifferentialStackModules (schemeStack p.U))))
    (hu : ∀ {I : Type 1} [SmallCategory I] [IsFiltered I]
      {D : I ⥤ ComoduleCat.{0,0,0} K H} (c : Cocone D),
      (∀ i, Function.Injective (c.ι.app i)) →
      (∀ x : c.pt, ∃ (i : I) (y : D.obj i), c.ι.app i y = x) →
      Nonempty (IsColimit (F.mapCocone c)))
    (hd : ∀ V : ComoduleCat.{0,0,0} K H, Module.Finite K V →
      ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧ Nonempty (L B)) ∧
      Nonempty (ExactPairing (F.obj V) B))
    (hm : ∀ {V W : ComoduleCat.{0,0,0} K H} (f : V ⟶ W), Function.Injective f →
      ∀ (Z : DifferentialStackModules M.X), SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) Z →
      Mono (F.map f ▷ Z)) :
    Nonempty (AffineFrameFiltration hM L p) := by
  obtain ⟨I,cat,fil,D,ι,hfin,hinj,hex⟩ := regularComoduleExhaustion K H
  let c : Cocone D := Cocone.mk (ComoduleCat.regular K H) ι
  obtain ⟨hc⟩ := hu c hinj hex
  let t := (F.mapCocone c).ι ≫ (Functor.const I).map e.hom
  refine ⟨{ I := I, D := D ⋙ F, ι := t, colim := ?_,
            dual := fun i => hd _ (hfin i), pure := ?_ }⟩
  · exact IsColimit.ofIsoColimit hc (Cocone.ext e (fun i => rfl))
  · intro Z hZ i
    change Mono ((tensorRight Z).map (F.map (ι.app i) ≫ e.hom))
    rw [Functor.map_comp]
    have : Mono ((tensorRight Z).map (F.map (ι.app i))) := hm _ (hinj i) Z hZ
    infer_instance

end HodgeAtoms
