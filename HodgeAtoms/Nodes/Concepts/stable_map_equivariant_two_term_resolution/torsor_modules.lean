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

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_filtration

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class

public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.linearized_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.local_tensor_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.coaction_linearized
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_charts
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cartesian_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
import Mathlib.Tactic.Choose
open TauCeti (ComoduleCat)

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- Transport the regular coaction comparison across an isomorphism of underlying vector spaces intertwining the two comultiplications. -/
theorem frameTransportRegularChart {C E : Type*} [Category C] [Category E]
    {Z Z' : ModuleCat.{0} ℂ} (R : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ)
    (w : Z ≅ Z') (d : Z ⟶ R.obj Z) (d' : Z' ⟶ R.obj Z')
    (hw : d ≫ R.map w.hom = w.hom ≫ d')
    (N : ModuleCat.{0} ℂ ⥤ C) (P : C ⥤ E) (G : ModuleCat.{0} ℂ ⥤ E)
    {X : C} (i : X ⟶ N.obj Z) (b : G.obj Z ≅ P.obj X) (e : R ⋙ G ≅ N ⋙ P)
    (h : b.hom ≫ P.map i = G.map d ≫ e.hom.app Z) :
    (G.mapIso w.symm ≪≫ b).hom ≫ P.map (i ≫ N.map w.hom) =
      G.map d' ≫ e.hom.app Z' := by
  have he : e.hom.app Z ≫ P.map (N.map w.hom) =
      G.map (R.map w.hom) ≫ e.hom.app Z' := (e.hom.naturality w.hom).symm
  change (G.map w.inv ≫ b.hom) ≫ _ = _
  rw [Functor.map_comp,Category.assoc,← Category.assoc b.hom,h,Category.assoc,he,
    ← Category.assoc (G.map d),← Functor.map_comp,hw,Functor.map_comp,Category.assoc,
    ← Category.assoc (G.map w.inv),← Functor.map_comp,w.inv_hom_id,G.map_id,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth affine group torsor on a complex Deligne–Mumford stack with equivariant classifying map, there is a coalgebra and a comodule functor identifying the regular comodule with the atlas algebra. Finite comodules give duals of linearized vector bundles and étale locally the functor comes from a colimit preserving functor of vector spaces. -/
theorem frameTorsorAssociatedModules
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (fr : EquivariantFrameClassifyingMap (M := M) a p) :
    let L := fun B => DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht B
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H) (_ : Coalgebra ℂ H)
    (F : ComoduleCat.{0,0,0} ℂ H ⥤ DifferentialStackModules M.X)
    (_ : F.obj (ComoduleCat.regular ℂ H) ≅ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
        (𝟙_ (DifferentialStackModules (schemeStack p.U))))
    (_ : ∀ V : ComoduleCat.{0,0,0} ℂ H, Module.Finite ℂ V →
      ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧ Nonempty (L B)) ∧
      Nonempty (ExactPairing (F.obj V) B))
    (J : Type) (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (_ : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (_ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (G : ∀ j, ModuleCat.{0} ℂ ⥤ DifferentialStackModules (schemeStack (V j)))
    (_ : ∀ j, PreservesColimitsOfSize.{1,1} (G j)), Nonempty (∀ j, F ⋙ Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j))) ≅
      forget₂ (ComoduleCat.{0,0,0} ℂ H) (ModuleCat.{0} ℂ) ⋙ G j) := by
  have := fr.aff
  have := fr.sm
  have hp := (frameAtlasOfCartesian fr.D p.map fr.g fr.cart).2.2
  obtain ⟨J,A,v,ha,hv,hl,hj⟩ := frameSplitEtaleCharts hM p
  obtain ⟨D,n,hcop,hreg,⟨l⟩⟩ := frameLinearizedAtlasCoaction hM a hG ht p fr A v hv hl
  choose G hG' η b e hi hd using fun j =>
    frameLocalTensorComparison hM p hp A v hv j D n hcop (hreg j)
  let Z := ModuleCat.of ℂ D.H
  let R := tensorRight Z
  let d : Z ⟶ R.obj Z := ModuleCat.ofHom (Coalgebra.comul (R := ℂ) (A := D.H))
  let Z' := @ModuleCat.of ℂ _ D.H (Module.addCommMonoidToAddCommGroup ℂ) (inferInstanceAs (Module ℂ D.H))
  let w : Z ≅ Z' :=
    { hom := @ModuleCat.ofHom ℂ _ Z Z' Z.isAddCommGroup Z.isModule Z'.isAddCommGroup Z'.isModule (LinearMap.id : D.H →ₗ[ℂ] D.H)
      inv := @ModuleCat.ofHom ℂ _ Z' Z Z'.isAddCommGroup Z'.isModule Z.isAddCommGroup Z.isModule (LinearMap.id : D.H →ₗ[ℂ] D.H)
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }
  let d' : Z' ⟶ R.obj Z' := @ModuleCat.ofHom ℂ _ Z' (R.obj Z') Z'.isAddCommGroup Z'.isModule (R.obj Z').isAddCommGroup (R.obj Z').isModule (Coalgebra.comul (R := ℂ) (A := D.H))
  have hw : d ≫ R.map w.hom = w.hom ≫ d' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (LinearMap.id : D.H →ₗ[ℂ] D.H).rTensor D.H
      (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) x
    rw [LinearMap.rTensor_id]
    rfl
  refine frameAssociatedModulesOfLocalData hM a hG ht _ D.H n.N A v hv hj G η n.δ
    (n.coact ≫ n.N.map w.hom) (fun j => (G j).mapIso w.symm ≪≫ b j) e ?_ hd ?_
  · intro j
    exact frameTransportRegularChart R w d d' hw n.N _ (G j) n.coact (b j) (e j) (hi j)
  · exact fun W _ => frameCoactionLinearized (H := D.H) hM a hG ht n.N n.δ l.lin l.naturality l.compatible W

end HodgeAtoms
