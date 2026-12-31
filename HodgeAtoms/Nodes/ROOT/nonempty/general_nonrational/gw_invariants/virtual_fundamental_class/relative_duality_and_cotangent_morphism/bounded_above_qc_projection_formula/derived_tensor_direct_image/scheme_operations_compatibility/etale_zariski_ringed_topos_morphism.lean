module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_open_inclusion_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

/-- The canonical morphism from a scheme's small étale ringed topos to its lifted
Zariski ringed topos, given by restriction to the opens on direct images. -/
@[blueprint "etale_zariski_ringed_topos_morphism"]
def etaleZariskiRingedToposMorphism (X : Scheme.{u}) :
    RingedToposMorphism (zariskiLiftedCommRingSheaf.{u,u + 1} X).1
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor) := by
  let Y := (schemeStack X).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology X
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  letI : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y X G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  letI : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
  letI : RepresentablyFlat F := etaleZariskiOpenInclusion_flat X
  let g : GeometricMorphism J K :=
    { L := F.sheafPullback (Type (u + 1)) J K
      R := F.sheafPushforwardContinuous _ J K
      adj := F.sheafAdjunctionContinuous _ J K
      preservesFiniteLimits := Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K }
  let C := X.restrictFunctor ⋙ Over.forget X
  let γ : ∀ W : X.Opens, X.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (X.restrictFunctorΓ.inv.app (op W)).hom
  let η := toSheafify K (structurePresheaf Y)
  let A := (zariskiLiftedCommRingSheaf.{u,u + 1} X).1
  let B := structureSheafCommRing Y
  let h : A ⟶ (F.sheafPushforwardContinuous CommRingCat J K).obj B :=
    ⟨({ app := fun U => CommRingCat.ofHom
          ((γ (e.inverse.obj U.unop)).comp ULift.ringEquiv.toRingHom)
        naturality := by
          intro U V i
          ext a
          change γ (e.inverse.obj V.unop)
              ((X.ringCatSheaf.obj.map (e.inverse.op.map i)) a.down) =
            (structurePresheaf Y).map (G.map (e.inverse.map i.unop)).op
              (γ (e.inverse.obj U.unop) a.down)
          let δ := toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)
          have hd := ConcreteCategory.congr_hom
            (δ.naturality (G.map (e.inverse.map i.unop)).op)
            (γ (e.inverse.obj U.unop) a.down)
          have hl := openRestriction_ringNaturality Y X G (fun _ => rfl)
            (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl) (e.inverse.map i.unop) a.down
          have hX : IsDeligneMumford (schemeStack X) :=
            algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
          let d := (isoSheafify K (structurePresheaf_isSheaf (schemeStack X))).app (op (G.obj (e.inverse.obj V.unop)))
          have hinv : Function.LeftInverse (fun x => d.inv x) (fun x => d.hom x) :=
            fun x => ConcreteCategory.congr_hom d.hom_inv_id x
          exact (hinv.injective (hd.trans hl)).symm } :
        A.obj ⟶ F.op ⋙ structurePresheaf Y) ≫ Functor.whiskerLeft F.op η⟩
  let δ := Classical.choose (ringedDirectImage_precomposition F g rfl)
  exact ⟨g, (RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B |>.symm
    (h ≫ δ.hom.app B)⟩

end HodgeAtoms.SchemeEtaleZariski
