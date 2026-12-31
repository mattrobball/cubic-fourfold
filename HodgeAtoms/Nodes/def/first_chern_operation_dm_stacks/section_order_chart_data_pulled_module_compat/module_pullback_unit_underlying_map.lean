module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_ring_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api
import StacksFrontier.AlgebraicGeometry.Spaces.ChartModuleRestrictionSliceCoherence

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace CategoryTheory.Sheaf
universe w
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

attribute [local irreducible] SheafOfModules.pullback

/-- The scalar-extension unit on the geometric inverse image, viewed as a map
of the underlying sheaves of types. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap"]
def modulePullbackUnitUnderlyingMap (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    φ.geometric.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M) ⟶
    (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj
      ((modulePullback R S φ).obj M) := by
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 _)
      (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
        (modulePullbackRingMap φ).hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{w}
    (F := 𝟭 _) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  exact (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).map
      ((SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit.app
        ((moduleInverseImage φ.geometric R).obj M))

/-- The underlying scalar-extension map is the forgetful image of the unit
of the extension-of-scalars adjunction. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap_apply"]
theorem modulePullbackUnitUnderlyingMap_apply (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 _)
        (modulePullbackRingMap φ).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
          (modulePullbackRingMap φ).hom)
    letI := (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 _) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
    modulePullbackUnitUnderlyingMap φ M =
      (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map
          ((SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit.app
            ((moduleInverseImage φ.geometric R).obj M)) := by
  rfl

attribute [local irreducible] modulePullbackDirectImageAdjunction

/-- The unit of the module pullback adjunction, viewed as a map between the
underlying sheaves of types and identified with the geometric direct image. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitOnTypes"]
def modulePullbackUnitOnTypes (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    U.obj M ⟶ φ.geometric.R.obj (W.obj ((modulePullback R S φ).obj M)) :=
  (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
    ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
      (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app ((modulePullback R S φ).obj M)

/-- The underlying map of the pullback-adjunction unit is obtained by
forgetting the module structure and applying the direct-image identification. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitOnTypes_apply"]
theorem modulePullbackUnitOnTypes_apply (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    modulePullbackUnitOnTypes φ M =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app ((modulePullback R S φ).obj M) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying mate of a module map is the underlying unit followed by
its geometric direct image. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitOnTypes_mate"]
theorem modulePullbackUnitOnTypes_mate (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let adj := modulePullbackDirectImageAdjunction R S φ
    U.map (adj.homEquiv M N a) ≫ (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N =
      modulePullbackUnitOnTypes φ M ≫ φ.geometric.R.map (W.map a) := by
  intro U W adj
  have hn : U.map ((moduleDirectImage φ).map a) ≫
      (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N =
      (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app ((modulePullback R S φ).obj M) ≫
        φ.geometric.R.map (W.map a) := by
    exact (eqToIso (moduleDirectImage_comp_underlying φ)).hom.naturality a
  rw [adj.homEquiv_unit, U.map_comp, Category.assoc, hn, ← Category.assoc,
    ← modulePullbackUnitOnTypes_apply]

/-- The adjoint mate of a module map, forgotten to sheaves of types and
identified with geometric direct image. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackMateOnTypes"]
def modulePullbackMateOnTypes (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    U.obj M ⟶ φ.geometric.R.obj (W.obj N) :=
  (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
    ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N a) ≫
      (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N

/-- The underlying mate is given by forgetting the module mate and applying
the direct-image identification. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackMateOnTypes_apply"]
theorem modulePullbackMateOnTypes_apply (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    modulePullbackMateOnTypes φ M N a =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N a) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N := by
  rfl

/-- The underlying mate is independent of the chosen adjunction and
underlying direct-image identification when these equal the canonical ones. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackMateOnTypes_of_adj"]
theorem modulePullbackMateOnTypes_of_adj (φ : RingedToposMorphism R S)
    (adj : modulePullback R S φ ⊣ moduleDirectImage φ)
    (hadj : adj = modulePullbackDirectImageAdjunction R S φ)
    (idG : moduleDirectImage φ ⋙
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})) ⋙ φ.geometric.R)
    (hid : idG = eqToIso (moduleDirectImage_comp_underlying φ))
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    modulePullbackMateOnTypes φ M N a =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        (adj.homEquiv M N a) ≫ idG.hom.app N := by
  subst adj
  subst idG
  rfl

/-- The underlying mate equals the underlying unit followed by geometric
direct image of the module map. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackMateOnTypes_unit"]
theorem modulePullbackMateOnTypes_unit (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    modulePullbackMateOnTypes φ M N a =
      modulePullbackUnitOnTypes φ M ≫ φ.geometric.R.map (W.map a) := by
  intro W
  rw [modulePullbackMateOnTypes_apply]
  exact modulePullbackUnitOnTypes_mate φ M N a

/-- Evaluating the underlying mate is the same as applying geometric direct
image of the module map to the underlying unit section. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackMateOnTypes_section"]
theorem modulePullbackMateOnTypes_section (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∀ (V : Cᵒᵖ) (x : (U.obj M).obj.obj V),
      (modulePullbackMateOnTypes φ M N a).hom.app V x =
        (φ.geometric.R.map (W.map a)).hom.app V ((modulePullbackUnitOnTypes φ M).hom.app V x) := by
  intro U W V x
  rw [modulePullbackMateOnTypes_unit]
  rfl

/-- The underlying module-adjunction unit is the geometric mate of the
underlying scalar-extension unit. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackUnitOnTypes_geometricMate"]
theorem modulePullbackUnitOnTypes_geometricMate (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    modulePullbackUnitOnTypes φ M =
      φ.geometric.adj.homEquiv (U.obj M) _ (modulePullbackUnitUnderlyingMap φ M) := by
  intro U
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 _)
      (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
        (modulePullbackRingMap φ).hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{w}
    (F := 𝟭 _) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  have hu := modulePullback_unit_underlying φ M
  dsimp only at hu
  rw [φ.geometric.adj.homEquiv_unit, modulePullbackUnitUnderlyingMap_apply]
  apply eq_of_heq
  rw [modulePullbackUnitOnTypes_apply, Stacks.CategoryTheory.eqToIso_hom_app, eqToHom_app]
  exact (comp_eqToHom_heq _ _).trans (heq_of_eq hu)

end CategoryTheory.Sheaf
