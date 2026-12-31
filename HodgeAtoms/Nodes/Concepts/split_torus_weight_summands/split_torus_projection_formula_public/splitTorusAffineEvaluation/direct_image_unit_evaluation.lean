module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api

/-!
# Sections of the direct image of the structure sheaf at a cartesian section pair

For a morphism `f : Y ⟶ X` of Deligne-Mumford stacks, sections of `f_* O_Y` over an étale chart
`V` of `X` are the functions on an étale chart `U` of `Y` that carries a cartesian section pair
over `V`.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Limits MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Sections of the direct image of the structure sheaf, one for each endomorphism of the structure
sheaf as a module over itself (the unit map followed by the direct image of the endomorphism): at a
cartesian section pair over an étale chart `V`, they evaluate to the values of the endomorphisms at
`1`, and evaluation is additive, bijective and linear over the functions on `V`. -/
theorem directImageUnit_evaluation {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    let OX := structureSheafCommRing X.toSchPseudofunctor
    let OY := structureSheafCommRing Y.toSchPseudofunctor
    let N := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj
      (SheafOfModules.unit (ringCatSheaf OY))
    let ε : SheafOfModules.unit (ringCatSheaf OX) ⟶ N :=
      moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism f hX hY)
    ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (s : (sectionPairPresheaf f V hX hY).obj (op U)),
        (∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
          Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s)) →
        ∃ E : N.val.obj (op V) ≃+ OY.obj.obj (op U),
          (∀ (a : globalFunctions V.V.obj) (x : N.val.obj (op V)),
            E ((show (ringCatSheaf OX).obj.obj (op V) from
              (toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op V) a) • x) =
              (show OY.obj.obj (op U) from (toSheafify (etaleTopology Y.toSchPseudofunctor)
                (structurePresheaf Y.toSchPseudofunctor)).app (op U)
                  (globalFunctionsMap s.1.hom a)) * E x) ∧
          ∀ m, E ((N.unitHomEquiv (ε ≫ (Sheaf.moduleDirectImage
              (inducedEtaleRingedToposMorphism f hX hY)).map m)).eval (op V)) =
            (show OY.obj.obj (op U) from
              ((SheafOfModules.unit (ringCatSheaf OY)).unitHomEquiv m).eval (op U)) := by
  intro OX OY N ε V U s hcart
  let φ := inducedEtaleRingedToposMorphism f hX hY
  let pt := (sectionPairsToEtaleInverseImage hX hY f V).hom.app (op U) s
  let F := SheafOfModules.toSheaf (ringCatSheaf OY) ⋙
    sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  let ev : N.val.obj (op V) → OY.obj.obj (op U) := fun x =>
    evaluateDirectImageSection (F := F.obj (SheafOfModules.unit (ringCatSheaf OY)))
      φ.geometric pt x
  have hbij : Function.Bijective ev :=
    evaluateDirectImageSection_sectionPair_bijective f hX hY V U s hcart
      (F.obj (SheafOfModules.unit (ringCatSheaf OY)))
  have hlin := evaluateDirectImageSection_linear φ (SheafOfModules.unit (ringCatSheaf OY)) pt
  have hadd : ∀ x y : N.val.obj (op V), ev (x + y) = ev x + ev y := hlin.1
  have hsmul : ∀ (b : OX.obj.obj (op V)) (x : N.val.obj (op V)),
      ev ((show (ringCatSheaf OX).obj.obj (op V) from b) • x) =
        cotangentPulledBackRingSections φ.geometric φ.structureMap pt b * ev x := hlin.2
  have hring : ∀ a : globalFunctions V.V.obj,
      cotangentPulledBackRingSections φ.geometric φ.structureMap pt
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) a) =
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op U) (globalFunctionsMap s.1.hom a) :=
    fun a => (sectionPairRingEvaluation f hX hY).2 V U s a
  -- the direct image unit evaluates to `1`
  have hone : ev (ε.val.app (op V) (1 : (ringCatSheaf OX).obj.obj (op V))) = 1 := by
    have h1 := moduleDirectImageLaxMonoidalEpsilon_forget_app φ (op V)
      (1 : (ringCatSheaf OX).obj.obj (op V))
    refine (congrArg ev h1).trans ?_
    refine (evaluateDirectImageSection_ring φ.geometric φ.structureMap pt
      (1 : OX.obj.obj (op V))).trans ?_
    exact map_one (cotangentPulledBackRingSections φ.geometric φ.structureMap pt)
  have hmap : ∀ (m : SheafOfModules.unit (ringCatSheaf OY) ⟶ SheafOfModules.unit (ringCatSheaf OY))
      (x : N.val.obj (op V)),
      ev (((Sheaf.moduleDirectImage φ).map m).val.app (op V) x) =
        m.val.app (op U) (ev x) := by
    intro m x
    refine (congrArg ev (moduleDirectImage_map_app φ m (op V) x)).trans ?_
    exact evaluateDirectImageSection_map φ.geometric (F.map m) pt x
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' ev hadd) hbij, fun a x => ?_, fun m => ?_⟩
  · exact (hsmul _ x).trans (congrArg (· * ev x) (hring a))
  · refine (hmap m _).trans ?_
    exact congrArg (fun y => m.val.app (op U) y) hone

/-- Sections of the direct image of the structure sheaf, one for each endomorphism of the structure
sheaf as a module over itself: at a cartesian section pair over an étale chart `V`, they evaluate to
the values of the endomorphisms at `1`, and evaluation is additive, bijective and linear over the
functions on `V`. -/
theorem exists_directImageUnit_evaluation {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    let OX := structureSheafCommRing X.toSchPseudofunctor
    let OY := structureSheafCommRing Y.toSchPseudofunctor
    let N := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj
      (SheafOfModules.unit (ringCatSheaf OY))
    ∃ σ : (SheafOfModules.unit (ringCatSheaf OY) ⟶ SheafOfModules.unit (ringCatSheaf OY)) →
        N.sections,
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (s : (sectionPairPresheaf f V hX hY).obj (op U)),
        (∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
          Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s)) →
        ∃ E : N.val.obj (op V) ≃+ OY.obj.obj (op U),
          (∀ (a : globalFunctions V.V.obj) (x : N.val.obj (op V)),
            E ((show (ringCatSheaf OX).obj.obj (op V) from
              (toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op V) a) • x) =
              (show OY.obj.obj (op U) from (toSheafify (etaleTopology Y.toSchPseudofunctor)
                (structurePresheaf Y.toSchPseudofunctor)).app (op U)
                  (globalFunctionsMap s.1.hom a)) * E x) ∧
          ∀ m, E ((σ m).eval (op V)) =
            (show OY.obj.obj (op U) from
              ((SheafOfModules.unit (ringCatSheaf OY)).unitHomEquiv m).eval (op U)) := by
  intro OX OY N
  exact ⟨fun m => N.unitHomEquiv (moduleDirectImageLaxMonoidalEpsilon
    (inducedEtaleRingedToposMorphism f hX hY) ≫
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).map m),
    directImageUnit_evaluation f hX hY⟩

end HodgeAtoms.Stack
