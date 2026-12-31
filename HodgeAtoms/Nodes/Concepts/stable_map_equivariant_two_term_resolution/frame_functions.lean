module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.functions_map

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Stack
namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a cartesian section pair identifies sections of the direct image of the structure module with functions on the presenting scheme, compatibly with base multiplication and the unit. -/
theorem frameFunctionsOnChart {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    {A B : Scheme.{u}} (i : yoneda.obj A ⟶ V.V.obj) (j : yoneda.obj B ⟶ W.V.obj)
    (π : B ⟶ A) (hπ : yoneda.map π ≫ i = j ≫ s.1.hom)
    (hcart : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : U ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s)) :
    let O := structureSheafCommRing X.toSchPseudofunctor
    let P := structureSheafCommRing Y.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism f hX hY
    let N := SheafOfModules.unit (ringCatSheaf O)
    let M := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf P))
    let ε : N ⟶ M := moduleDirectImageLaxMonoidalEpsilon φ
    let F := SheafOfModules.toSheaf (ringCatSheaf P) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let pt := (sectionPairsToEtaleInverseImage hX hY f V).hom.app (op W) s
    let ev : M.val.obj (op V) → P.obj.obj (op W) := fun x =>
      evaluateDirectImageSection (F := F.obj (SheafOfModules.unit (ringCatSheaf P)))
        φ.geometric pt x
    let t := (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op V)
    let t' := (toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op W)
    ∀ (u : O.obj.obj (op V) ≃+* Γ(A, ⊤)) (v : P.obj.obj (op W) ≃+* Γ(B, ⊤)),
      (∀ a : globalFunctions V.V.obj, u (t a) =
        a.val (V.V.obj.elementsMk (op A) (i.app (op A) (𝟙 A)))) →
      (∀ a : globalFunctions W.V.obj, v (t' a) =
        a.val (W.V.obj.elementsMk (op B) (j.app (op B) (𝟙 B)))) →
      Function.Surjective t →
      ∃ E : M.val.obj (op V) ≃+ Γ(B, ⊤),
        (∀ x, E x = v (ev x)) ∧
        (∀ (b : (ringCatSheaf O).obj.obj (op V)) (x : M.val.obj (op V)),
          E (b • x) = π.appTop.hom (u b) * E x) ∧
        ∀ x, E (ε.val.app (op V) x) = π.appTop.hom (u x) := by
  intro O P φ N M ε F pt ev t t' u v hu hv ht
  let k := cotangentPulledBackRingSections φ.geometric φ.structureMap pt
  have hk (b : O.obj.obj (op V)) : v (k b) = π.appTop.hom (u b) := by
    obtain ⟨a, rfl⟩ := ht b
    have he : k (t a) = t' (globalFunctionsMap s.1.hom a) :=
      (sectionPairRingEvaluation f hX hY).2 V W s a
    rw [he, hv, hu]
    exact schemeChart_functions_map j i s.1.hom π hπ a
  have hlin := evaluateDirectImageSection_linear φ (SheafOfModules.unit (ringCatSheaf P)) pt
  have hadd : ∀ x y, ev (x + y) = ev x + ev y := hlin.1
  have hsm : ∀ (b : (ringCatSheaf O).obj.obj (op V)) (x : M.val.obj (op V)),
      ev (b • x) = k b * ev x := hlin.2
  have he : Function.Bijective ev :=
    evaluateDirectImageSection_sectionPair_bijective f hX hY V W s hcart
      (F.obj (SheafOfModules.unit (ringCatSheaf P)))
  let E : M.val.obj (op V) ≃+ Γ(B, ⊤) :=
    { Equiv.ofBijective (fun x => v (ev x)) (v.bijective.comp he) with
      map_add' := fun x y => by change v (ev (x+y)) = _; rw [hadd, map_add]; rfl }
  refine ⟨E, fun _ => rfl, ?_, ?_⟩
  · intro b x
    change v (ev (b • x)) = π.appTop.hom (u b) * v (ev x)
    rw [hsm, map_mul, hk]
  intro x
  have heps : ev (ε.val.app (op V) x) = k x :=
    (congrArg ev (moduleDirectImageLaxMonoidalEpsilon_forget_app φ (op V) x)).trans
      (evaluateDirectImageSection_ring φ.geometric φ.structureMap pt x)
  exact (congrArg v heps).trans (hk x)

end HodgeAtoms
