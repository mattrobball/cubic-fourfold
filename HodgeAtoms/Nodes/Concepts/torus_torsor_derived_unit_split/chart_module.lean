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

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A retraction on functions linear over the base induces a retraction on sections
of the direct image of the structure sheaf at the given section pair. -/
theorem torsor_chart_module_retraction {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    {A B : Scheme.{u}} (i : yoneda.obj A ⟶ V.V.obj) (j : yoneda.obj B ⟶ W.V.obj)
    (π : B ⟶ A) (hπ : yoneda.map π ≫ i = j ≫ s.1.hom)
    (r : Γ(B, ⊤) →+ Γ(A, ⊤))
    (hl : ∀ b a, r (π.appTop.hom b * a) = b * r a)
    (hr : ∀ b, r (π.appTop.hom b) = b) :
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
      ∃ ρ : M.val.obj (op V) ⟶ N.val.obj (op V),
        (∀ x, ρ (ε.val.app (op V) x) = x) ∧ ∀ x, u (ρ x) = r (v (ev x)) := by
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
  let l : M.val.obj (op V) →ₗ[(ringCatSheaf O).obj.obj (op V)] N.val.obj (op V) :=
    { toFun := fun x => u.symm (r (v (ev x)))
      map_add' := by
        intro x y
        rw [hadd, map_add, map_add, map_add]
      map_smul' := by
        intro b x
        change u.symm (r (v (ev (b • x)))) = (show O.obj.obj (op V) from b) * u.symm (r (v (ev x)))
        apply u.injective
        rw [u.apply_symm_apply, hsm, map_mul, hk, hl, map_mul, u.apply_symm_apply] }
  refine ⟨ModuleCat.ofHom (R := (ringCatSheaf O).obj.obj (op V)) (X := M.val.obj (op V)) (Y := N.val.obj (op V)) l, ?_, fun x => u.apply_symm_apply _⟩
  intro x
  have he : ev (ε.val.app (op V) x) = k x :=
    (congrArg ev (moduleDirectImageLaxMonoidalEpsilon_forget_app φ (op V) x)).trans
      (evaluateDirectImageSection_ring φ.geometric φ.structureMap pt x)
  change u.symm (r (v (ev (ε.val.app (op V) x)))) = x
  rw [he, hk, hr, u.symm_apply_apply]

end HodgeAtoms.Stack
