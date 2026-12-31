module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_gamma_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.unit_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_atlas_split
    (U : Scheme.{u}) [IsAffine U]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (O(U)))]
    (F : SheafOfModules.{u+1} (O(U)))
    (hF : SheafOfModules.isFiniteLocallyFree (O(U)) F) :
    let D := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (O(U))) 0
    let P := D.obj (SheafOfModules.unit (O(U)))
    ∃ (n : ℕ) (s : D.obj F ⟶ ⨁ (fun _ : Fin n => P))
      (r : (⨁ (fun _ : Fin n => P)) ⟶ D.obj F), s ≫ r = 𝟙 _ := by
  intro D P
  have split (R : Type (u+1)) [CommRing R] (M : ModuleCat.{u+1} R)
      [Module.Finite R M] [Module.Projective R M] :
      ∃ (n : ℕ) (s : Fin n → (M ⟶ ModuleCat.of R R))
        (r : Fin n → (ModuleCat.of R R ⟶ M)), ∑ i, s i ≫ r i = 𝟙 M := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨v, hv⟩ := Module.projective_lifting_property f (LinearMap.id : M →ₗ[R] M) hf
    refine ⟨n, fun i => ModuleCat.ofHom ((LinearMap.proj i).comp v),
      fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (f (Pi.single i 1))), ?_⟩
    apply ModuleCat.hom_ext
    ext x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    change ∑ i : Fin n, v x i • f (Pi.single i 1) = x
    have hx : v x = ∑ i : Fin n, v x i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have heq : f (∑ i : Fin n, v x i • Pi.single i (1 : R)) = x :=
      (congrArg f hx.symm).trans (DFunLike.congr_fun hv x)
    simp only [map_sum, map_smul] at heq
    exact heq
  let X := schemeStack U
  let L := SheafOfModules.unit (O(U))
  have hL : SheafOfModules.isFiniteLocallyFree (O(U)) L := by
    refine ⟨?_, Stacks.SheafOfModules.Site.unit_isFinitePresentation (R := O(U))⟩
    exact Stacks.Modules.isLocallyFree_of_free_iso_family
      (R := O(U)) (M := L)
      (I := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (A := fun _ => PUnit.{u + 2}) id
      (Stacks.SheafOfModules.Site.unitQuasicoherentData (R := O(U))).coversTop
      (fun Y => Stacks.SheafOfModules.Site.freePUnitIso (R := (O(U)).over Y) ≪≫
        Stacks.SheafOfModules.FiniteTypeKernel.unitOverIso Y)
  have hAff : IsAffineEtaleObject (I(U)) :=
    (isAffineEtaleObject_iff _).mpr
      ⟨U, inferInstance, ⟨eqToIso (schemeEtaleComparisonFunctor_obj_V U (Scheme.Etale.mk (𝟙 U)))⟩⟩
  obtain ⟨hfin, hproj⟩ := etaleAffineSectionsFiniteProjectiveCommRing (D(U)) F hF (I(U)) hAff
  let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (I(U)))
  let ev := SheafOfModules.evaluation (O(U)) (op (I(U)))
  obtain ⟨n, s, r, hr⟩ := @split R _ (ev.obj F) hfin hproj
  choose a ha using fun i => (HodgeAtoms.affineEtaleGamma_bijective U hF hL).2 (s i)
  choose b hb using fun i => (HodgeAtoms.affineEtaleGamma_bijective U hL hF).2 (r i)
  have h : ∑ i, a i ≫ b i = 𝟙 F := by
    apply (HodgeAtoms.affineEtaleGamma_bijective U hF hF).1
    change ev.map _ = ev.map _
    have ea (i) : ev.map (a i) = s i := ha i
    have eb (i) : ev.map (b i) = r i := hb i
    simp only [Functor.map_sum, Functor.map_comp, ea, eb]
    exact hr
  refine ⟨n, biproduct.lift (fun i => D.map (a i)), biproduct.desc (fun i => D.map (b i)), ?_⟩
  rw [biproduct.lift_desc]
  have hD := (congrArg D.map h).trans (D.map_id F)
  simp only [Functor.map_sum, Functor.map_comp] at hD
  exact hD

end HodgeAtoms.Stack
