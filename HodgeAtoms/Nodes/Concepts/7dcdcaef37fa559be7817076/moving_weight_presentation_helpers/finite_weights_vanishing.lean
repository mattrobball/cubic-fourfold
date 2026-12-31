module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.over_functor_vanishing
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.global_vanishing
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights_coaction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The weight projection of a comodule is the corresponding coefficient of its coaction. -/
theorem weightProj_eq_tensorCoeffEquiv_coact
    {R : Type u} [CommSemiring R] {G : Type v} [CommGroup G]
    {M : Type w} [AddCommMonoid M] [Module R M]
    [TauCeti.Comodule R (MonoidAlgebra R G) M] (g : G) (m : M) :
    TauCeti.Comodule.weightProj R G M g m =
      TauCeti.Comodule.tensorCoeffEquiv R G M (TauCeti.Comodule.coact m) g := by
  rw [TauCeti.Comodule.weightProj_apply, TauCeti.Comodule.tensorCoeffEquiv_apply]

/-- For a finite locally free equivariant module on a finite-type separated DM stack, equipped
with a finite affine étale chart cover on which it is free with finitely many basis sections,
only finitely many weight projectors are nonzero. -/
theorem exists_finset_moduleWeightProjector_eq_zero_of_chart_cover
    {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H)
    (m : ℕ) (C : Fin m → AffineEtaleChart (OnBase F).X)
    (Ik : Fin m → Type (u + 1)) (hfin : ∀ k, Fintype (Ik k))
    (hCov : (etaleTopology (OnBase F).X.toSchPseudofunctor).CoversTop
      (fun k => (C k).object))
    (e : ∀ k, SheafOfModules.free
      (R := (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)).over
        (C k).object)
      (Ik k) ≅ H.over (C k).object) :
    ∃ S : Finset (Fin r →₀ ℤ), ∀ χ : Fin r →₀ ℤ, χ ∉ S →
      moduleWeightProjector r F hF.1 H hH lin (Multiplicative.ofAdd χ) = 0 := by
  classical
  let X := (OnBase F).X
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  haveI : ∀ k, Fintype (Ik k) := hfin
  let Λ := TauCeti.SplitTorus.characterGroup (Fin r)
  obtain ⟨coact, hproj⟩ :=
    exists_chart_comodule_and_projector hF H hH lin m C
  let b (k : Fin m) (j : Ik k) : H.val.obj (op (C k).object) :=
    (SheafOfModules.ιFree (R := R.over (C k).object) j ≫ (e k).hom).val.app
      (op (Over.mk (𝟙 (C k).object)))
      (1 : (R.over (C k).object).obj.obj (op (Over.mk (𝟙 (C k).object))))
  let f (k : Fin m) (j : Ik k) : Λ →₀ H.val.obj (op (C k).object) :=
    letI : Module (C k).A (H.val.obj (op (C k).object)) :=
      Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
    letI : TauCeti.Comodule (C k).A (MonoidAlgebra (C k).A Λ)
        (H.val.obj (op (C k).object)) := coact k
    TauCeti.Comodule.tensorCoeffEquiv (C k).A Λ (H.val.obj (op (C k).object))
      (TauCeti.Comodule.coact (b k j))
  have hweight (k : Fin m) (j : Ik k) (ψ : Λ) :
      letI : Module (C k).A (H.val.obj (op (C k).object)) :=
        Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
      letI : TauCeti.Comodule (C k).A (MonoidAlgebra (C k).A Λ)
          (H.val.obj (op (C k).object)) := coact k
      TauCeti.Comodule.weightProj (C k).A Λ (H.val.obj (op (C k).object)) ψ (b k j) =
        f k j ψ := by
    letI : Module (C k).A (H.val.obj (op (C k).object)) :=
      Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
    letI : TauCeti.Comodule (C k).A (MonoidAlgebra (C k).A Λ)
        (H.val.obj (op (C k).object)) := coact k
    exact weightProj_eq_tensorCoeffEquiv_coact ψ (b k j)
  let Sf : Finset (Fin r →₀ ℤ) :=
    (Finset.univ : Finset (Fin m)).biUnion fun k =>
      (Finset.univ : Finset (Ik k)).biUnion fun j =>
        (f k j).support.image Multiplicative.toAdd
  refine ⟨Sf, ?_⟩
  intro χ hχ_notin
  let P : H ⟶ H :=
    moduleWeightProjector r F hF.1 H hH lin (Multiplicative.ofAdd χ)
  have hnotsupport (k : Fin m) (j : Ik k) :
      f k j (Multiplicative.ofAdd χ) = 0 := by
    by_contra hne
    have hmem : (Multiplicative.ofAdd χ) ∈ (f k j).support :=
      Finsupp.mem_support_iff.mpr hne
    have hχmem : χ ∈ Sf := by
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      refine Finset.mem_image.mpr ⟨Multiplicative.ofAdd χ, hmem, ?_⟩
      exact toAdd_ofAdd χ
    exact hχ_notin hχmem
  have hP_b (k : Fin m) (j : Ik k) :
      (P.val.app (op (C k).object)) (b k j) = 0 := by
    letI : Module (C k).A (H.val.obj (op (C k).object)) :=
      Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
    letI : TauCeti.Comodule (C k).A (MonoidAlgebra (C k).A Λ)
        (H.val.obj (op (C k).object)) := coact k
    calc (P.val.app (op (C k).object)) (b k j)
        = ((moduleWeightProjector r F hF.1 H hH lin (Multiplicative.ofAdd χ)).val.app
            (op (C k).object)) (b k j) := rfl
      _ = TauCeti.Comodule.weightProj (C k).A Λ (H.val.obj (op (C k).object))
            (Multiplicative.ofAdd (Multiplicative.ofAdd χ)) (b k j) :=
          hproj k (Multiplicative.ofAdd χ) (b k j)
      _ = f k j (Multiplicative.ofAdd χ) := hweight k j (Multiplicative.ofAdd χ)
      _ = 0 := hnotsupport k j
  have hmap_zero (k : Fin m) :
      (SheafOfModules.overFunctor R (C k).object).map P = 0 :=
    overFunctor_map_eq_zero_of_free_basis H (C k).object (e k) P (fun j => by
      change (P.val.app (op (C k).object)) (b k j) = 0
      exact hP_b k j)
  exact endomorphism_eq_zero_of_overFunctor_zero_on_cover H
    (fun k => (C k).object) hCov P hmap_zero

end HodgeAtoms
