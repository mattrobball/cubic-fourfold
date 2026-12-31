module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import TauCeti.Algebra.Homology.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_comparison.ringed_topos.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.ringed_map
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

/-!
# The derived pullback of a complex and the termwise pullback of modules on stacks
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY
local notation "cochain" => ComplexShape.up ℤ
local notation "Oh(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X U : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom U X) (hX : IsDeligneMumford X)
  (hU : IsDeligneMumford U)

theorem moduleDirectImage_additive : (moduleDirectImage Φ(p, hX, hU)).Additive :=
  (modulePullback_moduleDirectImage_additive p hX hU).2

attribute [local instance] dmModulePullback_additive moduleDirectImage_additive

theorem modulePullback_induced_additive : (modulePullback _ _ Φ(p, hX, hU)).Additive :=
  (modulePullback_moduleDirectImage_additive p hX hU).1

attribute [local instance] modulePullback_induced_additive

unseal dmModulePullback in
/-- The comparison from the derived pullback of a complex to the termwise pullback. -/
noncomputable def dmPullbackCochain (C : CochainComplex (DifferentialStackModules X) ℤ) :
    (dmStackDerivedPullback p hX hU).obj (DerivedCategory.Q.obj C) ⟶
      DerivedCategory.Q.obj (((dmModulePullback p hX hU).mapHomologicalComplex cochain).obj C) :=
  (ringedToposPullbackCochainComparison _ _ Φ(p, hX, hU)).app C

unseal dmModulePullback in
/-- For a flat morphism the derived pullback is computed termwise. -/
theorem dmPullbackCochain_isIso
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (C : CochainComplex (DifferentialStackModules X) ℤ) : IsIso (dmPullbackCochain p hX hU C) := by
  have := (representableFlat_modulePullback_exact p hX hU hp).1
  have := (representableFlat_modulePullback_exact p hX hU hp).2
  have := exactPullbackCochainComparison_isIso _ _ Φ(p, hX, hU)
  exact inferInstanceAs (IsIso ((ringedToposPullbackCochainComparison _ _ Φ(p, hX, hU)).app C))

unseal dmModulePullback in
private theorem dmPullbackCochain_homology_aux (n : ℤ)
    (raw : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor) Φ(p, hX, hU) ≅
      ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor) Φ(p, hX, hU) ⋙
        DerivedCategory.homologyFunctor (DifferentialStackModules U) n)
    (hr : IsDerivedPullbackHomologyComparison.{u + 1} Φ(p, hX, hU) n raw)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback p hX hU ≅
      dmStackDerivedPullback p hX hU ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules U) n)
    (he : HEq ep raw) [(dmModulePullback p hX hU).PreservesHomology]
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    ep.hom.app (DerivedCategory.Q.obj C) ≫
        (DerivedCategory.homologyFunctor (DifferentialStackModules U) n).map
          (dmPullbackCochain p hX hU C) ≫
        (DerivedCategory.homologyFunctorFactors (DifferentialStackModules U) n).hom.app
          (((dmModulePullback p hX hU).mapHomologicalComplex cochain).obj C) =
      (dmModulePullback p hX hU).map
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app C) ≫
        ((C.sc n).mapHomologyIso (dmModulePullback p hX hU)).inv := by
  obtain ⟨hP, hA⟩ := IsDerivedPullbackHomologyComparison.exists _ _ _ hr
  have h : ep = raw := eq_of_heq he
  subst h
  exact hA C

/-- A normalized comparison of the homology of derived pullbacks is, on complexes, the comparison of
the homology of termwise pullbacks. -/
theorem dmPullbackCochain_homology (n : ℤ)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback p hX hU ≅
      dmStackDerivedPullback p hX hU ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules U) n)
    (hp : IsDerivedPullbackHomologyComparison.{u + 1} Φ(p, hX, hU) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    [(dmModulePullback p hX hU).PreservesHomology]
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    ep.hom.app (DerivedCategory.Q.obj C) ≫
        (DerivedCategory.homologyFunctor (DifferentialStackModules U) n).map
          (dmPullbackCochain p hX hU C) ≫
        (DerivedCategory.homologyFunctorFactors (DifferentialStackModules U) n).hom.app
          (((dmModulePullback p hX hU).mapHomologicalComplex cochain).obj C) =
      (dmModulePullback p hX hU).map
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app C) ≫
        ((C.sc n).mapHomologyIso (dmModulePullback p hX hU)).inv := by
  refine dmPullbackCochain_homology_aux p hX hU n _ hp ep ?_ C
  simp only [eq_mp_eq_cast]
  exact (cast_heq _ ep).symm

unseal dmModulePullback in
/-- The comparison for the pullback named by its construction, and for the sealed pullback. -/
private theorem dmPullbackCochain_heq :
    HEq (fun C => (ringedToposPullbackCochainComparison _ _ Φ(p, hX, hU)).app C)
      (fun C => dmPullbackCochain p hX hU C) := HEq.rfl

unseal dmModulePullback in
/-- A map between values of the sealed pullbacks, read as a map between values of the pullbacks named
by their construction. -/
theorem dmModulePullback_hom_heq {M N : DifferentialStackModules X}
    (f : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj N) :
    @HEq ((modulePullback _ _ Φ(p, hX, hU)).obj M ⟶ (modulePullback _ _ Φ(a, hX, hU)).obj N) f
      ((dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj N) f := HEq.rfl

private theorem coinductionRingedToposMap_heq {X U : StackInGroupoids.{0}}
    (p a : StackInGroupoids.Hom U X) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (K : DerivedCategory (DifferentialStackModules X))
    (k : (dmStackDerivedPullback p hX hU).obj K ⟶ (dmStackDerivedPullback a hX hU).obj K) :
    HEq (coinductionRingedToposMap p a hX hU K k) k := by
  unfold coinductionRingedToposMap
  exact HEq.rfl

/-- A derived isomorphism between the pullbacks along two maps of stacks which is given by maps of the
terms, followed by the comparison with the termwise pullback, is the comparison followed by the map of
complexes given by the maps of the terms. -/
theorem derivedIso_comp_dmPullbackCochain
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (f : ∀ n : ℤ, (dmModulePullback p hX hU).obj (C.X n) ⟶ (dmModulePullback a hX hU).obj (C.X n))
    (hf : ∀ n : ℤ, (dmModulePullback p hX hU).map (C.d n (n + 1)) ≫ f (n + 1) =
      f n ≫ (dmModulePullback a hX hU).map (C.d n (n + 1)))
    (i : (dmStackDerivedPullback p hX hU).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback a hX hU).obj (DerivedCategory.Q.obj C))
    (hi : ∃ (m : ((modulePullback Oh(X) Oh(U) Φ(p, hX, hU)).mapHomologicalComplex cochain).obj C ⟶
          ((modulePullback Oh(X) Oh(U) Φ(a, hX, hU)).mapHomologicalComplex cochain).obj C)
        (_ : ∀ n, HEq (m.f n) (f n))
        (h₁ : IsIso ((ringedToposPullbackCochainComparison Oh(X) Oh(U) Φ(p, hX, hU)).app C))
        (h₂ : IsIso ((DerivedCategory.Q (C := DifferentialStackModules U)).map m))
        (h₃ : IsIso ((ringedToposPullbackCochainComparison Oh(X) Oh(U) Φ(a, hX, hU)).app C)),
      HEq ((ringedToposTotalLeftPullback Oh(X) Oh(U) Φ(p, hX, hU)).mapIso
          (Iso.refl (DerivedCategory.Q.obj C)).symm ≪≫
        @asIso _ _ _ _ ((ringedToposPullbackCochainComparison Oh(X) Oh(U) Φ(p, hX, hU)).app C) h₁ ≪≫
        @asIso _ _ _ _ ((DerivedCategory.Q (C := DifferentialStackModules U)).map m) h₂ ≪≫
        (@asIso _ _ _ _ ((ringedToposPullbackCochainComparison Oh(X) Oh(U) Φ(a, hX, hU)).app C) h₃).symm ≪≫
        (ringedToposTotalLeftPullback Oh(X) Oh(U) Φ(a, hX, hU)).mapIso
          (Iso.refl (DerivedCategory.Q.obj C))) i) :
    i.hom ≫ dmPullbackCochain a hX hU C = dmPullbackCochain p hX hU C ≫
      DerivedCategory.Q.map (termwiseHom (dmModulePullback p hX hU) (dmModulePullback a hX hU) C f
        hf) :=
  derivedIso_hom_comp_comparison Φ(p, hX, hU) Φ(a, hX, hU) (dmModulePullback p hX hU)
    (dmModulePullback a hX hU) (dmStackDerivedPullback p hX hU) (dmStackDerivedPullback a hX hU)
    (dmModulePullback_def p hX hU).symm (dmModulePullback_def a hX hU).symm rfl rfl
    (modulePullback_induced_additive p hX hU) (modulePullback_induced_additive a hX hU)
    (dmModulePullback_additive p hX hU) (dmModulePullback_additive a hX hU)
    (dmPullbackCochain p hX hU) (dmPullbackCochain_heq p hX hU)
    (dmPullbackCochain a hX hU) (dmPullbackCochain_heq a hX hU) C f hf i hi

/-- A map realizing the coinduction adjoint, in terms of the termwise direct image of the termwise
pullback and the counit of the module adjunction. -/
theorem IsAffineCoinducedMap.exists_eq {X U : StackInGroupoids.{0}}
    {p a : StackInGroupoids.Hom U X} {hX : IsDeligneMumford X} {hU : IsDeligneMumford U}
    {D : CochainComplex (DifferentialStackModules X) ℤ}
    {K : DerivedCategory (DifferentialStackModules X)} {e : DerivedCategory.Q.obj D ≅ K}
    {k : (dmStackDerivedPullback p hX hU).obj K ⟶ (dmStackDerivedPullback a hX hU).obj K}
    {J : CochainComplex (DifferentialStackModules X) ℤ} {l : K ⟶ DerivedCategory.Q.obj J}
    (h : IsAffineCoinducedMap p a hX hU D K e k J l) :
    ∃ hJ : J = ((moduleDirectImage Φ(p, hX, hU)).mapHomologicalComplex cochain).obj
        (((dmModulePullback a hX hU).mapHomologicalComplex cochain).obj D),
      (dmStackDerivedPullback p hX hU).map (l ≫ eqToHom (congrArg DerivedCategory.Q.obj hJ)) ≫
          dmPullbackCochain p hX hU (((moduleDirectImage Φ(p, hX, hU)).mapHomologicalComplex
              cochain).obj (((dmModulePullback a hX hU).mapHomologicalComplex cochain).obj D)) ≫
            DerivedCategory.Q.map (((dmModulePullbackAdj p hX hU).mapHomologicalComplex
              cochain).counit.app (((dmModulePullback a hX hU).mapHomologicalComplex cochain).obj D)) =
        k ≫ (dmStackDerivedPullback a hX hU).map e.inv ≫ dmPullbackCochain a hX hU D := by
  unfold IsAffineCoinducedMap at h
  obtain ⟨hJ, h', hl, hh⟩ := h
  exact coinductionAdjoint_termwise Φ(p, hX, hU) Φ(a, hX, hU) (dmModulePullback p hX hU)
    (dmModulePullback a hX hU) (dmStackDerivedPullback p hX hU) (dmStackDerivedPullback a hX hU)
    (dmModulePullback_def p hX hU).symm (dmModulePullback_def a hX hU).symm rfl rfl
    (modulePullback_induced_additive a hX hU) (dmModulePullback_additive p hX hU)
    (dmModulePullback_additive a hX hU)
    (dmPullbackCochain p hX hU) (dmPullbackCochain_heq p hX hU)
    (dmPullbackCochain a hX hU) (dmPullbackCochain_heq a hX hU) (dmModulePullbackAdj p hX hU)
    (dmModulePullbackAdj_heq p hX hU).symm (coinductionRingedToposMap_heq p a hX hU K k) hJ hl hh

end HodgeAtoms
