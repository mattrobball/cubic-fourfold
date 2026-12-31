module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.functor_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.affine_epi
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.upper_bound
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Homology of a coinduced complex of modules
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY
local notation "qc(" X ")" => SheafOfModules.isQuasicoherent
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "IsFlatRep" => IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)

set_option backward.isDefEq.respectTransparency false

/-- Module pullback along a flat morphism of stacks is additive and exact. -/
theorem dmModulePullback_exact_of_flat {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hg : IsFlatRep g) :
    (dmModulePullback g hX hY).Additive ∧ PreservesFiniteLimits (dmModulePullback g hX hY) ∧
      PreservesFiniteColimits (dmModulePullback g hX hY) := by
  rw [dmModulePullback_def]
  exact ⟨(modulePullback_moduleDirectImage_additive g hX hY).1,
    representableFlat_modulePullback_exact g hX hY hg⟩

/-- Direct image along an affine map of stacks preserves the homology of a short complex of
quasi-coherent modules. -/
theorem affine_moduleDirectImage_preservesLeftHomologyOf {X U : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom U X) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hp : IsRepresentableWith affineOverTest.{u} p) (E : ShortComplex Mod(U))
    (h₁ : E.X₁.IsQuasicoherent) (h₂ : E.X₂.IsQuasicoherent) (h₃ : E.X₃.IsQuasicoherent)
    [(Sheaf.moduleDirectImage Φ(p, hX, hU)).PreservesZeroMorphisms] :
    (Sheaf.moduleDirectImage Φ(p, hX, hU)).PreservesLeftHomologyOf E := by
  have hsU := isWeakSerreClass_isQuasicoherent_smallRing_aux hU
  have hkU := hsU.toIsClosedUnderKernels
  have hcU := hsU.toIsClosedUnderCokernels
  have hlim : PreservesLimitsOfSize.{0, 0} (Sheaf.moduleDirectImage Φ(p, hX, hU)) :=
    (dmModulePullbackAdj p hX hU).rightAdjoint_preservesLimits
  have hfin : PreservesFiniteLimits (Sheaf.moduleDirectImage Φ(p, hX, hU)) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  refine preservesLeftHomologyOf_of_exact_on (Sheaf.moduleDirectImage Φ(p, hX, hU)) qc(U) ?_ E
    h₁ h₂ h₃
  intro E' hE _ h₂' h₃'
  have := hE.epi_g
  exact affine_moduleDirectImage_epi p hX hU hp E'.g h₂' h₃'

/-- For an affine map `p` and a flat map `a`, the homology of the complex with terms `p_* a^* Dⁿ` is
`p_* a^*` of the homology of `D`, and the counit in degree `n` induces the counit on homology. -/
theorem exists_homology_iso_of_affine {X U : StackInGroupoids.{u}}
    (p a : StackInGroupoids.Hom U X) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hp : IsRepresentableWith affineOverTest.{u} p) (ha : IsFlatRep a)
    (D : CochainComplex Mod(X) ℤ) (hD : ∀ i, (D.X i).IsQuasicoherent) (n : ℤ)
    [(dmModulePullback a hX hU).Additive] [(Sheaf.moduleDirectImage Φ(p, hX, hU)).Additive] :
    let J := ((Sheaf.moduleDirectImage Φ(p, hX, hU)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((dmModulePullback a hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj D)
    ∃ χ : J.homology n ≅ (Sheaf.moduleDirectImage Φ(p, hX, hU)).obj
        ((dmModulePullback a hX hU).obj (D.homology n)),
      IsInducedOnHomology (dmModulePullback p hX hU) (dmModulePullback a hX hU) J D n
        (by exact (dmModulePullbackAdj p hX hU).counit.app ((dmModulePullback a hX hU).obj (D.X n)))
        (by exact (dmModulePullback p hX hU).map χ.hom ≫
              (dmModulePullbackAdj p hX hU).counit.app
                ((dmModulePullback a hX hU).obj (D.homology n))) := by
  obtain ⟨-, hl, hr⟩ := dmModulePullback_exact_of_flat a hX hU ha
  have hq : ∀ i, ((dmModulePullback a hX hU).obj (D.X i)).IsQuasicoherent :=
    fun i => dmModulePullback_isQuasicoherent a hX hU _ (hD i)
  have hh := affine_moduleDirectImage_preservesLeftHomologyOf p hX hU hp
    ((((dmModulePullback a hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj D).sc n)
    (hq _) (hq _) (hq _)
  exact exists_homology_iso_of_adjunction (dmModulePullback p hX hU)
    (dmModulePullback a hX hU) (Sheaf.moduleDirectImage Φ(p, hX, hU))
    (dmModulePullbackAdj p hX hU) D n

/-- The homology of a complex of quasi-coherent modules on a stack is quasi-coherent. -/
theorem isQuasicoherent_homology_of_terms {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (D : CochainComplex Mod(X) ℤ) (hD : ∀ i, (D.X i).IsQuasicoherent) (n : ℤ) :
    (D.homology n).IsQuasicoherent := by
  have hsX := isWeakSerreClass_isQuasicoherent_smallRing_aux hX
  have hkX := hsX.toIsClosedUnderKernels
  have hcX := hsX.toIsClosedUnderCokernels
  exact prop_homology_of_prop qc(X) (D.sc n) (hD _) (hD _) (hD _)

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackInGroupoids.{u}}
  {tB : StackInGroupoids.Hom X (schemeStack S)} (hX : IsDeligneMumford X)
  (a : DmStackGroupAction (G := G) X tB)
  (hU : IsDeligneMumford (groupSchemeActionProduct G (StackOver.mk X tB)).X)
  (hT : IsDeligneMumford (tripDom (G := G) tB))

set_option quotPrecheck false in
local notation "pr" => (groupSchemeActionProjectionPseudofunctor G (StackOver.mk X tB) :
  StackInGroupoids.Hom (groupSchemeActionProduct G (StackOver.mk X tB)).X X)

/-- If the translation equation holds in degree `n` of complexes, it holds for the maps induced on
homology. -/
theorem translation_on_homology [Flat G.hom] [IsAffineHom G.hom] {J D : CochainComplex Mod(X) ℤ}
    {n : ℤ} {x : (dmModulePullback pr hX hU).obj (J.X n) ⟶
      (dmModulePullback a.smul hX hU).obj (J.X n)}
    {ev : (dmModulePullback pr hX hU).obj (J.X n) ⟶ (dmModulePullback a.smul hX hU).obj (D.X n)}
    {x' : (dmModulePullback pr hX hU).obj (J.homology n) ⟶
      (dmModulePullback a.smul hX hU).obj (J.homology n)}
    {ev' : (dmModulePullback pr hX hU).obj (J.homology n) ⟶
      (dmModulePullback a.smul hX hU).obj (D.homology n)}
    (hx : IsInducedOnHomology (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU) J J n x x')
    (he : IsInducedOnHomology (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU) J D n
      ev ev')
    (h : IsActionTranslation hX a hU hT x ev) : IsActionTranslation hX a hU hT x' ev' := by
  have : (dmModulePullback (a.faceDrop ≫ₛ pr) hX hT).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj _ hX hT)
  have hl := (dmModulePullback_exact_of_flat ((a.assoc ≫ₛ a.actWhisker) ≫ₛ a.smul) hX hT
    (representableFlat_vcomp _ _ (action_flat_square a).2.2 (actionMap_flat a))).2.1
  have : (dmModulePullback ((a.assoc ≫ₛ a.actWhisker) ≫ₛ a.smul) hX hT).PreservesMonomorphisms :=
    inferInstance
  exact (isActionTranslation_iff hX a hU hT _ _).mpr
    (((isActionTranslation_iff hX a hU hT _ _).mp h).on_homology hx he)

/-- The complex coinduced from a complex `D` of quasi-coherent modules: its homology is coinduced
from the homology of `D`, compatibly with the evaluations. -/
theorem exists_homology_coinducedEvaluation [Flat G.hom] [IsAffineHom G.hom]
    (D : CochainComplex Mod(X) ℤ) (hD : ∀ i, (D.X i).IsQuasicoherent) (n : ℤ)
    [(dmModulePullback a.smul hX hU).Additive]
    [(Sheaf.moduleDirectImage Φ(pr, hX, hU)).Additive] :
    let J := ((Sheaf.moduleDirectImage Φ(pr, hX, hU)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((dmModulePullback a.smul hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj D)
    ∃ ev : (dmModulePullback pr hX hU).obj (J.homology n) ⟶
        (dmModulePullback a.smul hX hU).obj (D.homology n),
      IsInducedOnHomology (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU) J D n
        (by exact (dmModulePullbackAdj pr hX hU).counit.app
                ((dmModulePullback a.smul hX hU).obj (D.X n)))
        ev ∧ IsActionCoinducedEvaluation hX a hU hT ev := by
  intro J
  obtain ⟨χ, hχ⟩ := exists_homology_iso_of_affine pr a.smul hX hU
    (groupSchemeActionProjection_affineOverTest (G := G) (toBase := tB)) (actionMap_flat a) D hD n
  exact ⟨_, hχ, (isActionCoinducedEvaluation_counit hX a hU hT (D.homology n)
    (isQuasicoherent_homology_of_terms hX D hD n)).of_iso χ⟩

/-- Translation linearizes the complex coinduced from a complex of quasi-coherent modules, and on
homology it induces the linearization for which the evaluation is equivariant. -/
theorem exists_coinducedComplex_linearization [Flat G.hom] [IsAffineHom G.hom]
    (D : CochainComplex Mod(X) ℤ) (hD : ∀ i, (D.X i).IsQuasicoherent)
    [(dmModulePullback pr hX hU).Additive] [(dmModulePullback a.smul hX hU).Additive]
    [(Sheaf.moduleDirectImage Φ(pr, hX, hU)).Additive] :
    let J := ((Sheaf.moduleDirectImage Φ(pr, hX, hU)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((dmModulePullback a.smul hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj D)
    ∃ lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hU hT (J.X n),
      (∀ n : ℤ, (dmModulePullback pr hX hU).map (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hU).map (J.d n (n + 1))) ∧
      ∀ n : ℤ, ∃ (ev : (dmModulePullback pr hX hU).obj (J.homology n) ⟶
          (dmModulePullback a.smul hX hU).obj (D.homology n))
        (x : DmStackModuleLinearization S G hX a hU hT (J.homology n)),
        IsInducedOnHomology (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU) J D n
          (by exact (dmModulePullbackAdj pr hX hU).counit.app
                  ((dmModulePullback a.smul hX hU).obj (D.X n))) ev ∧
        IsInducedOnHomology (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU) J J n
          (lin n).lin.hom x.lin.hom ∧
        IsActionCoinducedEvaluation hX a hU hT ev ∧
        IsActionTranslation hX a hU hT x.lin.hom ev := by
  intro J
  have hc := fun n => isActionCoinducedEvaluation_counit hX a hU hT (D.X n) (hD n)
  choose lin hlin using fun n => (hc n).exists_linearization
  have hd : ∀ n : ℤ, (dmModulePullback pr hX hU).map (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
      (lin n).lin.hom ≫ (dmModulePullback a.smul hX hU).map (J.d n (n + 1)) := fun n =>
    (hc (n + 1)).naturality _ _ (hlin n) (hlin (n + 1)) (J.d n (n + 1)) (D.d n (n + 1))
      ((dmModulePullbackAdj pr hX hU).counit.naturality
        ((dmModulePullback a.smul hX hU).map (D.d n (n + 1))))
  refine ⟨lin, hd, fun n => ?_⟩
  obtain ⟨ev, he, hev⟩ := exists_homology_coinducedEvaluation hX a hU hT D hD n
  obtain ⟨x, hx⟩ := hev.exists_linearization
  refine ⟨ev, x, he, ?_, hev, hx⟩
  -- the map of complexes given by the linearizations of the terms
  let j : ((dmModulePullback pr hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj J ⟶
      ((dmModulePullback a.smul hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj J :=
    { f := fun n => (lin n).lin.hom
      comm' := fun i k hik => by
        change i + 1 = k at hik
        subst k
        exact (hd i).symm }
  obtain ⟨-, hl₁, hr₁⟩ := dmModulePullback_exact_of_flat pr hX hU actionProjection_flat
  obtain ⟨-, hl₂, hr₂⟩ := dmModulePullback_exact_of_flat a.smul hX hU (actionMap_flat a)
  have hi := isInducedOnHomology_of_hom (dmModulePullback pr hX hU) (dmModulePullback a.smul hX hU)
    J J j n
  have ht := translation_on_homology hX a hU hT hi he (hlin n)
  have hxe := hev.translation_unique hx ht
  rw [hxe]
  exact hi

end HodgeAtoms
