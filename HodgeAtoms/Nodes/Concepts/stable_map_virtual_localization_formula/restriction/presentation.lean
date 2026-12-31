module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.cochain_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.compat_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "Oet(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

unseal dmModulePullback in
/-- Module pullback along a map of Deligne-Mumford stacks preserves vector bundles. -/
theorem dmModulePullback_isFiniteLocallyFree {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : DifferentialStackModules X) (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(X)) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(Y)) ((dmModulePullback f hX hY).obj M) :=
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  have := etaleSite_hasPullbacks Y.toSchPseudofunctor
  Stack.modulePullback_preserves_isFiniteLocallyFree (inducedEtaleRingedToposMorphism f hX hY) hM

/-- A vector bundle on a Deligne-Mumford stack is quasi-coherent. -/
theorem isQuasicoherent_of_isFiniteLocallyFree_dm {X : StackInGroupoids.{u}}
    (M : DifferentialStackModules X) (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(X)) M) :
    SheafOfModules.isQuasicoherent (ringCatSheaf Oet(X)) M := by
  have : M.IsFinitePresentation := hM.2
  exact (inferInstance : M.IsQuasicoherent)

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

variable {H : Over S} [GrpObj H]

unseal dmModulePullback in
/-- An equivariant bounded complex of vector bundles presents the derived restriction of the
complex along a coherent map of action groupoids: its terms are the restricted terms with the
restricted linearizations. -/
theorem exists_restrictedPresentation
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (act : DmStackGroupAction (G := H) X toBase)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford (tripDom (G := H) toBase))
    (hsmul : actF.smul = groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hh : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (tripDom (G := H) toBase))
    (before : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩).vcomp i,
      h.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      actF.smul.vcomp i, h.vcomp act.smul))
    (cu : Cell(F, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.unitMap.vcomp h, i.vcomp act.unitMap))
    (c₀ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.faceDrop.vcomp h, hh.vcomp act.faceDrop))
    (c₁ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.mulWhisker.vcomp h, hh.vcomp act.mulWhisker))
    (c₂ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      (actF.assoc.vcomp actF.actWhisker).vcomp h, hh.vcomp (act.assoc.vcomp act.actWhisker)))
    {Hp : act.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ha : act.unitMap.vcomp act.smul = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ep : actF.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {Ea : actF.unitMap.vcomp actF.smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {H₀₁ : act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) =
      act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)}
    {H₀₂ : act.faceDrop.vcomp act.smul = (act.assoc.vcomp act.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)}
    {H₂₁ : (act.assoc.vcomp act.actWhisker).vcomp act.smul = act.mulWhisker.vcomp act.smul}
    {E₀₁ : actF.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      actF.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₀₂ : actF.faceDrop.vcomp actF.smul = (actF.assoc.vcomp actF.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₂₁ : (actF.assoc.vcomp actF.actWhisker).vcomp actF.smul = actF.mulWhisker.vcomp actF.smul}
    (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂ Hp Ha Ep Ea
      H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (K : CochainComplex (DifferentialStackModules X) ℤ) (b c : ℤ)
    (hzero : ∀ n : ℤ, (n < b ∨ c < n) → Limits.IsZero (K.X n))
    (hfree : ∀ n, SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(X)) (K.X n))
    (desc : EquivariantActionGroupoidDescent S H hX act (DerivedCategory.Q.obj K) hDX
      (smallEtaleHasDerivedCategory _) hTX (smallEtaleHasDerivedCategory _))
    (L : ∀ n, DmStackModuleLinearization S H hX act hDX hTX (K.X n))
    (hd : ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
        hX hDX).map (K.d n (n + 1)) ≫ (L (n + 1)).lin.hom =
      (L n).lin.hom ≫ (dmModulePullback act.smul hX hDX).map (K.d n (n + 1)))
    (hc : CochainPresentationCompatSquare hX act hDX hTX desc K L hd (Iso.refl _))
    [(dmModulePullback i hX hF).Additive]
    (desc' : EquivariantActionGroupoidDescent S G hF actF
      ((dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K)) hDF
      (smallEtaleHasDerivedCategory _) hTF (smallEtaleHasDerivedCategory _))
    (hdesc : desc'.descentIso = fixedObstructionDescentIso i h
      (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
      hX hF hDX hDF (DerivedCategory.Q.obj K) desc.descentIso) :
    ∃ W : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF actF hDF hTF
        ((dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K)) desc',
      ∃ hW : W.complex = ((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
        (∀ n, HEq (W.lin n).lin (fixedModuleDescentIso i h
          (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
          (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
          hX hF hDX hDF (K.X n) (L n).lin)) ∧
        W.iso.inv = (Sheaf.ringedToposPullbackCochainComparison Oet(X) Oet(F)
            (inducedEtaleRingedToposMorphism i hX hF)).app K ≫
          eqToHom (congrArg (DerivedCategory.Q (C := DifferentialStackModules F)).obj hW.symm) := by
  obtain ⟨L', hL', hd'⟩ := exists_restrictedCochainLinearization hF hX actF act hDF hDX hTF hTX
    hsmul i h hh before after cu c₀ c₁ c₂ C K L hd
  have hiso : IsIso ((Sheaf.ringedToposPullbackCochainComparison Oet(X) Oet(F)
      (inducedEtaleRingedToposMorphism i hX hF)).app K) :=
    boundedFiniteLocallyFreeCochainComparisonIso _ _ _ K b c hzero fun n _ _ => hfree n
  let e : DerivedCategory.Q.obj
        (((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K) :=
    (asIso ((Sheaf.ringedToposPullbackCochainComparison Oet(X) Oet(F)
      (inducedEtaleRingedToposMorphism i hX hF)).app K)).symm
  have hfree' (n : ℤ) := dmModulePullback_isFiniteLocallyFree i hX hF (K.X n) (hfree n)
  refine ⟨{
    complex := ((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    locallyFree := hfree'
    quasicoherent := fun n => isQuasicoherent_of_isFiniteLocallyFree_dm _ (hfree' n)
    lin := L'
    diff_equivariant := hd'
    iso := e
    compatible := restricted_cochainPresentationCompatSquare hF hX actF act hDF hDX hTF hTX i h
      before after K desc L hd hc desc' hdesc L' hL' hd' e rfl }, rfl, fun n => heq_of_eq (hL' n), ?_⟩
  exact (Category.comp_id _).symm

end HodgeAtoms
