module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.equivariant_cokernel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_square.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
seal DerivedCategory.Q in
/-- A derived square with a comparison to the ambient differentials gives
the equivariant cokernel presentation, including transport to the chosen model. -/
theorem DerivedWeightCohomologyCompat.movingCokernel {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0
    let O := ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)
    ∀ {K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X)}
      (desc : EquivariantActionGroupoidDescent S T.X hY act K hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _))
      (W : SplitTorusWeightSummandsObjData r Y hY K desc)
      (mov : EquivariantActionGroupoidDescent S T.X hY act W.movingCoproduct.cocone.pt hP
        (smallEtaleHasDerivedCategory _) hT (smallEtaleHasDerivedCategory _))
      (R : EquivariantVectorBundlePresentation hY act hP hT W.movingCoproduct.cocone.pt mov),
      IsEquivariantDerivedHom hY act mov desc W.movingIncl →
      (∀ n, n ≠ -1 → n ≠ 0 → Limits.IsZero (R.complex.X n)) →
      DerivedWeightCohomologyCompat r Y hY K desc →
        ∀ {M N : DifferentialStackModules Z.X}
          (m : DmStackModuleLinearization S T.X hY act hP hT M)
          (n : DmStackModuleLinearization S T.X hY act hP hT N)
          (qn : SheafOfModules.isQuasicoherent O N)
          (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf r Y hY N qn n),
          u.hom ≫ moduleMovingSubsheafInclusion r Y hY N qn n = d →
          IsEquivariantModuleHom r Y hY m n d →
          ∀ {N' : DifferentialStackModules Z.X} (ω : N = N') (φ : K ⟶ dmDegreeZero N'),
            IsIso (H.map φ) →
            let β := (dmModulePullback p hY hP).map (eqToHom ω.symm) ≫ n.lin.hom ≫
              (dmModulePullback act.smul hY hP).map (eqToHom ω)
            (dmStackDerivedPullback p hY hP).map φ ≫ dmDegreeZeroPullback p hY hP N' ≫
                (DerivedCategory.singleFunctor _ 0).map β =
              desc.descentIso.hom ≫ (dmStackDerivedPullback act.smul hY hP).map φ ≫
                dmDegreeZeroPullback act.smul hY hP N' →
            ∃ (j : (CochainComplex.singleFunctor _ 0).obj (R.complex.X 0) ⟶ R.complex)
              (q : R.complex.X 0 ⟶ M) (h : R.complex.d (-1) 0 ≫ q = 0),
              j.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (R.complex.X 0)).hom ∧
              DerivedCategory.Q.map j ≫ R.iso.hom ≫ W.movingIncl ≫ φ =
                DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (q ≫ d ≫ eqToHom ω)) ∧
              IsEquivariantModuleHom r Y hY (R.lin 0) m q ∧
              IsIso (Limits.cokernel.desc (R.complex.d (-1) 0) q h) ∧ Epi q ∧
              (ShortComplex.mk (R.complex.d (-1) 0) q h).Exact := by
  intro T Z hP hT act p H O K desc W mov R hi hR compat M N m n qn d u hu hd N' ω φ hφ
  subst N'
  intro β hs
  have hb : β = n.lin.hom := by
    simp only [β, eqToHom_refl]
    erw [(dmModulePullback p hY hP).map_id N, (dmModulePullback act.smul hY hP).map_id N,
      Category.id_comp, Category.comp_id]
  rw [hb] at hs
  obtain ⟨qc, l, hl, hp⟩ := compat
  have he := (hl 0).degreeZero_square φ n.lin.hom hs
  have hr : R.complex.d 0 1 = 0 := (hR 1 (by decide) (by decide)).eq_of_tgt _ _
  simp only [eqToHom_refl, Category.comp_id]
  exact exists_equivariantMovingCokernel r Y hY desc W mov R hi hr (qc 0) (l 0) (hl 0)
    (hp 0 1) m n qn d u hu hd φ hφ ((isEquivariantModuleHom_iff r Y hY (l 0) n _).mpr he)

end HodgeAtoms
