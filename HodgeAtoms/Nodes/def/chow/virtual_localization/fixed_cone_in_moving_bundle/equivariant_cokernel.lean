module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.module_moving_subsheaf_exists_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_projector_naturality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.moving_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.top_term_composite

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
/-- The cokernel of the moving presentation maps equivariantly to the moving
subsheaf of any equivariant degree-zero comparison. -/
theorem exists_equivariantMovingCokernel {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0
    let s := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules Z.X) 0
    let O := ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)
    ∀ {K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X)}
      (desc : EquivariantActionGroupoidDescent S T.X hY act K hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _))
      (W : SplitTorusWeightSummandsObjData r Y hY K desc)
      (mov : EquivariantActionGroupoidDescent S T.X hY act W.movingCoproduct.cocone.pt hP
        (smallEtaleHasDerivedCategory _) hT (smallEtaleHasDerivedCategory _))
      (R : EquivariantVectorBundlePresentation hY act hP hT W.movingCoproduct.cocone.pt mov),
      IsEquivariantDerivedHom hY act mov desc W.movingIncl →
      R.complex.d 0 1 = 0 →
      ∀ (qc : SheafOfModules.isQuasicoherent O (H.obj K))
        (l : DmStackModuleLinearization S T.X hY act hP hT (H.obj K)),
        @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X Z).X Z.X p act.smul hY hP
          (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _) K desc.descentIso.hom 0 l.lin.hom →
        H.map (derivedWeightProjector r Y hY K desc 1) =
          moduleWeightProjector r Y hY _ qc l 1 →
        ∀ {M N : DifferentialStackModules Z.X}
          (m : DmStackModuleLinearization S T.X hY act hP hT M)
          (n : DmStackModuleLinearization S T.X hY act hP hT N)
          (qn : SheafOfModules.isQuasicoherent O N)
          (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf r Y hY N qn n),
          u.hom ≫ moduleMovingSubsheafInclusion r Y hY N qn n = d →
          IsEquivariantModuleHom r Y hY m n d →
          ∀ (φ : K ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
            (_ : IsIso (H.map φ)),
            IsEquivariantModuleHom r Y hY l n (H.map φ ≫ s.hom.app N) →
            ∃ (j : (CochainComplex.singleFunctor _ 0).obj (R.complex.X 0) ⟶ R.complex)
              (q : R.complex.X 0 ⟶ M) (h : R.complex.d (-1) 0 ≫ q = 0),
              j.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (R.complex.X 0)).hom ∧
              DerivedCategory.Q.map j ≫ R.iso.hom ≫ W.movingIncl ≫ φ =
                (DerivedCategory.singleFunctor _ 0).map (q ≫ d) ∧
              IsEquivariantModuleHom r Y hY (R.lin 0) m q ∧
              IsIso (Limits.cokernel.desc (R.complex.d (-1) 0) q h) ∧ Epi q ∧
              (ShortComplex.mk (R.complex.d (-1) 0) q h).Exact := by
  intro T Z hP hT act p H s O K desc W mov R hi hr qc l hl hp M N m n qn d u hu hd φ hφ he
  let e := H.map φ ≫ s.hom.app N
  let b := moduleWeightProjector r Y hY N qn n 1
  have hb : H.map (derivedWeightProjector r Y hY K desc 1) ≫ e = e ≫ b := by
    rw [hp]
    exact (torusWeight_projectorNaturality r Y hY qc qn l n e he 1).symm
  obtain ⟨v, hv⟩ := moduleMovingSubsheaf_exists_iso_image r Y hY N qn n
  have huv : (u ≪≫ v).hom ≫ Limits.image.ι (𝟙 N - b) = d := by
    change (u.hom ≫ v.hom) ≫ _ = _
    rw [Category.assoc, hv, hu]
  obtain ⟨hs, j, q, h, hj, hc, hq, rest⟩ :=
    W.exists_movingCokernel R.complex hr R.iso φ hφ b d (u ≪≫ v) huv hb
  refine ⟨j, q, h, hj, hc, ?_, rest⟩
  apply (isEquivariantModuleHom_comp_splitMono_iff r Y hY (R.lin 0) m n q d hs hd).mp
  let t := s.inv.app (R.complex.X 0) ≫ H.map (DerivedCategory.Q.map j) ≫ H.map R.iso.hom
  have ht : q ≫ d = t ≫ H.map W.movingIncl ≫ e := by
    exact hq.trans ((Category.assoc (s.inv.app (R.complex.X 0))
      (H.map (DerivedCategory.Q.map j) ≫ H.map R.iso.hom) (H.map W.movingIncl ≫ e)).trans
      (congrArg (fun z => s.inv.app (R.complex.X 0) ≫ z)
        (Category.assoc (H.map (DerivedCategory.Q.map j)) (H.map R.iso.hom)
          (H.map W.movingIncl ≫ e)))).symm
  rw [ht]
  exact (isEquivariantModuleHom_iff r Y hY (R.lin 0) n _).mpr
    (R.topTerm_comp_equivariant 0 hr j hj desc W.movingIncl hi l.lin.hom hl n.lin.hom e
      ((isEquivariantModuleHom_iff r Y hY l n e).mp he))

end HodgeAtoms
