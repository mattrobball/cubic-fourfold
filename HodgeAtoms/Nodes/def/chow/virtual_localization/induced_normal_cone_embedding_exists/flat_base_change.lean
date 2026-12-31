module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison

/-!
# Flat base change of the map from a normal cone to a bundle
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The linear form on `E^∨` of the image in the total space of `E` of a point `t` of the total space
of a bundle `E'` isomorphic to `g^* E`. -/
theorem linearForm_map_comp_totalSpacePullbackFst {U U' : Scheme.{u}} (g : U' ⟶ U)
    (E : FiniteLocallyFreeSheaf U) (E' : FiniteLocallyFreeSheaf U')
    (τ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') {T : Over U'}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ U').obj ((totalSpaceScheme U').obj E')) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) ((Over.map g).obj T)
        ((Over.map g).map t ≫ (Over.map g).map ((MorphismProperty.Over.forget _ _ U').map
          ((totalSpaceScheme U').map τ.inv)) ≫ totalSpacePullbackFst g E) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback T.hom).map (dualPullbackIsoOfIso g E E' τ).hom ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv
            ((FiniteLocallyFreeSheaf.toQuasicoherent U').obj E'.dual) T t := by
  let σ := (MorphismProperty.Over.forget _ _ U').map ((totalSpaceScheme U').map τ.inv)
  let δ : (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback g).obj E)) ⟶ E'.dual :=
    FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op
  have h₀ : (Over.map g).map t ≫ (Over.map g).map σ ≫ totalSpacePullbackFst g E =
      (Over.map g).map (t ≫ σ) ≫ totalSpacePullbackFst g E :=
    ((Over.map g).map_comp_assoc t σ _).symm
  have h₁ : relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U').obj
        (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback g).obj E))) T (t ≫ σ) =
      (Scheme.Modules.pullback T.hom).map δ.hom ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv
          ((FiniteLocallyFreeSheaf.toQuasicoherent U').obj E'.dual) T t :=
    relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map
      ((FiniteLocallyFreeSheaf.toQuasicoherent U').map δ) T t
  refine (congrArg _ h₀).trans
    ((relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_totalSpacePullbackFst g E
      (t ≫ σ)).trans ?_)
  refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (((Scheme.Modules.pullback T.hom).map_comp_assoc _ _ _).symm).trans ?_
  refine congrArg (fun k => (Scheme.Modules.pullback T.hom).map k ≫ _) ?_
  have hd : (dualPullbackIsoOfIso g E E' τ).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom ≫ δ.hom :=
    dualPullbackIsoOfIso_hom_map g E E' τ
  rw [hd, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The normal cone of the base change `i'` of a closed immersion `i` along a flat map is the base change
of the normal cone of `i`, and the linear form on `I/I²` of the image of a point of the normal cone of
`i'` is given by the comparison of the conormal sheaves and the linear form of the point. -/
theorem exists_normalCone_flat_comparison {U U' T T' : Scheme.{u}}
    {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    ∃ p : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase,
      IsPullback p.left i'.normalConeToBase i.normalConeToBase g ∧
      ∀ (S : Over U') (c : S ⟶ Over.mk i'.normalConeToBase),
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj S)
            (((Over.map g).map c ≫ p) ≫
              (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
          (Scheme.Modules.pullbackComp S.hom g).inv.app i.conormal.obj ≫
            (Scheme.Modules.pullback S.hom).map (conormalCartesianMap sq) ≫
              relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal S
                (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) := by
  obtain ⟨-, p, hp, hc⟩ := normalConeFlatCartesianComparison sq
  refine ⟨p, hp, fun S c => ?_⟩
  have hu : (Scheme.Modules.pullbackObjUnitIso ((Over.map g).obj S).hom).inv ≫
      (Scheme.Modules.pullbackComp S.hom g).inv.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullback S.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackObjUnitIso S.hom).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp S.hom g)))
  refine (cancel_mono (Scheme.Modules.pullbackObjUnitIso S.hom).inv).1 ?_
  refine (congrArg (_ ≫ ·) hu).symm.trans ((Category.assoc _ _ _).symm.trans ((hc S c).trans ?_))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- **Flat base change.** Let `i' : U' ⟶ T'` be the base change of a closed immersion `i : U ⟶ T`
along a flat map `r`, and let `p` be the comparison of the normal cones. The map to the total space of
`E' ≅ g^* E` induced by the pullback of `q : E^∨ ⟶ I/I²` followed by the projection to the total space
of `E` is `p` followed by the map induced by `q`. -/
theorem normalConeToTotalSpace_flat_base_change {U U' T T' : Scheme.{u}}
    {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : IsPullback i' g r i)
    (p : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase)
    (hp : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal
        ((Over.map g).obj (Over.mk i'.normalConeToBase))
        (p ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp i'.normalConeToBase g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback i'.normalConeToBase).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal (Over.mk i'.normalConeToBase)
            ((MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver))
    (E : FiniteLocallyFreeSheaf U) (E' : FiniteLocallyFreeSheaf U')
    (τ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') (q : E.dual.obj ⟶ i.conormal.obj) :
    (Over.map g).map (normalConeToTotalSpace i' E' ((dualPullbackIsoOfIso g E E' τ).inv ≫
        (Scheme.Modules.pullback g).map q ≫ conormalCartesianMap sq)) ≫
      (Over.map g).map ((MorphismProperty.Over.forget _ _ U').map
        ((totalSpaceScheme U').map τ.inv)) ≫ totalSpacePullbackFst g E =
    p ≫ normalConeToTotalSpace i E q := by
  let C' : Over U' := Over.mk i'.normalConeToBase
  let T₀ : Over U := (Over.map g).obj C'
  let ε := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
  let ε' := (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver
  let κ := conormalCartesianMap sq
  let d := dualPullbackIsoOfIso g E E' τ
  let z := relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀ (p ≫ ε)
  let z' := relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C' ε'
  have hz : z = (Scheme.Modules.pullbackComp C'.hom g).inv.app i.conormal.obj ≫
      (Scheme.Modules.pullback C'.hom).map κ ≫ z' := hp
  let q' := d.inv ≫ (Scheme.Modules.pullback g).map q ≫ κ
  have hz' : relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U').obj E'.dual) C' (normalConeToTotalSpace i' E' q') =
      (Scheme.Modules.pullback C'.hom).map q' ≫ z' := by
    have h := normalConeToTotalSpace_linearForm i' E' q' (𝟙 C')
    exact (congrArg _ (Category.id_comp _).symm).trans (h.trans (congrArg (fun k => _ ≫
      relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C' k) (Category.id_comp ε')))
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) T₀).injective
  refine (linearForm_map_comp_totalSpacePullbackFst g E E' τ _).trans ?_
  refine Eq.trans ?_ (normalConeToTotalSpace_linearForm i E q p).symm
  have hq : d.hom ≫ q' = (Scheme.Modules.pullback g).map q ≫ κ := Iso.hom_inv_id_assoc d _
  have hl : (Scheme.Modules.pullback C'.hom).map d.hom ≫ (Scheme.Modules.pullback C'.hom).map q' ≫
      z' = (Scheme.Modules.pullback C'.hom).map ((Scheme.Modules.pullback g).map q) ≫
        (Scheme.Modules.pullback C'.hom).map κ ≫ z' :=
    ((Scheme.Modules.pullback C'.hom).map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun k => (Scheme.Modules.pullback C'.hom).map k ≫ z') hq).trans
        ((Scheme.Modules.pullback C'.hom).map_comp_assoc _ _ _))
  have hn : (Scheme.Modules.pullbackComp C'.hom g).inv.app E.dual.obj ≫
      (Scheme.Modules.pullback C'.hom).map ((Scheme.Modules.pullback g).map q) =
      (Scheme.Modules.pullback T₀.hom).map q ≫
        (Scheme.Modules.pullbackComp C'.hom g).inv.app i.conormal.obj :=
    ((Scheme.Modules.pullbackComp C'.hom g).inv.naturality q).symm
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hz').trans hl)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    (Category.assoc _ _ _))).trans ?_
  exact congrArg (_ ≫ ·) hz.symm

end HodgeAtoms.Stack
