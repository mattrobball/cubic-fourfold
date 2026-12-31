module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_derived_base_change_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_mate_via_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])

/-- The direct-image transport along an identified projection of the stack apex is
objectwise an isomorphism: the right unitor is an isomorphism, and the mate of the
triangle comparison induced by the projection identification is an isomorphism because
the apex equivalence is a bicategorical equivalence. -/
theorem etaleApexPushforwardComparison_app_isIso
    {P V T : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom P T)
    (e : Bicategory.Equivalence V.toSchPseudofunctor P.toSchPseudofunctor)
    (r : StackInGroupoids.Hom V T)
    (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.hom.vcomp q) r)
    (hP : IsDeligneMumford P) (hV : IsDeligneMumford V) (hT : IsDeligneMumford T)
    (B : Db[P]) :
    IsIso ((etaleApexPushforwardComparison q e.hom r v hP hV hT).app B) := by
  rw [etaleApexPushforwardComparison_eq, NatTrans.comp_app]
  refine IsIso.comp_isIso' ?_ ?_
  · exact NatIso.inv_app_isIso _ _
  · let cq := dmEtaleDerivedTriangleComparison q e.hom r v hP hT hV
    let qE := inducedEtaleRingedToposMorphism q hT hP
    let rE := inducedEtaleRingedToposMorphism r hT hV
    let im := inducedEtaleRingedToposMorphism e.hom hP hV
    let iInvM := inducedEtaleRingedToposMorphism e.inv hV hP
    let Li := ringedToposTotalLeftPullback _ _ im
    let Linv := ringedToposTotalLeftPullback _ _ iInvM
    let unitV := dmEtaleDerivedPullbackCoherence.{0}.choose V hV
    let unitP := dmEtaleDerivedPullbackCoherence.{0}.choose P hP
    let εiso : Linv ⋙ Li ≅ 𝟭 _ :=
      dmEtaleDerivedTriangleComparison e.inv e.hom
          (𝟙 V.toSchPseudofunctor) e.unit.symm hP hV hV ≪≫ unitV
    let ηiso : Li ⋙ Linv ≅ 𝟭 _ :=
      dmEtaleDerivedTriangleComparison e.hom e.inv
          (𝟙 P.toSchPseudofunctor) e.counit hV hP hP ≪≫ unitP
    let eqvLi := CategoryTheory.Equivalence.mk Li Linv ηiso.symm εiso
    let adjH := eqvLi.toAdjunction
    haveI : IsIso adjH.unit := adjH.isIso_unit_of_iso ηiso
    haveI : IsIso adjH.counit := adjH.isIso_counit_of_iso εiso
    let θ : (dmStackDerivedPullback q hT hP ⋙ dmStackDerivedPullback e.hom hP hV) ≅
        (𝟭 (Db[T]) ⋙ dmStackDerivedPullback r hT hV) :=
      cq ≪≫ (Functor.leftUnitor (dmStackDerivedPullback r hT hV)).symm
    have h : IsIso ((mateEquiv
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism r hT hV)).derivedAdj
        ((Functor.leftUnitor (dmStackDerivedPullback r hT hV)).hom ≫
          (dmEtaleDerivedTriangleComparison
            q e.hom r v hP hT hV).inv)).app B) := by
      have h' := SchemeEtaleZariski.mate_isIso_of_equivalence_square
        (derivedPullbackDirectImageAdjunction _ _ qE).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ rE).derivedAdj
        CategoryTheory.Adjunction.id adjH
        (fun A => inferInstance) (fun A => inferInstance)
        (fun A => inferInstance) (fun A => inferInstance)
        θ B
      have hinv : θ.inv = (Functor.leftUnitor (dmStackDerivedPullback r hT hV)).hom ≫
          (dmEtaleDerivedTriangleComparison q e.hom r v hP hT hV).inv := rfl
      rw [← hinv]
      exact h'
    exact h

/-- Assume the scheme base-change case `hsch` for the morphism `pi : U → M` with
quasi-compact, separated and scheme-representable structure, and let `A` be a complex of
modules on the small étale site of `U` with quasi-coherent homology. Then for every
2-cartesian square of Deligne–Mumford stacks over `pi` and `g : T → M` with apex `V`, the
DM derived base-change comparison of `pi` along `g`, transported to the given square by the
apex equivalence, evaluated at `A`, is an isomorphism.

No flatness hypothesis on `g` is needed. The scheme case `hsch` is exactly the hypothesis
of `dmDerivedBaseChange_isIso_of_schemeBase`, and for a prestable nodal family it is
supplied by Tor independence of the flat family; see board message #106658. -/
theorem nodalCartesianDerivedComparison_isIso_of_hsch
    {U M T V : StackInGroupoids.{0}}
    (pi : StackInGroupoids.Hom U M) (g : StackInGroupoids.Hom T M)
    (k : StackInGroupoids.Hom V U) (pi' : StackInGroupoids.Hom V T)
    (sq : TwoCartesianSquareAt pi g k pi')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) pi)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) pi)
    (A : Db[U])
    (hEqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Mod[U]) i).obj A).IsQuasicoherent)
    (hsch : ∀ (S0 Z : Scheme.{0})
      (s : StackInGroupoids.Hom (schemeStack S0) M)
      (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0))
      (hS0 : IsDeligneMumford (schemeStack S0))
      (hZ : IsDeligneMumford (schemeStack Z))
      (hX0 : IsDeligneMumford (twoFibreProductStack pi s))
      (_hsEt : IsRepresentableWith (HoldsViaSome @Etale) s),
      IsIso ((dmDerivedBaseChangeComparison
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} pi s :
            StackInGroupoids.Hom (twoFibreProductStack pi s) (schemeStack S0)) z
          hX0 hS0 hZ (dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ)).app
          ((Sheaf.ringedToposTotalLeftPullback.{1} _ _
            (inducedEtaleRingedToposMorphism
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} pi s) hU hX0)).obj A))) :
    IsIso (nodalCartesianDerivedComparison sq hU hM hV hT A) := by
  have hP : IsDeligneMumford (twoFibreProductStack pi g) :=
    dmStackFibreProduct_isDeligneMumford pi g hU hM hT
  obtain ⟨e, ep, eq, hA⟩ := nodalCartesianMate_viaApex sq hU hM hV hT hP
  rw [hA A, etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, etaleApexPullbackComparisonAt_eq]
  haveI hbc : IsIso ((dmDerivedBaseChangeComparison pi g hU hM hT hP).app A) :=
    dmDerivedBaseChange_isIso_of_schemeBase pi g hU hM hT hP
      hfQCSeparated hfScheme A hsch hEqc
  have hdir := etaleApexPushforwardComparison_app_isIso
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} pi g) e pi' eq hP hV hT
      ((Sheaf.ringedToposTotalLeftPullback.{1} _ _
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} pi g) hU hP)).obj A)
  refine IsIso.comp_isIso' (IsIso.comp_isIso' hbc hdir) ?_
  refine @Functor.map_isIso _ _ _ _ _ _
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism pi' hT hV)) _ ?_
  exact NatIso.hom_app_isIso _ _

end HodgeAtoms.Stack
