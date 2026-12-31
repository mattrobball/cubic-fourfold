module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_transport_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pull a realized stable-map obstruction arrow to a Cartesian family.
After postcomposition to a new cotangent presentation, it is the trace
composite of the transported differential on the pulled curve. -/
theorem forgettingPresentedBaseChange
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    {T V B' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M.X)
    (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
    (sq : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π g k π')
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    {p' : StackInGroupoids.Hom T B'} (hB' : IsAlgebraicStack B')
    (P : RelativeDmCotangentPresentation p') :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U])
        (inducedEtaleRingedToposMorphism D.F (SDM Y) D.hU)).obj Ω)
    let traceData := (D.system.descent π D.hU D.hM D.hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj traceData.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)).obj (A ⊗ H)
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) D.hM D.hB D.a
    let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I Iρ).val
    ∃ (hbc : IsIso c)
      (hproj : IsIso ((canonicalProjectionMorphism (Ret[M.X]) (Ret[U])
        (inducedEtaleRingedToposMorphism π D.hM D.hU)).1 H (I.cotangentObject D.hM D.hB))),
      let φ := @universalCotangentMorphismComposite U M.X π D.hU D.hM A H
        (Iρ.cotangentObject D.hU D.hC) (I.cotangentObject D.hM D.hB)
        (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
          D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
        c hbc
        (@NodalTraceData.trace U M.X π D.hU D.hM D.tr traceData ≫
          (etaleDerivedTensorUnitIso M.X).inv)
        hproj
      let K := I.cotangentObject D.hM D.hB
      let K' := P.cotangentObject hT hB'
      let G := dmStackDerivedPullback g D.hM hT
      let J := dmStackDerivedPullback k D.hU hV
      let L := dmStackDerivedPullback π' hT hV
      let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hT hV)
      let θ := (dmDerivedPullbackCompIso g π' D.hM hT hV).symm ≪≫
        (dmEtaleDerivedTwoMorphism D.hM hV (cartesianSquareCell sq)).symm ≪≫
          dmDerivedPullbackCompIso π k D.hM D.hU hV
      let c' := θ.hom.app K ≫ J.map c
      let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
        D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
      (∃ (h : D.pot.presentation = I)
        (u : DerivedCategory.Q.obj D.pot.resolution ≅ E),
        u.hom ≫ φ = D.pot.morphism ≫
          eqToHom (congrArg (fun Q => Q.cotangentObject D.hM D.hB) h)) ∧
      ∃ (hc' : hasAffineNodalSchemeCharts π') (_hbc' : IsIso c'),
        let N := (D.system.descent π' hV hT hc').data
        let H' := (DerivedCategory.singleFunctor (Modules V) (-1)).obj N.line
        let t := @NodalTraceData.trace V T π' hV hT D.tr N ≫ (etaleDerivedTensorUnitIso T).inv
        ∃ (eps : G.obj E ≅ R.obj (J.obj A ⊗ H'))
          (hp : IsIso ((canonicalProjectionMorphism (Ret[T]) (Ret[V])
            (inducedEtaleRingedToposMorphism π' hT hV)).1 H' K')),
          ∀ j : G.obj K ⟶ K',
            eps.hom ≫ @universalCotangentMorphismComposite V T π' hV hT (J.obj A) H'
              (L.obj K') K' ((J.map d ≫ inv c') ≫ L.map j) (𝟙 _) (by infer_instance) t hp =
            G.map φ ≫ j := by
  intro Ω A traceData H E I Iρ c
  obtain ⟨hDesc0, hReal0⟩ := targetIso_obs_extract y baseDim M p q π ρ eComm D
  refine Exists.elim hReal0 fun hbc h1 => h1.elim fun hproj hReal => ?_
  refine ⟨hbc, hproj, ?_⟩
  intro φ K K' G J L R θ c' d
  refine ⟨hReal, ?_⟩
  have hDesc := (cotangentMorphismDescentOnSquare_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC (SDM Y) (SDM S) D.hρ D.h D.F D.eF D.system D.hc).mp hDesc0
  rcases hDesc with ⟨_, _, _, _, hBC_all, _⟩
  refine Exists.elim ((universalCotangentMorphismBaseChange_iff ..).mp (hBC_all D.a D.a' D.aS)
    g k π' sq hT hV) fun hc' hA => ?_
  refine Exists.elim hA fun hbc' hA => Exists.elim hA fun hproj' hA => ?_
  refine ⟨hc', hbc', ?_⟩
  intro N H' t
  have hr := (nodalSchemeCharts_proper_flat_fp π' hV hT hc').2
  have hrep : IsRepresentableWith (fun _ _ _ => True) π' :=
    ⟨hr.1, hr.2.1, fun W m => (hr.2.2 W m).elim fun Z _ => ⟨Z, trivial⟩⟩
  have := N.invertible
  have hp := nodalCotangentProjectionIso π' hV hT hrep hc' N.line hB' P
  have hb := hA.1
  have ht := hA.2.1
  have he := hA.2.2.1
  refine ⟨(@asIso _ _ _ _ _ hb) ≪≫ R.mapIso (@asIso _ _ _ _ _ ht), hp, ?_⟩
  intro j
  rw [he]
  have hs := sqCompositePostcomp π' hV hT (J.obj A) H' _ _ (G.obj K) K'
    (J.map d) ((J.map d ≫ inv c') ≫ L.map j) c' (𝟙 _) j hproj' hp t (by simp only [IsIso.inv_id]; exact (Category.comp_id _).symm)
  rw [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, asIso_hom, Category.assoc, ← hs]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
