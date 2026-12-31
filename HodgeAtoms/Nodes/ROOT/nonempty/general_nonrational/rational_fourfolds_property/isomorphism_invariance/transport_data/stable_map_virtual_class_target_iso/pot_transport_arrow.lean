module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_cotangent_composite_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.differential_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.compatible_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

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
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Abstract assembly of a base-change-compatible relative perfect obstruction theory along a
fibrewise equivalence over the identity of the base stack from a factored derived comparison. -/
theorem targetIso_pot_assemble
    {M M' B U' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M B}
    {hM : IsDeligneMumford M} {hM' : IsDeligneMumford M'} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory p hM hB)
    (g : StackInGroupoids.Hom M' M) (hg : g.IsFiberwiseEquiv)
    (I : RelativeDmCotangentPresentation p)
    (I' : RelativeDmCotangentPresentation (g.vcomp p))
    {E₀ : Der[M]} {E₁ : Der[M']} {U₀ V₀ W₀ : Der[U']}
    (R₀ : Der[U'] ⥤ Der[M'])
    (φ₀ : E₀ ⟶ I.cotangentObject hM hB)
    (ψ₀ : R₀.obj V₀ ⟶ I'.cotangentObject hM' hB)
    (φ₁ : E₁ ⟶ I'.cotangentObject hM' hB)
    (b₀ : (dmStackDerivedPullback g hM hM').obj E₀ ⟶ R₀.obj U₀)
    (t₀ : U₀ ⟶ V₀) (m₀ : V₀ ≅ W₀) (heqE : R₀.obj W₀ = E₁)
    (hb₀ : IsIso b₀) (ht₀ : IsIso t₀)
    (hReal : ∃ (hP : E.presentation = I) (e : DerivedCategory.Q.obj E.resolution ≅ E₀),
      e.hom ≫ φ₀ = E.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject hM hB) hP))
    (hEq₀ : (dmStackDerivedPullback g hM hM').map φ₀ ≫
      (RelativeDmCotangentDescent hM hM' hB hB p (g.vcomp p) g (𝟙 B.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm I I').val =
      b₀ ≫ R₀.map t₀ ≫ ψ₀)
    (hTr₀ : R₀.map m₀.hom ≫ (eqToHom heqE ≫ φ₁) = ψ₀) :
    ∃ (pot' : RelativePerfectObstructionTheory (g.vcomp p) hM' hB),
      E.IsBaseChangeCompatible pot' g (𝟙 B.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm ∧
      ∃ (hPres' : pot'.presentation = I')
        (eE' : DerivedCategory.Q.obj pot'.resolution ≅ E₁),
        eE'.hom ≫ φ₁ = pot'.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hM' hB) hPres') := by
  subst heqE
  have := hb₀; have := ht₀
  let isoE : (dmStackDerivedPullback g hM hM').obj E₀ ≅ R₀.obj W₀ :=
    asIso b₀ ≪≫ R₀.mapIso (asIso t₀) ≪≫ R₀.mapIso m₀
  have hIso : isoE.hom ≫ φ₁ = (dmStackDerivedPullback g hM hM').map φ₀ ≫
      (RelativeDmCotangentDescent hM hM' hB hB p (g.vcomp p) g (𝟙 B.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm I I').val := by
    have hTr₁ : R₀.map m₀.hom ≫ φ₁ = ψ₀ := by
      rw [eqToHom_refl, Category.id_comp] at hTr₀
      exact hTr₀
    rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      asIso_hom, Category.assoc, Category.assoc, hTr₁, hEq₀]
  have hSqM := isTwoCartesianWithCell_of_isFiberwiseEquiv
    (F := M) (X := B) (X' := B) (F' := M')
    (i := p) (f := 𝟙 B.toSchPseudofunctor) (g := g) (i' := g.vcomp p)
    (c := (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm)
    hg (StackInGroupoids.Hom.isFiberwiseEquiv_id B)
  obtain ⟨square, apex, first, second, comm⟩ := hSqM.exists_square
  exact RelativePerfectObstructionTheory.exists_compatibleBaseChange_with_arrow
    (X := M) (B := B) (X' := M') (B' := B)
    (p := p) (p' := g.vcomp p) (hX := hM) (hX' := hM') (hB := hB) (hB' := hB)
    E g (𝟙 B.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm
    square apex first second comm I I' E₀ (R₀.obj W₀) φ₀ φ₁ hReal isoE hIso

/-- Extract the cotangent descent clause and realization witness from `StableMapRelativePOTData`,
expressed directly with `Sheaf.modulePullback` to match `cotangentMorphismDescentOnSquare_iff`. -/
theorem targetIso_obs_extract
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift) :
    CotangentMorphismDescentOnSquare y p q π ρ eComm
      D.hM D.hU D.hB D.hC (SDM Y) (SDM S) D.hρ D.h D.F D.eF D.system D.hc ∧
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
      ∃ (hPres : D.pot.presentation = I)
        (eE : DerivedCategory.Q.obj D.pot.resolution ≅ E),
        eE.hom ≫ φ = D.pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject D.hM D.hB) hPres) := by
  have hObs := (stableMapObstructionComplexWith_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC D.hρ D.h D.F D.eF D.system D.hc _ _).mp D.valid.2.2.2.2.2
  exact ⟨hObs.1, hObs.2.2.2⟩

/-- Pack cotangent descent, duality, perfect amplitude, and the realized universal cotangent
morphism (expressed with `Sheaf.modulePullback`) into `StableMapObstructionComplexWith`. -/
theorem targetIso_obs_pack
    {Y' S : Scheme.{0}} (y' : Y' ⟶ S) [Smooth y']
    {M' U' B C : StackInGroupoids.{0}}
    (p' : StackInGroupoids.Hom M' B) (q : StackInGroupoids.Hom C B)
    (π' : StackInGroupoids.Hom U' M') (ρ' : StackInGroupoids.Hom U' C)
    (eComm' : Cell(U', B; π'.vcomp p', ρ'.vcomp q))
    (hM' : IsDeligneMumford M') (hU' : IsDeligneMumford U')
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ' : IsRepresentableWith (fun _ _ _ => True) ρ')
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F' : StackInGroupoids.Hom U' (schemeStack Y'))
    (eF' : Cell(U', schemeStack S; F'.vcomp (schemeStackMap y'), ρ'.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc' : hasAffineNodalSchemeCharts π')
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (pot' : RelativePerfectObstructionTheory p' hM' hB)
    (hDesc' : CotangentMorphismDescentOnSquare y' p' q π' ρ' eComm'
      hM' hU' hB hC (SDM Y') (SDM S) hρ' h F' eF' system hc') :
    let Ω' := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y') (SDM S) (SDM Y')).structureMap).1
    let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y']) (Ret[U'])
        (inducedEtaleRingedToposMorphism F' (SDM Y') hU')).obj Ω')
    let traceData' := (system.descent π' hU' hM' hc').data
    let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
    let E' := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')).obj (A' ⊗ H')
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hM' hB a
    let Iρ' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ') hU' hC a'
    let c' := (RelativeDmCotangentDescent hM' hU' hB hC p' ρ' π' q eComm' I' Iρ').val
    Nonempty (E' ≅ relativeMapObstructionComplex F' π' (SDM Y') hU' hM' Ω') →
    PerfectAmplitudeComplex M' hM' E' →
    (hbc' : IsIso c') →
    (hproj' : IsIso ((canonicalProjectionMorphism (Ret[M']) (Ret[U'])
      (inducedEtaleRingedToposMorphism π' hM' hU')).1 H' (I'.cotangentObject hM' hB))) →
    let φ' := @universalCotangentMorphismComposite U' M' π' hU' hM' A' H'
      (Iρ'.cotangentObject hU' hC) (I'.cotangentObject hM' hB)
      (smoothTargetRelativeDifferential y' (SDM Y') (SDM S)
        aS hU' hC ρ' hρ' a' h F' eF').val
      c' hbc'
      (@NodalTraceData.trace U' M' π' hU' hM' tr traceData' ≫
        (etaleDerivedTensorUnitIso M').inv)
      hproj'
    (hPres' : pot'.presentation = I') →
    (eE' : DerivedCategory.Q.obj pot'.resolution ≅ E') →
    (eE'.hom ≫ φ' = pot'.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hM' hB) hPres')) →
    StableMapObstructionComplexWith y' p' q π' ρ' eComm'
      hM' hU' hB hC hρ' h F' eF' system hc'
      (fun condition => condition a a' aS)
      (fun _ I E φ =>
        ∃ (hPres : pot'.presentation = I)
          (eE : DerivedCategory.Q.obj pot'.resolution ≅ E),
          eE.hom ≫ φ = pot'.morphism ≫
            eqToHom (congrArg (fun P => P.cotangentObject hM' hB) hPres)) := by
  intro Ω' A' traceData' H' E' I' Iρ' c' hEiso' hPerf' hbc' hproj' φ' hPres' eE' heE'
  exact (stableMapObstructionComplexWith_iff y' p' q π' ρ' eComm'
    hM' hU' hB hC hρ' h F' eF' system hc' _ _).mpr
    ⟨hDesc', hEiso', hPerf', hbc', hproj', hPres', eE', heE'⟩

/-- Transport the universal cotangent morphism composite across a simultaneous target scheme
isomorphism and curve pullback. -/
theorem targetIso_differential_transport
    {Y Y' S : Scheme.{0}} (y : Y ⟶ S) (y' : Y' ⟶ S) [Smooth y] [Smooth y']
    (i : Y ≅ Y') (hi : i.hom ≫ y' = y)
    {M' U U' C : StackInGroupoids.{0}}
    (hM' : IsDeligneMumford M') (hU : IsDeligneMumford U) (hU' : IsDeligneMumford U')
    (hC : IsAlgebraicStack C)
    (π' : StackInGroupoids.Hom U' M')
    (ρ : StackInGroupoids.Hom U C) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (cU : StackInGroupoids.Hom U' U)
    (hρ' : IsRepresentableWith (fun _ _ _ => True) (cU.vcomp ρ))
    (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    (F' : StackInGroupoids.Hom U' (schemeStack Y'))
    (hF' : cU.vcomp (F.vcomp (schemeStackMap i.hom)) = F')
    (eF' : Cell(U', schemeStack S; F'.vcomp (schemeStackMap y'), (cU.vcomp ρ).vcomp h))
    (H' : Der[U']) (K' : Der[M'])
    (c₁ : (dmStackDerivedPullback π' hM' hU').obj K' ⟶
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := cU.vcomp ρ) hU' hC a').cotangentObject hU' hC)
    [IsIso c₁]
    (trace' : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')).obj H' ⟶ 𝟙_ Der[M'])
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M']) (Ret[U'])
      (inducedEtaleRingedToposMorphism π' hM' hU')).1 H' K')] :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U])
        (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω)
    let Ω' := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y') (SDM S) (SDM Y')).structureMap).1
    let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y']) (Ret[U'])
        (inducedEtaleRingedToposMorphism F' (SDM Y') hU')).obj Ω')
    let J := dmStackDerivedPullback cU hU hU'
    let R' := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')
    let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
    let Iρ' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := cU.vcomp ρ) hU' hC a'
    let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S) aS hU hC ρ hρ a' h F eF).val
    let d' := (smoothTargetRelativeDifferential y' (SDM Y') (SDM S) aS hU' hC (cU.vcomp ρ) hρ' a' h F' eF').val
    let jV := (RelativeDmCotangentDescent hU hU' hC hC ρ (cU.vcomp ρ) cU (𝟙 C.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.rightUnitor (cU.vcomp ρ)).symm Iρ Iρ').val
    ∃ m : J.obj A ≅ A',
      R'.map (tensorHom m.hom (𝟙 H')) ≫
        @universalCotangentMorphismComposite U' M' π' hU' hM' A' H'
          (Iρ'.cotangentObject hU' hC) K' d' c₁ ‹IsIso c₁› trace' hγ' =
        @universalCotangentMorphismComposite U' M' π' hU' hM' (J.obj A) H'
          (Iρ'.cotangentObject hU' hC) K' (J.map d ≫ jV) c₁ ‹IsIso c₁› trace' hγ' := by
  subst hF'
  intro Ω A Ω' A' J R' Iρ Iρ' d d' jV
  obtain ⟨m, hm⟩ := smoothTargetRelativeDifferential_targetIso_square
    y y' i hi (SDM Y) (SDM Y') (SDM S) aS
    hU hC ρ hρ a' h F eF
    hU' hC (cU.vcomp ρ) hρ' a' (𝟙 C.toSchPseudofunctor) cU
    (Pseudofunctor.StrongTrans.rightUnitor (cU.vcomp ρ)).symm
    h (Pseudofunctor.StrongTrans.leftUnitor h) eF'
  refine ⟨m, ?_⟩
  have hT := @universalCotangentMorphismComposite_transport U' M' π' hU' hM'
    (J.obj A) A' H' H' (Iρ'.cotangentObject hU' hC) (Iρ'.cotangentObject hU' hC) K'
    m (Iso.refl H') (Iso.refl (Iρ'.cotangentObject hU' hC))
    (J.map d ≫ jV) d' c₁ c₁ ‹IsIso c₁› ‹IsIso c₁› trace' trace' hγ' hγ'
    ((Iso.eq_inv_comp m).mpr (hm.trans (Category.comp_id _).symm))
    (by rw [Iso.refl_hom, Category.comp_id])
    (by rw [Iso.refl_hom, R'.map_id, Category.id_comp])
  rw [Iso.refl_hom] at hT
  exact hT

/-- Transport a stable-map relative perfect obstruction theory along a moduli fibrewise
equivalence and target scheme isomorphism over a fixed prestable-curve square, keeping
all source and target stacks as plain variables. -/
theorem stableMapRelativePOT_targetIso_arrow
    {Y Y' S : Scheme.{0}} (y : Y ⟶ S) (y' : Y' ⟶ S) [Smooth y] [Smooth y']
    (i : Y ≅ Y') (hi : i.hom ≫ y' = y)
    (baseDim : ℤ)
    (M M' : StackOver S)
    {B C U U' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (g : StackInGroupoids.Hom M'.X M.X) (hg : g.IsFiberwiseEquiv)
    (p' : StackInGroupoids.Hom M'.X B) (hp' : g.vcomp p = p')
    (eM : Cell(M'.X, B; g.vcomp p, p'.vcomp (𝟙 B.toSchPseudofunctor)))
    (heM : HEq (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm eM)
    (π' : StackInGroupoids.Hom U' M'.X) (ρ' : StackInGroupoids.Hom U' C)
    (eComm' : Cell(U', B; π'.vcomp p', ρ'.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (cU : StackInGroupoids.Hom U' U)
    (sq : TwoCartesianSquareAt (Y := U'.toSchPseudofunctor) π g cU π')
    (hr : cU.vcomp ρ = ρ')
    (heq : HEq ((Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator cU π p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cU eComm ≪≫
        (Pseudofunctor.StrongTrans.associator cU ρ q).symm) eComm')
    (hM' : IsDeligneMumford M'.X)
    (hU' : IsDeligneMumford U')
    (hρ' : IsRepresentableWith (fun _ _ _ => True) ρ')
    (F' : StackInGroupoids.Hom U' (schemeStack Y'))
    (hF' : cU.vcomp (D.F.vcomp (schemeStackMap i.hom)) = F')
    (eF' : Cell(U', schemeStack S; F'.vcomp (schemeStackMap y'), ρ'.vcomp D.h)) :
    let Ω' := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y') (SDM S) (SDM Y')).structureMap).1
    let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y']) (Ret[U'])
        (inducedEtaleRingedToposMorphism F' (SDM Y') hU')).obj Ω')
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hM' D.hB D.a
    let Iρ' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ') hU' D.hC D.a'
    let c' := (RelativeDmCotangentDescent hM' hU' D.hB D.hC p' ρ' π' q eComm' I' Iρ').val
    ∃ (hc' : hasAffineNodalSchemeCharts π')
      (pot' : RelativePerfectObstructionTheory p' hM' D.hB),
      D.pot.IsBaseChangeCompatible pot' g (𝟙 B.toSchPseudofunctor) eM ∧
      let traceData' := (D.system.descent π' hU' hM' hc').data
      let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
      let E' := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')).obj (A' ⊗ H')
      ∃ (hbc' : IsIso c')
        (hproj' : IsIso ((canonicalProjectionMorphism (Ret[M'.X]) (Ret[U'])
          (inducedEtaleRingedToposMorphism π' hM' hU')).1 H' (I'.cotangentObject hM' D.hB))),
        let φ' := @universalCotangentMorphismComposite U' M'.X π' hU' hM' A' H'
          (Iρ'.cotangentObject hU' D.hC) (I'.cotangentObject hM' D.hB)
          (smoothTargetRelativeDifferential y' (SDM Y') (SDM S)
            D.aS hU' D.hC ρ' hρ' D.a' D.h F' eF').val
          c' hbc'
          (@NodalTraceData.trace U' M'.X π' hU' hM' D.tr traceData' ≫
            (etaleDerivedTensorUnitIso M'.X).inv)
          hproj'
        ∃ (hPres' : pot'.presentation = I')
          (eE' : DerivedCategory.Q.obj pot'.resolution ≅ E'),
          eE'.hom ≫ φ' = pot'.morphism ≫
            eqToHom (congrArg (fun P => P.cotangentObject hM' D.hB) hPres') := by
  subst hp'
  subst hr
  have heM' : (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm = eM := eq_of_heq heM
  subst heM'
  have heq' : (Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
      Pseudofunctor.StrongTrans.associator cU π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cU eComm ≪≫
      (Pseudofunctor.StrongTrans.associator cU ρ q).symm = eComm' := eq_of_heq heq
  subst heq'
  intro Ω' A' I' Iρ' c'
  obtain ⟨hDesc0, hReal0⟩ := targetIso_obs_extract y baseDim M p q π ρ eComm D
  refine Exists.elim hReal0 fun _hbc h1 => ?_
  refine h1.elim fun _hproj h1 => ?_
  refine h1.elim fun hPres h1 => ?_
  refine h1.elim fun eE heE => ?_
  have hDesc := (cotangentMorphismDescentOnSquare_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC (SDM Y) (SDM S) D.hρ D.h D.F D.eF D.system D.hc).mp hDesc0
  rcases hDesc with ⟨_, _, _, _, hBC_all, _⟩
  refine Exists.elim ((universalCotangentMorphismBaseChange_iff ..).mp (hBC_all D.a D.a' D.aS)
      g cU π' sq hM' hU') fun hc' hA => ?_
  refine Exists.elim hA fun _hbc_sq hA => ?_
  refine Exists.elim hA fun _hproj_sq hA => ?_
  have hbIso := hA.1
  have htIso := hA.2.1
  refine Exists.elim (hA.2.2.2 D.a D.a') fun hcT hAt => ?_
  refine Exists.elim hAt fun hγT hEqT => ?_
  let traceData' := (D.system.descent π' hU' hM' hc').data
  let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
  let R' := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')
  obtain ⟨m, hTrans⟩ := targetIso_differential_transport y y' i hi
    hM' D.hU hU' D.hC π' ρ D.hρ cU hρ' D.a' D.aS D.h D.F D.eF F' hF' eF' H'
    (I'.cotangentObject hM' D.hB) c'
    (@NodalTraceData.trace U' M'.X π' hU' hM' D.tr traceData' ≫
      (etaleDerivedTensorUnitIso M'.X).inv)
  obtain ⟨pot', hCompat, hPres', eE', heE'⟩ :=
    targetIso_pot_assemble D.pot g hg
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) D.hM D.hB D.a) I'
      R' _ _ _ _ _ (tensorIso m (Iso.refl H')) rfl hbIso htIso
      ⟨hPres, eE, heE⟩ hEqT
      (by rw [eqToHom_refl, Category.id_comp, tensorIso_hom, Iso.refl_hom]; exact hTrans)
  exact ⟨hc', pot', hCompat, hcT, hγT, hPres', eE', heE'⟩

end HodgeAtoms.Stack
