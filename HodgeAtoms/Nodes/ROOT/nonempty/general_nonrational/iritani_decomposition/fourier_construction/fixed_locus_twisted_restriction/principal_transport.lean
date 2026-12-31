module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transport_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.scaling.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

seal inducedEtaleRingedToposMorphism in
/-- In a square of affine ambient schemes, if the first defining equation
pulls back to a multiple of the second, then transport of normalized kernel
sections multiplies the second conormal class by the restricted factor. -/
theorem bigJFixed_principal_transport {R R' : Type} [CommRing R] [CommRing R']
    (t : R) (t' u : R') (φ : R →+* R') (hφ : φ t = u * t')
    {U U' : Scheme.{0}} (i : U ⟶ Spec (.of R)) (i' : U' ⟶ Spec (.of R')) (h : U' ⟶ U) :
    let P := Spec (.of R)
    let P' := Spec (.of R')
    let r := Spec.map (CommRingCat.ofHom φ)
    let V := IdAt U
    let V' := IdAt U'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP' hU'
    let gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hP hP'
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hU'
    let B := (gi.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)
    let B' := (gi'.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P').toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P' ⊤)))).obj.obj (op V')
    let z := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
      (ULift.up ((Scheme.ΓSpecIso (.of R)).inv t))
    let z' := fun a : R' =>
      show (structureSheafCommRing (schemeStack P').toSchPseudofunctor).obj.obj
        (op (OpenAt P' ⊤)) from
      ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P')).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P'.Opens)))).hom
        (ULift.up ((Scheme.ΓSpecIso (.of R')).inv a))
    ∀ (e : Sheaf.RingedToposMorphism.Iso (gi.comp gh) (gr.comp gi')) (b : B) (b' : B')
      (s : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op V))
      (s' : (cotangentKernelInSourceRing.{1} gi'.structureMap).val.obj (op V')),
      cotangentKernelSectionValue gi.structureMap s =
        cotangentPulledBackRingSections gi.geometric (𝟙 _) b z →
      cotangentKernelSectionValue gi'.structureMap s' =
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) b' (z' t') →
      let base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gr gh e
      ∃ (p : (gh.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack U).toSchPseudofunctor) (Type 1)).obj
          (yoneda.obj V))).obj.obj (op V'))
        (s₁ : (cotangentKernelInSourceRing.{1} gi'.structureMap).val.obj (op V')),
        cotangentKernelSectionValue gi'.structureMap s₁ =
          cotangentPulledBackRingSections gh.geometric base.1 p
            (cotangentKernelSectionValue gi.structureMap s) ∧
        (∀ q : B', cotangentKernelSectionValue gi'.structureMap s₁ =
          cotangentPulledBackRingSections gi'.geometric (𝟙 _) q (z' (φ t))) ∧
        cotangentKernelSectionClass gi'.structureMap s₁ =
          (show (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor)).obj.obj
            (op V') from gi'.structureMap.hom.app (op V')
              (cotangentPulledBackRingSections gi'.geometric (𝟙 _) b' (z' u))) •
            cotangentKernelSectionClass gi'.structureMap s' := by
  intro P P' r V V' hP hU hP' hU' gi gi' gr gh B B' z z' e b b' s s' hs hs' base
  obtain ⟨p⟩ := bigJFixed_identity_point h
  obtain ⟨q, hq⟩ := exists_chartPullbackPoint r ⊤
  have hz : cotangentPulledBackRingSections gr.geometric gr.structureMap q z = z' (φ t) := by
    refine (chartPullbackPoint_ring r ⊤ q hq ((Scheme.ΓSpecIso (.of R)).inv t)).trans ?_
    exact congrArg (fun x => ((Sheaf.moduleDirectImageRingMap
      (etaleZariskiRingedToposMorphism P')).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P'.Opens)))).hom (ULift.up x))
          (Stacks.Hilbert.Chart.SpecMap_appTop_apply (CommRingCat.ofHom φ) t)
  have sq := squareBaseRingMap_pulledBackRingSections_of_subterminal gi gi' gr gh e
    b p q b' (isSubterminal_of_isTerminal (bigJFixed_open_terminal P).some) z
  let f := cotangentPulledBackRingSections (A := structureSheafCommRing (schemeStack P').toSchPseudofunctor) gi'.geometric (𝟙 _) b'
  obtain ⟨s₁, hv, hc⟩ := bigJFixed_kernel_smul gi'.structureMap (f (z' u)) s'
  have hm : z' (φ t) = z' u * z' t' := by
    have eq (a : R') : z' a = etaleZariskiRingEquiv P' ⊤ ((Scheme.ΓSpecIso (.of R')).inv a) := by
      unfold z'
      rw [Sheaf.moduleDirectImageRingMap_def]
      exact (etaleZariskiStructureMapOnOpens P' ⊤ ((Scheme.ΓSpecIso (.of R')).inv a)).trans
        (etaleZariskiRingEquiv_apply P' ⊤ _).symm
    rw [hφ, eq, eq, eq]
    exact (congrArg (etaleZariskiRingEquiv P' ⊤)
      ((Scheme.ΓSpecIso (.of R')).inv.hom.map_mul u t')).trans
        ((etaleZariskiRingEquiv P' ⊤).map_mul _ _)
  have hv' : cotangentKernelSectionValue gi'.structureMap s₁ = f (z' (φ t)) := by
    rw [hv, hs', hm]
    exact (f.map_mul _ _).symm
  refine ⟨p, s₁, ?_, fun c => ?_, hc⟩
  · exact hv'.trans ((congrArg f hz.symm).trans (sq.symm.trans (congrArg _ hs.symm)))
  · rw [(bigJFixed_open_unique i' V').allEq c b']
    exact hv'

end HodgeAtoms
