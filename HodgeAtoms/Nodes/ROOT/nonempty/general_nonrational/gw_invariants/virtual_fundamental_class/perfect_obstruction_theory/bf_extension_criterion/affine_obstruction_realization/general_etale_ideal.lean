module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningAffineFirstOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.square_zero_terminal_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.instIsRightAdjointSheafOfModulesObjSheafCommRingCatRingCatSh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.terminal_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.associated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.kernel_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- The étale ideal of a square-zero thickening `j : U ⟶ V` of an affine scheme `U ≅ Spec R` is
the sheaf associated to the kernel `M` of `Γ(V) ⟶ Γ(U)`, through any natural identification `θ`
of the étale associated module functor with the associated sheaf at the identity chart. The
isomorphism is pinned down on the identity chart: the section of the ideal given by a global
function `k ∈ M`, pulled back to the inverse-image structure sheaf, goes to the section of the
associated sheaf given by `k`. -/
theorem comparisonIdeal_affine_iso
    (R : CommRingCat.{u}) (U V : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U] (j : U ⟶ V)
    (hj : IsSquareZeroThickening j) :
    ∃ (hf : Function.Surjective j.appTop.hom) (hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥),
      letI := squareZeroKerModule j.appTop.hom hf hf2
      let M : ModuleCat.{u} R := (ModuleCat.restrictScalars
        ((Scheme.ΓSpecIso R).symm ≪≫
          Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv.toRingHom).obj
            (ModuleCat.of Γ(U, ⊤) (RingHom.ker j.appTop.hom))
      let φ := ((Scheme.ΓSpecIso R).symm ≪≫
        Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv |>.trans
        (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
        (((sheafToPresheaf _ _).mapIso (structureSheafComparison_gen
          (schemeStack U).toSchPseudofunctor)).app
            (op (schemeEtaleObj U (𝟙 U)))).ringCatIsoToRingEquiv
      let ψ := (sheafCompose (Jet U) (forget₂ CommRingCat RingCat.{u + 1})).map
          (Morph j).structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u + 1} (Jet U)).inv.app
          (ringCatSheaf (Struct U))
      letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ).IsRightAdjoint := by
        letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
          PresheafOfModules.instIsRightAdjointPushforward _
        exact SheafOfModules.instIsRightAdjointPushforward _
      ∀ θ : ModuleCat.uliftFunctor.{u + 1, u} R ⋙
            ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom ⋙
            associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
              (schemeEtaleObjIdentityIsTerminal U) ≅
          etaleAssociatedModuleFunctor.{u, u} R U eU,
        letI := Stacks.SheafOfModules.hasDerivedCategory (ringCatSheaf (Struct U))
        ∃ e : cotangentKernelInQuotientRing.{u + 1} (Morph j).structureMap ≅
            (SheafOfModules.restrictScalars
              (structureSheafComparison_gen (schemeStack U).toSchPseudofunctor).hom).obj
                ((etaleAssociatedModuleFunctor R U eU).obj M),
          Nonempty (((Morph j).geometric.L.obj
              ((presheafToSheaf (Jet V) (Type (u + 1))).obj
                (yoneda.obj (schemeEtaleObj V (𝟙 V))))).obj.obj (op (schemeEtaleObj U (𝟙 U)))) ∧
          ∀ (p : ((Morph j).geometric.L.obj
              ((presheafToSheaf (Jet V) (Type (u + 1))).obj
                (yoneda.obj (schemeEtaleObj V (𝟙 V))))).obj.obj (op (schemeEtaleObj U (𝟙 U))))
            (k : RingHom.ker j.appTop.hom),
            ∃ s : (cotangentKernelInSourceRing (Morph j).structureMap).val.obj
                (op (schemeEtaleObj U (𝟙 U))),
              (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _) ψ)).val.app
                  (op (schemeEtaleObj U (𝟙 U))) s =
                cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
                  (schemeEtaleRingEquiv V (𝟙 V) k.1) ∧
              e.hom.val.app (op (schemeEtaleObj U (𝟙 U)))
                  (((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) ψ).unit.app
                    (cotangentKernelInSourceRing (Morph j).structureMap :)).val.app
                      (op (schemeEtaleObj U (𝟙 U))) s) =
                (θ.hom.app M).val.app (op (schemeEtaleObj U (𝟙 U)))
                  ((associatedSheafAdjunction
                    (structureSheaf (schemeStack U).toSchPseudofunctor)
                    (schemeEtaleObjIdentityIsTerminal U)).unit.app
                      ((ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom).obj
                        ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k)) := by
  have : IsClosedImmersion j := hj.1
  have hsur : Function.Surjective j.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker j ⟨2, hj.2⟩).surj
  have : IsAffine V :=
    Stacks.Thickenings.isAffine_of_isFirstOrderThickening (i := j) ⟨hj.1, hj.2⟩
  have hf : Function.Surjective j.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  have hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥ := by
    have h := congrArg (fun I : V.IdealSheafData => I.ideal ⟨⊤, isAffineOpen_top V⟩) hj.2
    simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply] at h
    exact h
  refine ⟨hf, hf2, ?_⟩
  let := squareZeroKerModule j.appTop.hom hf hf2
  intro M φ ψ θ
  let T := schemeEtaleObj U (𝟙 U)
  let morph := inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM V) (SchemeDM U)
  let φs := morph.structureMap
  have hsurj : Sheaf.IsLocallySurjective φs := squareZeroEtaleLocallySurjective.{u} j hj
  have hsq : cotangentStructureKernelSquareZero.{u + 1} φs := squareZeroEtaleKernel.{u} j hj
  let := Stacks.SheafOfModules.hasDerivedCategory (ringCatSheaf (Struct U))
  refine (cotangentKernelInQuotientRing_sections φs hsurj hsq T).elim fun m hm => ?_
  have hp := thickening_pullbackSections_identity j hsur
  refine hp.1.elim fun p0 => ?_
  let A := (ringedInverseImage morph.geometric).obj (Struct V)
  let r0 : Γ(V, ⊤) ≃+* A.obj.obj (op T) :=
    (schemeEtaleRingEquiv V (𝟙 V)).trans (RingEquiv.ofBijective _ (hp.2 p0).1)
  let wT : Γ(U, ⊤) ≃+* (Struct U).obj.obj (op T) := schemeEtaleRingEquiv U (𝟙 U)
  have hφ0 : ∀ a : Γ(V, ⊤), (φs.hom.app (op T)).hom (r0 a) = wT (j.appTop.hom a) :=
    fun a => (hp.2 p0).2 a
  refine (squareZero_terminal_equiv (A := A.obj.obj (op T))
    (S' := (Struct U).obj.obj (op T))
    (M := (cotangentKernelInQuotientRing.{u + 1} φs).val.obj (op T)) j.appTop.hom hf hf2 r0
    (φs.hom.app (op T)).hom wT hφ0 m hm.1 hm.2.1 hm.2.2.1).elim fun z hz => ?_
  refine (etaleAssociatedModule_iso_of_terminal_sections R U eU
    (cotangentKernelInQuotientRing.{u + 1} φs)
    (comparisonIdeal_isQuasicoherent_of_affine j hj) M z (fun r k => hz.2 _ k) θ).elim
    fun e he => ?_
  refine ⟨e, ⟨p0⟩, fun p k => ?_⟩
  refine (hm.2.2.2 (z k)).elim fun s hs => ?_
  refine ⟨s, hs.1.trans ((hz.1 k).trans ?_), (congrArg (e.hom.val.app (op T)) hs.2).trans (he k)⟩
  have h3 : p0 = p := by
    have := morph.geometric.preservesFiniteLimits
    have hTT : IsTerminal (morph.geometric.L.obj ((presheafToSheaf (Jet V) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V (𝟙 V))))) :=
      IsTerminal.isTerminalObj morph.geometric.L _ (IsTerminal.isTerminalObj
        (presheafToSheaf (Jet V) (Type (u + 1))) _
        (IsTerminal.isTerminalObj yoneda _ (schemeEtaleObjIdentityIsTerminal V)))
    exact (((Types.isTerminalEquivUnique _) (IsTerminal.isTerminalObj
      (sheafToPresheaf (Jet U) (Type (u + 1)) ⋙ (evaluation _ _).obj (op T)) _
        hTT)).instSubsingleton).elim _ _
  exact congrArg (fun q => cotangentPulledBackRingSections morph.geometric (A := Struct V) (𝟙 _) q
    (schemeEtaleRingEquiv V (𝟙 V) k.1)) h3

end HodgeAtoms.Stack
