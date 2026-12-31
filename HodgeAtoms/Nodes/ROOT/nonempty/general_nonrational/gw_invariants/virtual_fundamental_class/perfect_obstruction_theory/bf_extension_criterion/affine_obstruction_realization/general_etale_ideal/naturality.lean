module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.terminal_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.inverse_image_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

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

set_option quotPrecheck false in
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

/-- The ring identification from `R` to the structure sheaf sections at the identity étale chart
of `U ≅ Spec R`. -/
noncomputable abbrev affineTerminalRingEquiv (R : CommRingCat.{u}) (U : Scheme.{u})
    (eU : U ≅ Spec R) :=
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv |>.trans
    (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
    (((sheafToPresheaf _ _).mapIso (structureSheafComparison_gen
      (schemeStack U).toSchPseudofunctor)).app
        (op (schemeEtaleObj U (𝟙 U)))).ringCatIsoToRingEquiv

/-- The module of global functions in the square-zero kernel of an affine thickening, viewed as
an `R`-module through the identification `U ≅ Spec R`. -/
noncomputable abbrev affineThickeningKerModule (R : CommRingCat.{u}) (U : Scheme.{u})
    (eU : U ≅ Spec R) {V : Scheme.{u}} (j : U ⟶ V)
    (hf : Function.Surjective j.appTop.hom)
    (hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥) : ModuleCat.{u} R :=
  letI := squareZeroKerModule j.appTop.hom hf hf2
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv.toRingHom).obj
      (ModuleCat.of Γ(U, ⊤) (RingHom.ker j.appTop.hom))

/-- The étale associated module of the kernel module of an affine thickening, viewed through the
comparison of the structure sheaves. -/
noncomputable abbrev affineEtaleAssocModule (R : CommRingCat.{u}) (U : Scheme.{u})
    (eU : U ≅ Spec R) (M : ModuleCat.{u} R) :
    SheafOfModules.{u + 1} (ringCatSheaf (Struct U)) :=
  (SheafOfModules.restrictScalars
    (structureSheafComparison_gen (schemeStack U).toSchPseudofunctor).hom).obj
      ((etaleAssociatedModuleFunctor.{u, u} R U eU).obj M)

/-- The ring-sheaf map underlying the pushforward of the structure sheaf along a scheme
morphism on the small étale site. -/
noncomputable abbrev etalePushforwardRingMap {U V : Scheme.{u}} (j : U ⟶ V) :=
  (sheafCompose (Jet U) (forget₂ CommRingCat RingCat.{u + 1})).map
      (Morph j).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} (Jet U)).inv.app
      (ringCatSheaf (Struct U))

/-- The pushforward of module sheaves along the ring-sheaf map of a scheme morphism is a right
adjoint. -/
theorem etalePushforwardRingMap_isRightAdjoint {U V : Scheme.{u}} (j : U ⟶ V) :
    (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _)
      (etalePushforwardRingMap j)).IsRightAdjoint := by
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _)
      (etalePushforwardRingMap j).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  exact SheafOfModules.instIsRightAdjointPushforward _

/-- The terminal-chart compatibility of an ideal identification for an affine square-zero
thickening. -/
noncomputable abbrev TerminalIdealCompatible (R : CommRingCat.{u}) (U V : Scheme.{u})
    (eU : U ≅ Spec R) (j : U ⟶ V) (hj : IsSquareZeroThickening j)
    (hf : Function.Surjective j.appTop.hom)
    (hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U)))]
    (θ : ModuleCat.uliftFunctor.{u + 1, u} R ⋙
          ModuleCat.restrictScalars.{u + 1} (affineTerminalRingEquiv R U eU).symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U) ≅
        etaleAssociatedModuleFunctor.{u, u} R U eU)
    (e : comparisonIdeal j ≅
      affineEtaleAssocModule R U eU (affineThickeningKerModule R U eU j hf hf2)) : Prop :=
  letI := squareZeroKerModule j.appTop.hom hf hf2
  let M : ModuleCat.{u} R := affineThickeningKerModule R U eU j hf hf2
  let ψ := etalePushforwardRingMap j
  letI := etalePushforwardRingMap_isRightAdjoint j
  ∀ (p : ((Morph j).geometric.L.obj
        ((presheafToSheaf (Jet V) (Type (u + 1))).obj
          (yoneda.obj (schemeEtaleObj V (𝟙 V))))).obj.obj
            (op (schemeEtaleObj U (𝟙 U))))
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
          ((associatedSheafAdjunction (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U)).unit.app
              ((ModuleCat.restrictScalars.{u + 1}
                (affineTerminalRingEquiv R U eU).symm.toRingHom).obj
                  ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k))

/-- A map of thickenings induces a map on the global kernels of the structure-sheaf maps. -/
theorem appTop_ker_map {U₁ U₂ V₁ V₂ : Scheme.{u}} {j₁ : U₁ ⟶ V₁} {j₂ : U₂ ⟶ V₂}
    {a : U₁ ⟶ U₂} {b : V₁ ⟶ V₂} (w : a ≫ j₂ = j₁ ≫ b)
    (k : RingHom.ker j₂.appTop.hom) :
    j₁.appTop.hom (b.appTop.hom k.1) = 0 := by
  rw [← RingHom.mem_ker]
  have h1 : (a ≫ j₂).appTop.hom k.1 = a.appTop.hom (j₂.appTop.hom k.1) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h2 : (j₁ ≫ b).appTop.hom k.1 = j₁.appTop.hom (b.appTop.hom k.1) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h := congrArg (fun m : U₁ ⟶ V₂ => m.appTop.hom k.1) w
  rw [h1, h2, show j₂.appTop.hom k.1 = 0 from k.2, map_zero] at h
  exact h.symm

/-- The chosen inclusion of the quotient-ring conormal kernel sends the adjunction unit of a
source-kernel section to its image under the canonical kernel inclusion. -/
theorem cotangentKernelInQuotientRing_unit_apply {U V : Scheme.{u}} (j : U ⟶ V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U)))]
    (surj : Sheaf.IsLocallySurjective (Morph j).structureMap)
    (sq : cotangentStructureKernelSquareZero.{u + 1} (Morph j).structureMap)
    (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
    (s : (cotangentKernelInSourceRing (Morph j).structureMap).val.obj (op W)) :
    letI := etalePushforwardRingMap_isRightAdjoint j
    ((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap surj sq).exists.choose).val.app
        (op W)
        (((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
          (etalePushforwardRingMap j)).unit.app
          (cotangentKernelInSourceRing (Morph j).structureMap :)).val.app (op W) s) =
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _)
        (etalePushforwardRingMap j))).val.app (op W) s :=
  ((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap surj sq).exists.choose_spec).1 W s

/-- The chosen inclusion of the quotient-ring conormal kernel is injective on sections over every
étale object. -/
theorem cotangentKernelInQuotientRing_injective {U V : Scheme.{u}} (j : U ⟶ V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U)))]
    (surj : Sheaf.IsLocallySurjective (Morph j).structureMap)
    (sq : cotangentStructureKernelSquareZero.{u + 1} (Morph j).structureMap)
    (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor) :
    Function.Injective
      (((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap surj sq).exists.choose).val.app
        (op W)) :=
  ((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap surj sq).exists.choose_spec).2.1 W

/-- For any morphism of schemes and the identity étale charts at source and target, the inverse
image of the terminal chart has a point over the terminal chart. -/
theorem exists_terminalEtalePoint_of_schemeMap {A B : Scheme.{u}} (f : A ⟶ B) :
    Nonempty (((Morph f).geometric.L.obj
      ((presheafToSheaf (Jet B) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj B (𝟙 B))))).obj.obj
          (op (schemeEtaleObj A (𝟙 A)))) := by
  obtain ⟨pt, -⟩ := inducedEtaleInverseImage_points (schemeStackMap f)
    (SchemeDM B) (SchemeDM A)
  have h0 : IsPullback f (𝟙 A) (𝟙 B) f :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨⟨s, hs⟩, -⟩ := schemeChart_sectionPair_universal f
    (Scheme.Etale.mk (𝟙 B)) (Scheme.Etale.mk (𝟙 A)) f h0
  exact ⟨pt (schemeEtaleObj B (𝟙 B)) (schemeEtaleObj A (𝟙 A)) s⟩

/-- On identity étale charts, the structure map of any scheme morphism takes the pulled-back
section of a global function to the corresponding global section. -/
theorem pulledBackRingSections_structureMap_terminal {A B : Scheme.{u}} (f : A ⟶ B)
    (p : ((Morph f).geometric.L.obj
      ((presheafToSheaf (Jet B) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj B (𝟙 B))))).obj.obj
          (op (schemeEtaleObj A (𝟙 A))))
    (a : Γ(B, ⊤)) :
    (Morph f).structureMap.hom.app (op (schemeEtaleObj A (𝟙 A)))
        (cotangentPulledBackRingSections (Morph f).geometric (A := Struct B) (𝟙 _) p
          (schemeEtaleRingEquiv B (𝟙 B) a)) =
      schemeEtaleRingEquiv A (𝟙 A) (f.appTop a) := by
  let geom := inducedEtaleGeometricMorphism (schemeStackMap f) (SchemeDM B) (SchemeDM A)
  let T := geom.L.obj ((presheafToSheaf (Jet B) (Type (u + 1))).obj
    (yoneda.obj (schemeEtaleObj B (𝟙 B))))
  obtain ⟨pt, -, hβ, -⟩ := inducedEtaleInverseImage_points (schemeStackMap f)
    (SchemeDM B) (SchemeDM A)
  have h0 : IsPullback f (𝟙 A) (𝟙 B) f :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨⟨s, hs⟩, -⟩ := schemeChart_sectionPair_universal f
    (Scheme.Etale.mk (𝟙 B)) (Scheme.Etale.mk (𝟙 A)) f h0
  let p0 := pt (schemeEtaleObj B (𝟙 B)) (schemeEtaleObj A (𝟙 A)) s
  have hU : IsTerminal (schemeEtaleObj A (𝟙 A)) := schemeEtaleObjIdentityIsTerminal A
  have := geom.preservesFiniteLimits
  have hT : IsTerminal T :=
    IsTerminal.isTerminalObj geom.L _ (IsTerminal.isTerminalObj
      (presheafToSheaf (Jet B) (Type (u + 1))) _
      (IsTerminal.isTerminalObj yoneda _ (schemeEtaleObjIdentityIsTerminal B)))
  have hsub : ∀ W, Subsingleton (T.obj.obj (op W)) := fun W =>
    ((Types.isTerminalEquivUnique _) (IsTerminal.isTerminalObj
      (sheafToPresheaf (Jet A) (Type (u + 1)) ⋙ (evaluation _ _).obj (op W)) T hT)).instSubsingleton
  have hp : p = p0 := (hsub _).elim _ _
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction geom
  have h2 := (ringedInverseImage_sections_locally_pulledBack geom (Struct B)).2
    (Morph f).structureMap p (schemeEtaleRingEquiv B (𝟙 B) a)
  refine h2.symm.trans ?_
  refine (evaluateDirectImageSection_ring geom (Morph f).structureMap p _).symm.trans ?_
  have hstr : adj.homEquiv _ _ (Morph f).structureMap =
      structureSheafRingMap (schemeStackMap f) (SchemeDM B) (SchemeDM A) :=
    Equiv.apply_symm_apply _ _
  rw [hstr, schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply, hp]
  refine (hβ _ _ s _).trans (congrArg _ ?_)
  rw [hs]
  exact representedGlobalSectionsEvaluation_transport _ _ f a

/-- At the identity étale chart, the chosen quotient-kernel inclusion sends the `e₂`-inverse of
the associated section of a kernel element to its pulled-back ring section. -/
theorem terminalIdeal_directValue
    (R : CommRingCat.{u}) (U V : Scheme.{u}) (eU : U ≅ Spec R)
    (j : U ⟶ V) (hj : IsSquareZeroThickening j)
    (hf : Function.Surjective j.appTop.hom)
    (hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U)))]
    (θ : ModuleCat.uliftFunctor.{u + 1, u} R ⋙
          ModuleCat.restrictScalars.{u + 1} (affineTerminalRingEquiv R U eU).symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U) ≅
        etaleAssociatedModuleFunctor.{u, u} R U eU)
    (e : comparisonIdeal j ≅
      affineEtaleAssocModule R U eU (affineThickeningKerModule R U eU j hf hf2))
    (he : TerminalIdealCompatible R U V eU j hj hf hf2 θ e)
    (p : ((Morph j).geometric.L.obj
      ((presheafToSheaf (Jet V) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V (𝟙 V))))).obj.obj
          (op (schemeEtaleObj U (𝟙 U))))
    (k : RingHom.ker j.appTop.hom) :
    let hsurj := (squareZeroEtaleQuotient j hj).1
    let hsq := (squareZeroEtaleQuotient j hj).2
    let M := affineThickeningKerModule R U eU j hf hf2
    let m := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      hsurj hsq).exists.choose
    let TU := schemeEtaleObj U (𝟙 U)
    m.val.app (op TU)
      (e.inv.val.app (op TU)
        ((θ.hom.app M).val.app (op TU)
          ((associatedSheafAdjunction (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U)).unit.app
              ((ModuleCat.restrictScalars.{u + 1}
                (affineTerminalRingEquiv R U eU).symm.toRingHom).obj
                  ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k))))
    = cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
        (schemeEtaleRingEquiv V (𝟙 V) k.1) := by
  dsimp only
  let hsurj := (squareZeroEtaleQuotient j hj).1
  let hsq := (squareZeroEtaleQuotient j hj).2
  let M := affineThickeningKerModule R U eU j hf hf2
  let m := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
    hsurj hsq).exists.choose
  let TU := schemeEtaleObj U (𝟙 U)
  letI := etalePushforwardRingMap_isRightAdjoint j
  obtain ⟨s, hs_under, hs_e⟩ := he p k
  let η : (comparisonIdeal j).val.obj (op TU) :=
    ((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
      (etalePushforwardRingMap j)).unit.app
      (cotangentKernelInSourceRing (Morph j).structureMap :)).val.app (op TU) s
  have hη : e.hom.val.app (op TU) η =
      (θ.hom.app M).val.app (op TU)
        ((associatedSheafAdjunction (structureSheaf (schemeStack U).toSchPseudofunctor)
          (schemeEtaleObjIdentityIsTerminal U)).unit.app
            ((ModuleCat.restrictScalars.{u + 1}
              (affineTerminalRingEquiv R U eU).symm.toRingHom).obj
                ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k)) := hs_e
  have iso_eval_left : ∀ {X Y : SheafOfModules.{u + 1} (ringCatSheaf (Struct U))}
      (e : X ≅ Y) (z : X.val.obj (op TU)),
      (e.inv.val.app (op TU)) ((e.hom.val.app (op TU)) z) = z := by
    intro X Y e z
    have h := congrArg (fun m : X ⟶ X => (m.val.app (op TU)).hom z) e.hom_inv_id
    simp only [Stacks.SheafOfModules.comp_val_app_hom_apply, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h
  have hx : e.inv.val.app (op TU)
        ((θ.hom.app M).val.app (op TU)
          ((associatedSheafAdjunction (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U)).unit.app
              ((ModuleCat.restrictScalars.{u + 1}
                (affineTerminalRingEquiv R U eU).symm.toRingHom).obj
                  ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k))) = η := by
    rw [← hη]
    exact iso_eval_left e η
  rw [hx]
  exact (cotangentKernelInQuotientRing_unit_apply j hsurj hsq TU s).trans hs_under

/-- If a section of the quotient-ring conormal kernel has the same underlying ring section as a
kernel element, then the ideal comparison sends it to the associated section of that element. -/
theorem terminalIdeal_homValue
    (R : CommRingCat.{u}) (U V : Scheme.{u}) (eU : U ≅ Spec R)
    (j : U ⟶ V) (hj : IsSquareZeroThickening j)
    (hf : Function.Surjective j.appTop.hom)
    (hf2 : RingHom.ker j.appTop.hom ^ 2 = ⊥)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U)))]
    (θ : ModuleCat.uliftFunctor.{u + 1, u} R ⋙
          ModuleCat.restrictScalars.{u + 1} (affineTerminalRingEquiv R U eU).symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U) ≅
        etaleAssociatedModuleFunctor.{u, u} R U eU)
    (e : comparisonIdeal j ≅
      affineEtaleAssocModule R U eU (affineThickeningKerModule R U eU j hf hf2))
    (he : TerminalIdealCompatible R U V eU j hj hf hf2 θ e)
    (p : ((Morph j).geometric.L.obj
      ((presheafToSheaf (Jet V) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V (𝟙 V))))).obj.obj
          (op (schemeEtaleObj U (𝟙 U))))
    (k : RingHom.ker j.appTop.hom)
    (x : (comparisonIdeal j).val.obj (op (schemeEtaleObj U (𝟙 U))))
    (hx : (((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose).val.app
        (op (schemeEtaleObj U (𝟙 U)))) x =
      cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
        (schemeEtaleRingEquiv V (𝟙 V) k.1)) :
    e.hom.val.app (op (schemeEtaleObj U (𝟙 U))) x =
      (θ.hom.app (affineThickeningKerModule R U eU j hf hf2)).val.app
        (op (schemeEtaleObj U (𝟙 U)))
        ((associatedSheafAdjunction (structureSheaf (schemeStack U).toSchPseudofunctor)
          (schemeEtaleObjIdentityIsTerminal U)).unit.app
            ((ModuleCat.restrictScalars.{u + 1}
              (affineTerminalRingEquiv R U eU).symm.toRingHom).obj
                ((ModuleCat.uliftFunctor.{u + 1, u} R).obj
                  (affineThickeningKerModule R U eU j hf hf2))) (ULift.up k)) := by
  let hsurj := (squareZeroEtaleQuotient j hj).1
  let hsq := (squareZeroEtaleQuotient j hj).2
  let M := affineThickeningKerModule R U eU j hf hf2
  let TU := schemeEtaleObj U (𝟙 U)
  letI := etalePushforwardRingMap_isRightAdjoint j
  obtain ⟨s, hs_under, hs_e⟩ := he p k
  let η : (comparisonIdeal j).val.obj (op TU) :=
    ((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
      (etalePushforwardRingMap j)).unit.app
      (cotangentKernelInSourceRing (Morph j).structureMap :)).val.app (op TU) s
  have hη : (((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
        hsurj hsq).exists.choose).val.app (op TU)) η =
      cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
        (schemeEtaleRingEquiv V (𝟙 V) k.1) :=
    (cotangentKernelInQuotientRing_unit_apply j hsurj hsq TU s).trans hs_under
  have hxη : x = η := by
    have hinj := cotangentKernelInQuotientRing_injective j hsurj hsq TU
    exact hinj (hx.trans hη.symm)
  rw [hxη]
  exact hs_e

/-- The square of ringed topoi for a commutative square of schemes is compatible with the
canonical terminal-chart points, so its base ring map carries pulled-back terminal sections to
their pulled-back values on the other side. -/
theorem squareBaseRingMap_pulledBackRingSections_terminal
    {U₁ U₂ V₁ V₂ : Scheme.{u}} {j₁ : U₁ ⟶ V₁} {j₂ : U₂ ⟶ V₂}
    {a : U₁ ⟶ U₂} {b : V₁ ⟶ V₂} (w : a ≫ j₂ = j₁ ≫ b)
    (p₂ : ((Morph j₂).geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V₂ (𝟙 V₂))))).obj.obj
          (op (schemeEtaleObj U₂ (𝟙 U₂))))
    (pₐ : ((Morph a).geometric.L.obj
      ((presheafToSheaf (Jet U₂) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj U₂ (𝟙 U₂))))).obj.obj
          (op (schemeEtaleObj U₁ (𝟙 U₁))))
    (p_b : ((Morph b).geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V₂ (𝟙 V₂))))).obj.obj
          (op (schemeEtaleObj V₁ (𝟙 V₁))))
    (p₁ : ((Morph j₁).geometric.L.obj
      ((presheafToSheaf (Jet V₁) (Type (u + 1))).obj
        (yoneda.obj (schemeEtaleObj V₁ (𝟙 V₁))))).obj.obj
          (op (schemeEtaleObj U₁ (𝟙 U₁))))
    (z : (Struct V₂).obj.obj (op (schemeEtaleObj V₂ (𝟙 V₂)))) :
    cotangentPulledBackRingSections (Morph a).geometric
      (RingedToposMorphism.squareBaseRingMap (Morph j₂) (Morph j₁) (Morph b) (Morph a)
        (squareZeroSchemeEtaleSquare_exists w).choose).1 pₐ
      (cotangentPulledBackRingSections (Morph j₂).geometric (A := Struct V₂) (𝟙 _) p₂ z)
    =
    cotangentPulledBackRingSections (Morph j₁).geometric (A := Struct V₁) (𝟙 _) p₁
      (cotangentPulledBackRingSections (Morph b).geometric (Morph b).structureMap p_b z) := by
  let TU1 := schemeEtaleObj U₁ (𝟙 U₁)
  let TU2 := schemeEtaleObj U₂ (𝟙 U₂)
  let TV1 := schemeEtaleObj V₁ (𝟙 V₁)
  let TV2 := schemeEtaleObj V₂ (𝟙 V₂)
  let f₁ := Morph j₁
  let f₂ := Morph j₂
  let gA := Morph a
  let hB := Morph b
  let eps := (squareZeroSchemeEtaleSquare_exists w).choose
  have hTV2 : IsTerminal ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj
      (yoneda.obj TV2)) :=
    IsTerminal.isTerminalObj (presheafToSheaf (Jet V₂) (Type (u + 1))) _
      (IsTerminal.isTerminalObj yoneda _ (schemeEtaleObjIdentityIsTerminal V₂))
  have hTh : IsTerminal (hB.geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj (yoneda.obj TV2))) := by
    have := hB.geometric.preservesFiniteLimits
    exact IsTerminal.isTerminalObj hB.geometric.L _ hTV2
  have hTtarget : IsTerminal (((Morph b).comp (Morph j₁)).geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj (yoneda.obj TV2))) := by
    change IsTerminal (f₁.geometric.L.obj (hB.geometric.L.obj
      ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj (yoneda.obj TV2))))
    have := f₁.geometric.preservesFiniteLimits
    exact IsTerminal.isTerminalObj f₁.geometric.L _ hTh
  have H : SecMap (Jet U₁) TU1
        (gA.geometric.L.obj ((presheafToSheaf (Jet U₂) (Type (u + 1))).obj
          (yoneda.obj TU2))) pₐ ≫
        gA.geometric.L.map (SecMap (Jet U₂) TU2
          (f₂.geometric.L.obj ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj
            (yoneda.obj TV2))) p₂) ≫
        eps.toGeometricIso.alpha.hom.app
          ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj (yoneda.obj TV2)) =
      SecMap (Jet U₁) TU1
        (f₁.geometric.L.obj ((presheafToSheaf (Jet V₁) (Type (u + 1))).obj
          (yoneda.obj TV1))) p₁ ≫
        f₁.geometric.L.map (SecMap (Jet V₁) TV1
          (hB.geometric.L.obj ((presheafToSheaf (Jet V₂) (Type (u + 1))).obj
            (yoneda.obj TV2))) p_b) := by
    exact hTtarget.hom_ext _ _
  exact squareBaseRingMap_pulledBackRingSections f₂ f₁ hB gA eps p₂ pₐ p_b p₁ H z

/-- Naturality of the affine ideal comparison at the terminal étale chart. For a commutative
square of affine square-zero thickenings, the pullback of the second comparison followed by the
conormal coefficient map and the first comparison is the associated-module image of the induced
map on kernels. -/
theorem comparisonIdeal_affine_iso_natural
    (R₁ R₂ : CommRingCat.{u}) (U₁ U₂ V₁ V₂ : Scheme.{u})
    (eU₁ : U₁ ≅ Spec R₁) (eU₂ : U₂ ≅ Spec R₂)
    [IsAffine U₁] [IsAffine U₂]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U₁)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Struct U₂)))]
    (j₁ : U₁ ⟶ V₁) (j₂ : U₂ ⟶ V₂)
    (hj₁ : IsSquareZeroThickening j₁) (hj₂ : IsSquareZeroThickening j₂)
    (hf₁ : Function.Surjective j₁.appTop.hom)
    (hf2₁ : RingHom.ker j₁.appTop.hom ^ 2 = ⊥)
    (hf₂ : Function.Surjective j₂.appTop.hom)
    (hf2₂ : RingHom.ker j₂.appTop.hom ^ 2 = ⊥)
    (a : U₁ ⟶ U₂) (b : V₁ ⟶ V₂) (w : a ≫ j₂ = j₁ ≫ b) :
    ∀ (θ₁ : ModuleCat.uliftFunctor.{u + 1, u} R₁ ⋙
          ModuleCat.restrictScalars.{u + 1}
            (affineTerminalRingEquiv R₁ U₁ eU₁).symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U₁).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U₁) ≅
        etaleAssociatedModuleFunctor.{u, u} R₁ U₁ eU₁)
      (θ₂ : ModuleCat.uliftFunctor.{u + 1, u} R₂ ⋙
          ModuleCat.restrictScalars.{u + 1}
            (affineTerminalRingEquiv R₂ U₂ eU₂).symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U₂).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U₂) ≅
        etaleAssociatedModuleFunctor.{u, u} R₂ U₂ eU₂)
      (e₁ : comparisonIdeal j₁ ≅
        affineEtaleAssocModule R₁ U₁ eU₁
          (affineThickeningKerModule R₁ U₁ eU₁ j₁ hf₁ hf2₁))
      (e₂ : comparisonIdeal j₂ ≅
        affineEtaleAssocModule R₂ U₂ eU₂
          (affineThickeningKerModule R₂ U₂ eU₂ j₂ hf₂ hf2₂))
      (he₁ : TerminalIdealCompatible R₁ U₁ V₁ eU₁ j₁ hj₁ hf₁ hf2₁ θ₁ e₁)
      (he₂ : TerminalIdealCompatible R₂ U₂ V₂ eU₂ j₂ hj₂ hf₂ hf2₂ θ₂ e₂),
      ∀ (pₐ : ((Morph a).geometric.L.obj
              ((presheafToSheaf (Jet U₂) (Type (u + 1))).obj
                (yoneda.obj (schemeEtaleObj U₂ (𝟙 U₂))))).obj.obj
                  (op (schemeEtaleObj U₁ (𝟙 U₁))))
        (k₂ : RingHom.ker j₂.appTop.hom),
        let k₁ : RingHom.ker j₁.appTop.hom :=
          ⟨b.appTop k₂.1, appTop_ker_map w k₂⟩
        e₁.hom.val.app (op (schemeEtaleObj U₁ (𝟙 U₁)))
            ((squareZeroEtaleCoefficientMap hj₂ hj₁ w).val.app
              (op (schemeEtaleObj U₁ (𝟙 U₁)))
              (modulePullbackPointValue (Morph a) (comparisonIdeal j₂) pₐ
                (e₂.inv.val.app (op (schemeEtaleObj U₂ (𝟙 U₂)))
                  ((θ₂.hom.app
                    (affineThickeningKerModule R₂ U₂ eU₂ j₂ hf₂ hf2₂)).val.app
                      (op (schemeEtaleObj U₂ (𝟙 U₂)))
                    ((associatedSheafAdjunction
                      (structureSheaf (schemeStack U₂).toSchPseudofunctor)
                      (schemeEtaleObjIdentityIsTerminal U₂)).unit.app
                        ((ModuleCat.restrictScalars.{u + 1}
                          (affineTerminalRingEquiv R₂ U₂ eU₂).symm.toRingHom).obj
                            ((ModuleCat.uliftFunctor.{u + 1, u} R₂).obj
                              (affineThickeningKerModule R₂ U₂ eU₂ j₂ hf₂ hf2₂)))
                          (ULift.up k₂)))))) =
          (θ₁.hom.app
            (affineThickeningKerModule R₁ U₁ eU₁ j₁ hf₁ hf2₁)).val.app
              (op (schemeEtaleObj U₁ (𝟙 U₁)))
            ((associatedSheafAdjunction
              (structureSheaf (schemeStack U₁).toSchPseudofunctor)
              (schemeEtaleObjIdentityIsTerminal U₁)).unit.app
                ((ModuleCat.restrictScalars.{u + 1}
                  (affineTerminalRingEquiv R₁ U₁ eU₁).symm.toRingHom).obj
                    ((ModuleCat.uliftFunctor.{u + 1, u} R₁).obj
                      (affineThickeningKerModule R₁ U₁ eU₁ j₁ hf₁ hf2₁)))
                  (ULift.up k₁)) := by
  intro θ₁ θ₂ e₁ e₂ he₁ he₂ pₐ k₂
  letI := squareZeroKerModule j₁.appTop.hom hf₁ hf2₁
  letI := squareZeroKerModule j₂.appTop.hom hf₂ hf2₂
  let M₁ : ModuleCat.{u} R₁ := affineThickeningKerModule R₁ U₁ eU₁ j₁ hf₁ hf2₁
  let M₂ : ModuleCat.{u} R₂ := affineThickeningKerModule R₂ U₂ eU₂ j₂ hf₂ hf2₂
  let φ₁ := affineTerminalRingEquiv R₁ U₁ eU₁
  let φ₂ := affineTerminalRingEquiv R₂ U₂ eU₂
  let ψ₁ := etalePushforwardRingMap j₁
  let ψ₂ := etalePushforwardRingMap j₂
  letI := etalePushforwardRingMap_isRightAdjoint j₁
  letI := etalePushforwardRingMap_isRightAdjoint j₂
  let TU1 := schemeEtaleObj U₁ (𝟙 U₁)
  let TU2 := schemeEtaleObj U₂ (𝟙 U₂)
  let TV1 := schemeEtaleObj V₁ (𝟙 V₁)
  let TV2 := schemeEtaleObj V₂ (𝟙 V₂)
  let f₁ := Morph j₁
  let f₂ := Morph j₂
  let gA := Morph a
  let hB := Morph b
  haveI : IsClosedImmersion j₁ := hj₁.1
  haveI : IsClosedImmersion j₂ := hj₂.1
  have hbase₁ : Function.Surjective j₁.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker j₁ ⟨2, hj₁.2⟩).surj
  have hbase₂ : Function.Surjective j₂.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker j₂ ⟨2, hj₂.2⟩).surj
  let p₁ := Classical.choice (thickening_pullbackSections_identity j₁ hbase₁).1
  let p₂ := Classical.choice (thickening_pullbackSections_identity j₂ hbase₂).1
  obtain ⟨p_b⟩ := exists_terminalEtalePoint_of_schemeMap b
  let hsurj₁ := (squareZeroEtaleQuotient j₁ hj₁).1
  let hsq₁ := (squareZeroEtaleQuotient j₁ hj₁).2
  let hsurj₂ := (squareZeroEtaleQuotient j₂ hj₂).1
  let hsq₂ := (squareZeroEtaleQuotient j₂ hj₂).2
  let m₁ := (cotangentSquareZeroKernel_existsUnique (Morph j₁).structureMap
    hsurj₁ hsq₁).exists.choose
  let m₂ := (cotangentSquareZeroKernel_existsUnique (Morph j₂).structureMap
    hsurj₂ hsq₂).exists.choose
  let k₁ : RingHom.ker j₁.appTop.hom := ⟨b.appTop k₂.1, appTop_ker_map w k₂⟩
  let unit₁ (k : RingHom.ker j₁.appTop.hom) :=
    (associatedSheafAdjunction (structureSheaf (schemeStack U₁).toSchPseudofunctor)
      (schemeEtaleObjIdentityIsTerminal U₁)).unit.app
        ((ModuleCat.restrictScalars.{u + 1} φ₁.symm.toRingHom).obj
          ((ModuleCat.uliftFunctor.{u + 1, u} R₁).obj M₁)) (ULift.up k)
  let unit₂ (k : RingHom.ker j₂.appTop.hom) :=
    (associatedSheafAdjunction (structureSheaf (schemeStack U₂).toSchPseudofunctor)
      (schemeEtaleObjIdentityIsTerminal U₂)).unit.app
        ((ModuleCat.restrictScalars.{u + 1} φ₂.symm.toRingHom).obj
          ((ModuleCat.uliftFunctor.{u + 1, u} R₂).obj M₂)) (ULift.up k)
  let y₂ : (etaleAssociatedModuleFunctor.{u, u} R₂ U₂ eU₂).obj M₂ |>.val.obj (op TU2) :=
    (θ₂.hom.app M₂).val.app (op TU2) (unit₂ k₂)
  let x₂ : (comparisonIdeal j₂).val.obj (op TU2) :=
    e₂.inv.val.app (op TU2) y₂
  let x₁ : (comparisonIdeal j₁).val.obj (op TU1) :=
    (squareZeroEtaleCoefficientMap hj₂ hj₁ w).val.app (op TU1)
      (modulePullbackPointValue (Morph a) (comparisonIdeal j₂) pₐ x₂)
  have hm₂x₂ : m₂.val.app (op TU2) x₂ =
      cotangentPulledBackRingSections (Morph j₂).geometric (A := Struct V₂) (𝟙 _) p₂
        (schemeEtaleRingEquiv V₂ (𝟙 V₂) k₂.1) :=
    terminalIdeal_directValue R₂ U₂ V₂ eU₂ j₂ hj₂ hf₂ hf2₂ θ₂ e₂ he₂ p₂ k₂
  have hcoef : m₁.val.app (op TU1) x₁ =
      cotangentPulledBackRingSections (Morph a).geometric
        (RingedToposMorphism.squareBaseRingMap (Morph j₂) (Morph j₁) (Morph b) (Morph a)
          (squareZeroSchemeEtaleSquare_exists w).choose).1 pₐ
        (m₂.val.app (op TU2) x₂) := by
    have h := squareZeroEtaleCoefficientMap_sections
      (T := U₂) (T' := V₂) (U := U₁) (U' := V₁)
      (i := j₂) (j := j₁) hj₂ hj₁ (a := a) (b := b) w TU2 TU1 pₐ x₂
    simpa only [m₁, m₂] using h
  have hsquare := squareBaseRingMap_pulledBackRingSections_terminal w p₂ pₐ p_b p₁
    (schemeEtaleRingEquiv V₂ (𝟙 V₂) k₂.1)
  have hinner : cotangentPulledBackRingSections hB.geometric hB.structureMap p_b
      (schemeEtaleRingEquiv V₂ (𝟙 V₂) k₂.1) =
      schemeEtaleRingEquiv V₁ (𝟙 V₁) (b.appTop k₂.1) := by
    rw [(ringedInverseImage_sections_locally_pulledBack hB.geometric (Struct V₂)).2]
    exact pulledBackRingSections_structureMap_terminal b p_b k₂.1
  have hm₁x₁ : m₁.val.app (op TU1) x₁ =
      cotangentPulledBackRingSections f₁.geometric (A := Struct V₁) (𝟙 _) p₁
        (schemeEtaleRingEquiv V₁ (𝟙 V₁) k₁.1) := by
    have h1 := hcoef
    rw [hm₂x₂] at h1
    have h2 := hsquare
    rw [hinner] at h2
    exact h1.trans (h2.trans rfl)
  exact terminalIdeal_homValue R₁ U₁ V₁ eU₁ j₁ hj₁ hf₁ hf2₁ θ₁ e₁ he₁ p₁ k₁ x₁ hm₁x₁


end HodgeAtoms.Stack
