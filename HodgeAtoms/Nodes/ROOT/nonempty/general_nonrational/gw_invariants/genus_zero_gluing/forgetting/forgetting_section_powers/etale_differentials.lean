module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_values
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_local
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pullback of relative Kähler differentials along a representable étale morphism of
Deligne–Mumford stacks over a common Deligne–Mumford base `X`: for `p : Y → X`, `p' : Y' → X`,
representable étale `j : Y' → Y`, and a 2-isomorphism `j ≫ p ≅ p' ≫ id_X`, the canonical
comparison map `j^* Ω_{Y/X} ⟶ Ω_{Y'/X}` is an isomorphism. -/
theorem dmRelativeDifferential_etale {X Y Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X)
    (j : StackInGroupoids.Hom Y' Y)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y'.toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (j.vcomp p) (p'.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))) :
    ∃ d, HodgeAtoms.DmRelativeDifferentialOnSections hX hY hX hY' p p' j d ∧ IsIso d := by
  let r := inducedEtaleRingedToposMorphism j hY hY'
  let q := inducedEtaleRingedToposMorphism p hX hY
  let q' := inducedEtaleRingedToposMorphism p' hX hY'
  let Ω := sheafDifferentialPair q.structureMap
  let Ω' := sheafDifferentialPair q'.structureMap
  let M := (dmModulePullback j hY hY').obj Ω.1
  let JY := etaleTopology Y.toSchPseudofunctor
  let JY' := etaleTopology Y'.toSchPseudofunctor
  let JX := etaleTopology X.toSchPseudofunctor
  let OY := structureSheafCommRing Y.toSchPseudofunctor
  let OY' := structureSheafCommRing Y'.toSchPseudofunctor
  let OX := structureSheafCommRing X.toSchPseudofunctor
  -- Forward comparison map from `dmRelativeDifferentialOnSquare`.
  obtain ⟨fwd, hfwd, -⟩ :=
    HodgeAtoms.dmRelativeDifferentialOnSquare hX hY hX hY' p p' j
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) cell
  have hfwd' : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
      (b : OY.obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose JY' (forget AddCommGrpCat.{u + 1})).obj Ω'.1)
        r.geometric a
        (((dmModulePullbackAdj j hY hY').homEquiv Ω.1 Ω'.1 fwd).val.app (op V) (Ω.2.d b)) =
      Ω'.2.d (cotangentPulledBackRingSections r.geometric r.structureMap a b) :=
    (HodgeAtoms.dmRelativeDifferentialOnSections_iff hX hY hX hY' p p' j fwd).1 hfwd
  -- Adjoint evaluation identity, polymorphic in the target sheaf of modules.
  have hEvalAdj : ∀ {N : SheafOfModules.{u + 1} (ringCatSheaf OY')}
      (φ : M ⟶ N)
      (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
      (b : OY.obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose JY' (forget AddCommGrpCat.{u + 1})).obj N)
        r.geometric a
        (((dmModulePullbackAdj j hY hY').homEquiv Ω.1 N φ).val.app (op V) (Ω.2.d b)) =
      φ.val.app (op U) (dmPulledDifferential hX hY hY' p j V U a b) := by
    intro N φ V U a b
    have hψ : (((dmModulePullbackAdj j hY hY').homEquiv Ω.1 N φ).val.app (op V) (Ω.2.d b)) =
        ((r.geometric.R.map
          ((SheafOfModules.toSheaf _ ⋙
            sheafCompose JY' (forget AddCommGrpCat.{u + 1})).map φ)).hom.app (op V)
          (((dmModulePullbackAdj j hY hY').unit.app Ω.1).val.app (op V) (Ω.2.d b))) := by
      rw [CategoryTheory.Adjunction.homEquiv_apply]
      rfl
    rw [hψ, dmPulledDifferential_def]
    exact evaluateDirectImageSection_map _ _ a _
  -- Push an étale chart of `Y'` forward to an étale chart of `Y` via `j`.
  let pushObj (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨U.V, U.v.vcomp j, compositionRepresentableEtale U.v j U.isEtale hj⟩
  -- Canonical section pair for `pushObj U` over `U`, with underlying space map `𝟙 U.V`.
  let canonSP (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :
      ((sectionPairFunctor j hY hY').obj (pushObj U)).obj.obj (op U) :=
    ⟨𝟙 U.V, (𝟙 (pushObj U) : pushObj U ⟶ pushObj U).iso.symm⟩
  -- Natural isomorphism identifying `r.geometric.L (sh (yoneda V))` with `sectionPairFunctor j V`.
  obtain ⟨ι, hι, -⟩ := exists_sheafifiedRepresentableIso_inducedEtale j hY hY'
  let canonA (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :
      (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj (pushObj U)))).obj.obj (op U) :=
    (ι.inv.app (pushObj U)).hom.app (op U) (canonSP U)
  -- Every section pair `sp` over `U` at `V` is the image of `canonSP U` under a site arrow
  -- `pushObj U ⟶ V`.
  have hPost : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (sp : ((sectionPairFunctor j hY hY').obj V).obj.obj (op U)),
      ∃ h : pushObj U ⟶ V,
        ((sectionPairFunctor j hY hY').map h).hom.app (op U) (canonSP U) = sp := by
    intro V U sp
    let h : pushObj U ⟶ V := ⟨sp.1, sp.2.symm⟩
    refine ⟨h, ?_⟩
    have hφ : (𝟙 U.V : U.V ⟶ U.V) ≫ sp.1 = sp.1 := Category.id_comp sp.1
    have iso_heq :
        ∀ {φ₁ φ₂ : U.V ⟶ V.V} (hEq : φ₁ = φ₂)
          (e₁ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ₁.hom) V.v)
            (Pseudofunctor.StrongTrans.vcomp U.v j))
          (e₂ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ₂.hom) V.v)
            (Pseudofunctor.StrongTrans.vcomp U.v j)),
          (∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
            (e₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≍
            (e₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) →
          e₁ ≍ e₂ := by
      rintro φ₁ φ₂ rfl e₁ e₂ hcomp
      refine heq_of_eq ?_
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext x
      rcases x with ⟨⟨x⟩⟩
      exact eq_of_heq (hcomp T.as x)
    refine Sigma.ext hφ (iso_heq hφ _ _ fun T x => ?_)
    have hid_α : ((𝟙 (pushObj U) : pushObj U ⟶ pushObj U).α T x).inv = 𝟙 _ := by
      have h1 : (𝟙 (pushObj U) : pushObj U ⟶ pushObj U).α T x = Iso.refl _ := by
        apply Iso.ext
        change (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp
            (𝟙 (pushObj U) : pushObj U ⟶ pushObj U).iso ⟨T⟩)).hom.app
            (ULift.up (Discrete.mk x)) = 𝟙 _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      rw [h1]
      rfl
    have hsp_α : (h.α T x).inv =
        (sp.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h.iso ⟨T⟩)).inv.app
        (ULift.up (Discrete.mk x)) = _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    have hcanon_hom : ((canonSP U).2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        𝟙 _ := by
      have h1 : ((𝟙 (pushObj U) : pushObj U ⟶ pushObj U).α T x).inv =
          (((𝟙 (pushObj U) : pushObj U ⟶ pushObj U).iso.inv.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk x))) := by
        change (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp
            (𝟙 (pushObj U) : pushObj U ⟶ pushObj U).iso ⟨T⟩)).inv.app
            (ULift.up (Discrete.mk x)) = _
        rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      exact h1.symm.trans hid_α
    refine heq_of_eq ?_
    change (h.α T x).inv ≫
        ((canonSP U).2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (sp.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
    exact (congrArg₂ (· ≫ ·) hsp_α hcanon_hom).trans (Category.comp_id _)
  -- Every point `a` of `r.geometric.L (sh (yoneda V))` over `U` is the image of `canonA U` under
  -- some site morphism `h : pushObj U ⟶ V`.
  have hPointFactor : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)),
      ∃ h : pushObj U ⟶ V,
        (r.geometric.L.map ((presheafToSheaf JY (Type (u + 1))).map
          (yoneda.map h))).hom.app (op U) (canonA U) = a := by
    intro V U a
    let sp : ((sectionPairFunctor j hY hY').obj V).obj.obj (op U) :=
      (ι.hom.app V).hom.app (op U) a
    have hsp : (ι.inv.app V).hom.app (op U) sp = a :=
      congrArg (fun m : (yoneda ⋙ presheafToSheaf JY (Type (u + 1)) ⋙
          (inducedEtaleGeometricMorphism j hY hY').L).obj V ⟶
            (yoneda ⋙ presheafToSheaf JY (Type (u + 1)) ⋙
              (inducedEtaleGeometricMorphism j hY hY').L).obj V => m.hom.app (op U) a)
        (ι.hom_inv_id_app V)
    obtain ⟨h, hh⟩ := hPost V U sp
    refine ⟨h, ?_⟩
    have hnat := congrArg (fun m => m.hom.app (op U) (canonSP U)) (ι.inv.naturality h)
    -- `ι.inv.naturality h`: `(sectionPairFunctor.map h) ≫ ι.inv.app V = ι.inv.app (pushObj U) ≫ L(sh(yoneda.map h))`
    refine hnat.symm.trans ?_
    change (ι.inv.app V).hom.app (op U)
      (((sectionPairFunctor j hY hY').map h).hom.app (op U) (canonSP U)) = a
    rw [hh, hsp]
  -- Ring equivalences `globalFunctions U.V.obj ≃+* O_S(U)` via sheafification of the structure presheaf.
  let ringEquivOf : ∀ (S : StackInGroupoids.{u}) (Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor),
      globalFunctions Z.V.obj ≃+* (structureSheafCommRing S.toSchPseudofunctor).obj.obj (op Z) :=
    fun S Z =>
      have := isIso_toSheafify_structurePresheaf S
      (asIso ((toSheafify (etaleTopology S.toSchPseudofunctor)
        (structurePresheaf S.toSchPseudofunctor)).app (op Z))).commRingCatIsoToRingEquiv
  let ringIso (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :
      OY.obj.obj (op (pushObj U)) ≃+* OY'.obj.obj (op U) :=
    (ringEquivOf Y (pushObj U)).symm.trans (ringEquivOf Y' U)
  -- Pulling back along `canonA U` agrees with `ringIso U`.
  have hCanonPull : ∀ (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (b : OY.obj.obj (op (pushObj U))),
      cotangentPulledBackRingSections r.geometric r.structureMap (canonA U) b = ringIso U b := by
    intro U b
    let s : globalFunctions U.V.obj := (ringEquivOf Y (pushObj U)).symm b
    have hb : ringEquivOf Y (pushObj U) s = b := (ringEquivOf Y (pushObj U)).apply_symm_apply b
    rw [← hb]
    have heval : cotangentPulledBackRingSections r.geometric r.structureMap (canonA U)
          (((toSheafify JY (structurePresheaf Y.toSchPseudofunctor)).app (op (pushObj U))).hom s) =
        ((toSheafify JY' (structurePresheaf Y'.toSchPseudofunctor)).app (op U)).hom
          (globalFunctionsMap (canonSP U).1.hom s) := by
      refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
      have hu := HodgeAtoms.Stack.EtaleDiffLF.inducedEtale_unit_comp_structureMap_public j hY hY'
      rw [Adjunction.homEquiv_unit]
      erw [hu, structureSheafRingMap_toSheafify_app]
      exact (hι (pushObj U) (sectionwiseValue j hY hY' (pushObj U) s) U (canonSP U)).trans
        (sectionwiseValue_hom_app_apply j hY hY' (pushObj U) s (op U) (canonSP U))
    change cotangentPulledBackRingSections r.geometric r.structureMap (canonA U)
        (((toSheafify JY (structurePresheaf Y.toSchPseudofunctor)).app (op (pushObj U))).hom s) =
      ((toSheafify JY' (structurePresheaf Y'.toSchPseudofunctor)).app (op U)).hom
        ((ringEquivOf Y (pushObj U)).symm (ringEquivOf Y (pushObj U) s))
    rw [heval, (ringEquivOf Y (pushObj U)).symm_apply_apply]
    have hid : globalFunctionsMap (canonSP U).1.hom s = s :=
      globalFunctionsMap_id_apply s
    rw [hid]
  -- Define the derivation `D` of `O_{Y'}` into `M = j^* Ω_{Y/X}` relative to `p'`.
  let dFun (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (s : OY'.obj.obj (op U)) :
      M.val.obj (op U) :=
    dmPulledDifferential hX hY hY' p j (pushObj U) U (canonA U) ((ringIso U).symm s)
  have hd_add : ∀ (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (s t : OY'.obj.obj (op U)),
      dFun U (s + t) = dFun U s + dFun U t := by
    intro U s t
    change dmPulledDifferential hX hY hY' p j (pushObj U) U (canonA U) ((ringIso U).symm (s + t)) = _
    rw [map_add (ringIso U).symm]
    exact dmPulledDifferential_add hX hY hY' p j (pushObj U) U (canonA U) _ _
  have hd_mul : ∀ (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (s t : OY'.obj.obj (op U)),
      dFun U (s * t) = s • dFun U t + t • dFun U s := by
    intro U s t
    change dmPulledDifferential hX hY hY' p j (pushObj U) U (canonA U) ((ringIso U).symm (s * t)) = _
    rw [map_mul (ringIso U).symm,
      dmPulledDifferential_mul hX hY hY' p j (pushObj U) U (canonA U)]
    have hs : cotangentPulledBackRingSections r.geometric r.structureMap (canonA U)
        ((ringIso U).symm s) = s :=
      (hCanonPull U _).trans ((ringIso U).apply_symm_apply s)
    have ht : cotangentPulledBackRingSections r.geometric r.structureMap (canonA U)
        ((ringIso U).symm t) = t :=
      (hCanonPull U _).trans ((ringIso U).apply_symm_apply t)
    change (show (ringCatSheaf OY').obj.obj (op U) from
        cotangentPulledBackRingSections r.geometric r.structureMap (canonA U) ((ringIso U).symm s)) •
        dFun U t +
      (show (ringCatSheaf OY').obj.obj (op U) from
        cotangentPulledBackRingSections r.geometric r.structureMap (canonA U) ((ringIso U).symm t)) •
        dFun U s = _
    rw [hs, ht]
  have hd_map : ∀ {U U' : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (k : U' ⟶ U)
      (s : OY'.obj.obj (op U)),
      dFun U' (OY'.obj.map k.op s) = M.val.map k.op (dFun U s) := by
    intro U U' k s
    let b := (ringIso U).symm s
    have hs : cotangentPulledBackRingSections r.geometric r.structureMap (canonA U) b = s :=
      (hCanonPull U b).trans ((ringIso U).apply_symm_apply s)
    obtain ⟨h, hh⟩ := hPointFactor (pushObj U) U'
      ((r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj (pushObj U)))).obj.map k.op (canonA U))
    have hring : OY'.obj.map k.op s = ringIso U' (OY.obj.map h.op b) := by
      rw [← hs]
      refine (dmPulledRing_restrict r.geometric r.structureMap k (canonA U) b).trans ?_
      rw [← hh]
      exact (dmPulledRing_map r.geometric r.structureMap h (canonA U') b).trans (hCanonPull U' _)
    have hdiff : M.val.map k.op (dFun U s) =
        dmPulledDifferential hX hY hY' p j (pushObj U') U' (canonA U') (OY.obj.map h.op b) := by
      change M.val.map k.op (dmPulledDifferential hX hY hY' p j (pushObj U) U (canonA U) b) = _
      rw [dmPulledDifferential_restrict, ← hh, dmPulledDifferential_map]
    rw [hdiff]
    change dmPulledDifferential hX hY hY' p j (pushObj U') U' (canonA U')
      ((ringIso U').symm (OY'.obj.map k.op s)) = _
    rw [hring, (ringIso U').symm_apply_apply]
  have hd_pulled : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
      (b : OY.obj.obj (op V)),
      dFun U (cotangentPulledBackRingSections r.geometric r.structureMap a b) =
        dmPulledDifferential hX hY hY' p j V U a b := by
    intro V U a b
    obtain ⟨h, hh⟩ := hPointFactor V U a
    have hring : cotangentPulledBackRingSections r.geometric r.structureMap a b =
        ringIso U (OY.obj.map h.op b) := by
      rw [← hh]
      exact (dmPulledRing_map r.geometric r.structureMap h (canonA U) b).trans (hCanonPull U _)
    change dmPulledDifferential hX hY hY' p j (pushObj U) U (canonA U)
      ((ringIso U).symm (cotangentPulledBackRingSections r.geometric r.structureMap a b)) = _
    rw [hring, (ringIso U).symm_apply_apply, ← hh, dmPulledDifferential_map]
  have hd_app : ∀ (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (x : ((Sheaf.ringedInverseImage q'.geometric).obj OX).obj.obj (op U)),
      dFun U (q'.structureMap.hom.app (op U) x) = 0 := by
    intro U x
    obtain ⟨S, hS, hloc⟩ := (ringedInverseImage_sections_locally_pulledBack q'.geometric OX).1 U x
    have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget JY' _ (forget AddCommGrpCat.{u + 1})).1 M.isSheaf)
        S hS).isSeparatedFor
    refine hsep.ext fun U' m hm => ?_
    obtain ⟨V₂, pt, y, hy⟩ := hloc m hm
    change M.val.map m.op (dFun U (q'.structureMap.hom.app (op U) x)) = M.val.map m.op 0
    rw [map_zero, ← hd_map m]
    have hnat : OY'.obj.map m.op (q'.structureMap.hom.app (op U) x) =
        q'.structureMap.hom.app (op U')
          (((Sheaf.ringedInverseImage q'.geometric).obj OX).obj.map m.op x) :=
      (NatTrans.naturality_apply q'.structureMap.hom m.op x).symm
    rw [hnat, ← hy, ← (ringedInverseImage_sections_locally_pulledBack q'.geometric OX).2]
    obtain ⟨sq, hsq⟩ := dmPulledRing_sectionPair p' hX hY' V₂ U' pt
    let s₀ : globalFunctions V₂.V.obj := (ringEquivOf X V₂).symm y
    have hy₀ : ((toSheafify JX (structurePresheaf X.toSchPseudofunctor)).app (op V₂)).hom s₀ = y :=
      (ringEquivOf X V₂).apply_symm_apply y
    rw [← hy₀, hsq s₀]
    let u' : (ofAlgSpace U'.V).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor := U'.v
    let jj : Y'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := j
    let pp : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := p
    let pp' : Y'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := p'
    let hcell : jj ≫ pp ≅ pp' ≫ 𝟙 X.toSchPseudofunctor := cell
    let spIso : ofPresheafHom sq.1.hom ≫
        (V₂.v : (ofAlgSpace V₂.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        (u' ≫ jj) ≫ pp :=
      (sq.2 : ofPresheafHom sq.1.hom ≫
          (V₂.v : (ofAlgSpace V₂.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ u' ≫ pp') ≪≫
        Bicategory.whiskerLeftIso u' (Bicategory.rightUnitor pp').symm ≪≫
        Bicategory.whiskerLeftIso u' hcell.symm ≪≫
        (Bicategory.associator u' jj pp).symm
    let sp : ((sectionPairFunctor p hX hY).obj V₂).obj.obj (op (pushObj U')) :=
      ⟨sq.1, spIso⟩
    have hsymm : (ringIso U').symm
        (((toSheafify JY' (structurePresheaf Y'.toSchPseudofunctor)).app (op U')).hom
          (globalFunctionsMap sq.1.hom s₀)) =
        ((toSheafify JY (structurePresheaf Y.toSchPseudofunctor)).app (op (pushObj U'))).hom
          (globalFunctionsMap sp.1.hom s₀) := by
      change (ringEquivOf Y (pushObj U')) ((ringEquivOf Y' U').symm
        ((ringEquivOf Y' U') (globalFunctionsMap sq.1.hom s₀))) = _
      rw [(ringEquivOf Y' U').symm_apply_apply]
      rfl
    change dmPulledDifferential hX hY hY' p j (pushObj U') U' (canonA U')
      ((ringIso U').symm
        (((toSheafify JY' (structurePresheaf Y'.toSchPseudofunctor)).app (op U')).hom
          (globalFunctionsMap sq.1.hom s₀))) = 0
    rw [hsymm]
    exact dmPulledDifferential_vanish hX hY hY' p j V₂ (pushObj U') U' (canonA U') sp s₀
  let D : PresheafOfModulesOfCommRing.Derivation' M.val q'.structureMap.hom :=
    { d := fun {W} => AddMonoidHom.mk' (dFun W.unop) (hd_add W.unop)
      d_mul := fun {W} s t => hd_mul W.unop s t
      d_map := fun {W W'} m s => hd_map m.unop s
      d_app := fun {W} x => hd_app W.unop x }
  -- Universal property of `Ω' = Ω_{Y'/X}` produces the inverse morphism `rev : Ω' ⟶ M`.
  obtain ⟨rev, hpostD⟩ := (sheafDifferentialPair_universal q'.structureMap M).2 D
  have hrev : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : (r.geometric.L.obj ((presheafToSheaf JY (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
      (b : OY.obj.obj (op V)),
      rev.val.app (op U) (Ω'.2.d (cotangentPulledBackRingSections r.geometric r.structureMap a b)) =
        dmPulledDifferential hX hY hY' p j V U a b := by
    intro V U a b
    rw [← hd_pulled V U a b]
    change rev.val.app (op U) (Ω'.2.d _) = D.d _
    rw [← hpostD]
    exact (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ _).symm
  -- Check `rev ≫ fwd = 𝟙 Ω'`.
  have comp1 : rev ≫ fwd = 𝟙 Ω'.1 := by
    apply (sheafDifferentialPair_universal q'.structureMap Ω'.1).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext W
    apply AddMonoidHom.ext
    intro s
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    let U := W.unop
    let b := (ringIso U).symm s
    have hs : cotangentPulledBackRingSections r.geometric r.structureMap (canonA U) b = s :=
      (hCanonPull U b).trans ((ringIso U).apply_symm_apply s)
    change fwd.val.app (op U) (rev.val.app (op U) (Ω'.2.d s)) =
      (𝟙 Ω'.1 : Ω'.1 ⟶ Ω'.1).val.app (op U) (Ω'.2.d s)
    rw [← hs, hrev (pushObj U) U (canonA U) b, ← hEvalAdj fwd (pushObj U) U (canonA U) b,
      hfwd' (pushObj U) U (canonA U) b]
    rfl
  -- Check `fwd ≫ rev = 𝟙 M`.
  have comp2 : fwd ≫ rev = 𝟙 M := by
    apply ((dmModulePullbackAdj j hY hY').homEquiv Ω.1 M).injective
    have hadj : (dmModulePullbackAdj j hY hY').homEquiv Ω.1 M (𝟙 M) =
        (dmModulePullbackAdj j hY hY').unit.app Ω.1 := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [hadj]
    apply (sheafDifferentialPair_universal q.structureMap _).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext W
    apply AddMonoidHom.ext
    intro b
    refine evaluateDirectImageSection_ext r.geometric
      (F := (SheafOfModules.toSheaf _ ⋙
        sheafCompose JY' (forget AddCommGrpCat.{u + 1})).obj M)
      (V := W.unop) ?_
    intro U a
    show evaluateDirectImageSection _ a _ = evaluateDirectImageSection _ a _
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    rw [hEvalAdj (fwd ≫ rev) W.unop U a b]
    have e2 : fwd.val.app (op U) (dmPulledDifferential hX hY hY' p j W.unop U a b) =
        Ω'.2.d (cotangentPulledBackRingSections r.geometric r.structureMap a b) := by
      rw [← hEvalAdj fwd W.unop U a b]
      exact hfwd' W.unop U a b
    change rev.val.app (op U) (fwd.val.app (op U) _) = _
    rw [e2, hrev W.unop U a b, dmPulledDifferential_def]
  exact ⟨fwd, hfwd, ⟨⟨rev, comp2, comp1⟩⟩⟩

/-- Pulling back relative Kähler differentials along a morphism `s : X ⟶ Y'` factoring through
a representable étale morphism `j : Y' ⟶ Y` over `X` (with `s ≫ j ≅ sY`) gives an isomorphism
`s^* Ω_{Y'/X} ≅ sY^* Ω_{Y/X}`. -/
theorem markedCotangentIsoOfEtale {X Y Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X)
    (j : StackInGroupoids.Hom Y' Y)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y'.toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (j.vcomp p) (p'.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)))
    (s : StackInGroupoids.Hom X Y') (sY : StackInGroupoids.Hom X Y)
    (es : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (s.vcomp j) sY) :
    Nonempty (dmModulePullbackObj hY' hX s
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX hY').structureMap).1 ≅
      dmModulePullbackObj hY hX sY
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1) := by
  obtain ⟨d, -, hdIso⟩ := dmRelativeDifferential_etale hX hY hY' p p' j hj cell
  have eΩ := asIso d
  rw [dmModulePullback_def] at eΩ
  have stepA : dmModulePullbackObj hY' hX s
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX hY').structureMap).1 ≅
      dmModulePullbackObj hY' hX s
        (dmModulePullbackObj hY hY' j
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1) := by
    have h := (dmModulePullback s hY' hX).mapIso eΩ.symm
    rwa [dmModulePullback_def] at h
  exact ⟨stepA.trans ((dmModulePullbackCompIso hY hY' hX j s
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).symm.trans
    (dmModulePullbackTwoIso hY hX es
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))⟩

end HodgeAtoms.Stack
