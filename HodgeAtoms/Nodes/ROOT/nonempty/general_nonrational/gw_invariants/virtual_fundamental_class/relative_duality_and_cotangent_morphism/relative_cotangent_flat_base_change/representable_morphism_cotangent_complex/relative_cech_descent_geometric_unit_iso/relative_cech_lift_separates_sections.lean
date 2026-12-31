module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.sectionPair_reflects_covering_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_limits
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_preservesFiniteLimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import Mathlib.CategoryTheory.Limits.Presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialPullbackChartRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u


/-- Pullback to the smooth Čech nerve detects equality of small étale sections. -/
@[blueprint "relative_cech_lift_separates_sections"]
theorem relativeCechLiftSeparatesSections
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    let L := (relativeCotangentAugmentation hS f hf a hX).geometric.L
    let Y := yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
    ∀ V, Function.Injective (fun t : Y.obj V ⟶ F => L.map t) := by
  intro L Y V t t' hLt
  let J := etaleTopology X.toSchPseudofunctor
  let Dd := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology Dd
  let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
  let ε := (relativeCotangentAugmentation hS f hf a hX).geometric
  let : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  let : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  let : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let hlim := relativeCechEtalePullbackFunctor_preservesLimits hS f hf a hX
  let : PreservesLimitsOfShape (Discrete WalkingPair) uFunc := hlim.1
  let : PreservesLimitsOfShape WalkingCospan uFunc := hlim.2
  have h_sieve : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ J c → Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => uFunc.map i.2.1) :=
    (relativeCechEtalePullbackFunctor_covering hS f hf a hX).1
  let L0 : ((AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)) ⥤
      Sheaf K (Type (u + 1)) := uliftYoneda.{u + 1, u + 1, u + 1}.leftKanExtension uFunc
  let uyNat : yoneda ⋙ L0 ≅ uFunc :=
    (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1}
      (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).symm L0) ≪≫
      Presheaf.isExtensionAlongULiftYoneda.{u + 1} uFunc
  have hLmapψ : ∀ {P Q : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤
        Type (u + 1)} (ψ : P ⟶ Q),
      IsIso (L.map ((presheafToSheaf J (Type (u + 1))).map ψ)) ↔ IsIso (L0.map ψ) := by
    intro P Q ψ
    let G1 : ((AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)) ⥤
        Sheaf K (Type (u + 1)) :=
      presheafToSheaf J (Type (u + 1)) ⋙ L
    obtain ⟨eNat⟩ := relativeCechLiftIdentification_natIso hS f hf a hX
    let eUG : uliftYoneda.{u + 1, u + 1, u + 1} ⋙ G1 ≅ uFunc :=
      (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1}
        (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) G1) ≪≫ eNat.symm
    haveI : PreservesColimitsOfSize.{u + 1, u + 1} L :=
      ε.adj.leftAdjoint_preservesColimits
    haveI : PreservesColimitsOfSize.{u + 1, u + 1} G1 := inferInstance
    let isoG : G1 ≅ L0 :=
      Presheaf.uniqueExtensionAlongULiftYoneda.{u + 1, u + 1, u + 1, u + 1, u + 2} G1 eUG
    have hnat := isoG.hom.naturality ψ
    constructor
    · intro h
      haveI : IsIso (G1.map ψ) := h
      haveI : IsIso (isoG.hom.app P ≫ L0.map ψ) := by
        rw [← hnat]
        infer_instance
      exact IsIso.of_isIso_comp_left (isoG.hom.app P) _
    · intro h
      haveI : IsIso (L0.map ψ) := h
      haveI : IsIso (G1.map ψ ≫ isoG.hom.app Q) := by
        rw [hnat]
        infer_instance
      exact IsIso.of_isIso_comp_right (G1.map ψ) (isoG.hom.app Q)
  haveI : PreservesFiniteLimits L := ε.preservesFiniteLimits
  have hLι : IsIso (L.map (equalizer.ι t t')) := by
    haveI : IsIso (equalizer.ι (L.map t) (L.map t')) := equalizer.ι_of_eq hLt
    have h := PreservesEqualizer.iso_inv_ι L t t'
    haveI : IsIso ((PreservesEqualizer.iso L t t').inv ≫ L.map (equalizer.ι t t')) :=
      h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (PreservesEqualizer.iso L t t').inv _
  let φ0 : ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)) ⟶
      (sheafToPresheaf J (Type (u + 1))).obj F := (sheafToPresheaf J (Type (u + 1))).map t
  let ψ0 : ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)) ⟶
      (sheafToPresheaf J (Type (u + 1))).obj F := (sheafToPresheaf J (Type (u + 1))).map t'
  let x0 : ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).obj (op V) :=
    ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
  let S' : Sieve V := Presheaf.equalizerSieve
    (F := (sheafToPresheaf J (Type (u + 1))).obj F) (X := Opposite.op V)
    (φ0.app (Opposite.op V) x0) (ψ0.app (Opposite.op V) x0)
  have hE1 : Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ V // S'.arrows a }) => uFunc.map i.2.1) := by
    let ξ0 : yoneda.obj V ⟶ (sheafToPresheaf J (Type (u + 1))).obj (Y.obj V) :=
      yonedaEquiv.symm x0
    let P0 := pullback (equalizer.ι φ0 ψ0) ξ0
    have hσ : ∀ (d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (a : d ⟶ V), S'.arrows a →
        ∃ σd : yoneda.obj d ⟶ P0,
          σd ≫ pullback.snd (equalizer.ι φ0 ψ0) ξ0 = yoneda.map a ∧
          (σd ≫ pullback.fst (equalizer.ι φ0 ψ0) ξ0) ≫ equalizer.ι φ0 ψ0 =
            yonedaEquiv.symm (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) := by
      intro d a ha
      have hnatf : φ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) =
          ((sheafToPresheaf J (Type (u + 1))).obj F).map a.op
            (φ0.app (Opposite.op V) x0) := by
        have h := ConcreteCategory.congr_hom (φ0.naturality a.op) x0
        simpa using h
      have hnatg : ψ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) =
          ((sheafToPresheaf J (Type (u + 1))).obj F).map a.op
            (ψ0.app (Opposite.op V) x0) := by
        have h := ConcreteCategory.congr_hom (ψ0.naturality a.op) x0
        simpa using h
      have ha' : φ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) =
          ψ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) := by
        rw [hnatf, hnatg]
        exact ha
      have hmaps : yonedaEquiv.symm
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) ≫ φ0 =
          yonedaEquiv.symm
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) ≫ ψ0 := by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, ha']
      refine ⟨pullback.lift
        (equalizer.lift (yonedaEquiv.symm
          (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0)) hmaps)
        (yoneda.map a) ?_, pullback.lift_snd _ _ _, ?_⟩
      · show equalizer.lift (yonedaEquiv.symm
            (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0)) hmaps ≫
            equalizer.ι φ0 ψ0 = yoneda.map a ≫ yonedaEquiv.symm x0
        rw [equalizer.lift_ι, yonedaEquiv_symm_naturality_left]
      · rw [pullback.lift_fst, equalizer.lift_ι]
    choose σf hσsnd hσfst using hσ
    have hπiso : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫
        uyNat.hom.app V) := by
      haveI : PreservesFiniteLimits (presheafToSheaf J (Type (u + 1))) :=
        HodgeAtoms.Stack.typeSheafification_preservesFiniteLimits J
      let adj0 := Presheaf.restrictedULiftYonedaAdjunction.{u + 1, u + 1, u + 1, u + 1, u + 2} (L := L0)
        (uliftYoneda.{u + 1, u + 1, u + 1}.leftKanExtensionUnit uFunc)
      let R_J : Sheaf K (Type (u + 1)) ⥤ Sheaf J (Type (u + 1)) :=
        ObjectProperty.lift (Presheaf.IsSheaf J (A := Type (u + 1)))
          (Presheaf.restrictedYoneda uFunc)
          (fun G => HodgeAtoms.hom_presheaf_is_sheaf K J uFunc h_sieve G)
      let isoR : Presheaf.restrictedULiftYoneda.{u + 1} uFunc ≅
          R_J ⋙ sheafToPresheaf J (Type (u + 1)) :=
        Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1}
          (C := Sheaf K (Type (u + 1))))
          ((Functor.whiskeringLeft
            (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ
            (Sheaf K (Type (u + 1)))ᵒᵖ (Type (u + 1))).obj uFunc.op)
      let adjHom : L0 ⊣ R_J ⋙ sheafToPresheaf J (Type (u + 1)) := adj0.ofNatIsoRight isoR
      have hunitiso : ∀ Q : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤
            Type (u + 1),
          IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app Q)) :=
        fun Q => Adjunction.isIso_map_unit_of_isLeftAdjoint_comp
          (sheafificationAdjunction J (Type (u + 1))) adjHom
      let eIso0 : (sheafToPresheaf J (Type (u + 1))).obj (equalizer t t') ≅
          equalizer φ0 ψ0 :=
        PreservesEqualizer.iso (sheafToPresheaf J (Type (u + 1))) t t'
      have heIsoι : eIso0.hom ≫ equalizer.ι φ0 ψ0 =
          (sheafToPresheaf J (Type (u + 1))).map (equalizer.ι t t') := by
        simp only [eIso0, PreservesEqualizer.iso_hom]
        exact equalizerComparison_comp_π t t' (sheafToPresheaf J (Type (u + 1)))
      have heIsoinv : eIso0.inv ≫ (sheafToPresheaf J (Type (u + 1))).map
            (equalizer.ι t t') = equalizer.ι φ0 ψ0 := by
        rw [← heIsoι, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      let εF : (presheafToSheaf J (Type (u + 1))).obj
            ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)) ≅ Y.obj V :=
        asIso ((sheafificationAdjunction J (Type (u + 1))).counit.app (Y.obj V))
      let εE : (presheafToSheaf J (Type (u + 1))).obj (equalizer φ0 ψ0) ≅
            equalizer t t' :=
        ((presheafToSheaf J (Type (u + 1))).mapIso eIso0.symm) ≪≫
          asIso ((sheafificationAdjunction J (Type (u + 1))).counit.app (equalizer t t'))
      have hεsq : εE.hom ≫ equalizer.ι t t' =
          (presheafToSheaf J (Type (u + 1))).map (equalizer.ι φ0 ψ0) ≫ εF.hom := by
        have hnat := (sheafificationAdjunction J (Type (u + 1))).counit.naturality
          (equalizer.ι t t')
        simp only [Functor.comp_map, Functor.id_map, asIso_hom] at hnat
        simp only [εE, εF, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
          Category.assoc]
        rw [← hnat, ← Category.assoc, ← (presheafToSheaf J (Type (u + 1))).map_comp, heIsoinv]
      have hLι0 : IsIso (L.map
          ((presheafToSheaf J (Type (u + 1))).map (equalizer.ι φ0 ψ0))) := by
        haveI := hLι
        have h := congrArg L.map hεsq
        simp only [Functor.map_comp] at h
        haveI : IsIso (L.map εE.hom ≫ L.map (equalizer.ι t t')) := by infer_instance
        haveI : IsIso (L.map
              ((presheafToSheaf J (Type (u + 1))).map (equalizer.ι φ0 ψ0)) ≫
            L.map εF.hom) := by
          rw [← h]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (L.map εF.hom)
      have hpba : IsPullback
          ((presheafToSheaf J (Type (u + 1))).map
            (pullback.fst (equalizer.ι φ0 ψ0) ξ0))
          ((presheafToSheaf J (Type (u + 1))).map
            (pullback.snd (equalizer.ι φ0 ψ0) ξ0))
          ((presheafToSheaf J (Type (u + 1))).map (equalizer.ι φ0 ψ0))
          ((presheafToSheaf J (Type (u + 1))).map ξ0) :=
        (IsPullback.of_hasPullback (equalizer.ι φ0 ψ0) ξ0).map _
      have hLsnd : IsIso (L.map
          ((presheafToSheaf J (Type (u + 1))).map
            (pullback.snd (equalizer.ι φ0 ψ0) ξ0))) := by
        haveI := hLι0
        haveI : IsIso (L.map
              (pullback.snd ((presheafToSheaf J (Type (u + 1))).map (equalizer.ι φ0 ψ0))
                ((presheafToSheaf J (Type (u + 1))).map ξ0))) :=
          ((IsPullback.of_hasPullback _ _).map L).isIso_snd_of_isIso
        have hcomp : L.map
              ((presheafToSheaf J (Type (u + 1))).map
                (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) =
            L.map hpba.isoPullback.hom ≫
              L.map (pullback.snd ((presheafToSheaf J (Type (u + 1))).map
                  (equalizer.ι φ0 ψ0))
                ((presheafToSheaf J (Type (u + 1))).map ξ0)) := by
          rw [← L.map_comp, hpba.isoPullback_hom_snd]
        rw [hcomp]
        infer_instance
      have hcompiso : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫
          L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj V))) := by
        have hnat := (sheafificationAdjunction J (Type (u + 1))).unit.naturality
          (pullback.snd (equalizer.ι φ0 ψ0) ξ0)
        simp only [Functor.id_map, Functor.comp_map] at hnat
        have h2 := congrArg L0.map hnat
        simp only [Functor.map_comp] at h2
        rw [h2]
        haveI : IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app P0)) :=
          hunitiso P0
        haveI : IsIso (L0.map ((sheafToPresheaf J (Type (u + 1))).map
            ((presheafToSheaf J (Type (u + 1))).map
              (pullback.snd (equalizer.ι φ0 ψ0) ξ0)))) := by
          have h1 : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) :=
            (hLmapψ _).mp hLsnd
          have hun := (sheafificationAdjunction J (Type (u + 1))).unit.naturality
            (pullback.snd (equalizer.ι φ0 ψ0) ξ0)
          simp only [Functor.id_map, Functor.comp_map] at hun
          have h2 := congrArg L0.map hun
          simp only [Functor.map_comp] at h2
          haveI := h1
          haveI : IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app
            P0)) := hunitiso P0
          haveI : IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app
            ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)))) := hunitiso _
          haveI : IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app
              P0) ≫
              L0.map ((sheafToPresheaf J (Type (u + 1))).map
                ((presheafToSheaf J (Type (u + 1))).map
                  (pullback.snd (equalizer.ι φ0 ψ0) ξ0)))) := by
            rw [← h2]
            infer_instance
          exact IsIso.of_isIso_comp_left
            (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app P0))
            (L0.map ((sheafToPresheaf J (Type (u + 1))).map
              ((presheafToSheaf J (Type (u + 1))).map
                (pullback.snd (equalizer.ι φ0 ψ0) ξ0))))
        infer_instance
      haveI := hcompiso
      haveI : IsIso (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app
          (yoneda.obj V))) := hunitiso _
      haveI : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) :=
        IsIso.of_isIso_comp_right _
          (L0.map ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj V)))
      infer_instance
    have hΦepi : Epi (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { a : d ⟶ V // S'.arrows a } =>
        uyNat.inv.app i.1 ≫
          L0.map (σf i.1 i.2.1 i.2.2)) := by
      let adj0 := Presheaf.restrictedULiftYonedaAdjunction.{u + 1, u + 1, u + 1, u + 1, u + 2} (L := L0)
        (uliftYoneda.{u + 1, u + 1, u + 1}.leftKanExtensionUnit uFunc)
      haveI : PreservesColimitsOfSize.{u + 1, u + 1} L0 :=
        adj0.leftAdjoint_preservesColimits
      let dom : (Functor.Elements P0)ᵒᵖ →
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun e => e.unop.obj.unop
      let ae : ∀ e : (Functor.Elements P0)ᵒᵖ, dom e ⟶ V :=
        fun e => (pullback.snd (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val
      have hnatφ : ∀ {d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (a : d ⟶ V),
          φ0.app (Opposite.op d)
              (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) =
            ((sheafToPresheaf J (Type (u + 1))).obj F).map a.op
              (φ0.app (Opposite.op V) x0) := by
        intro d a
        have h := ConcreteCategory.congr_hom (φ0.naturality a.op) x0
        simpa using h
      have hnatψ : ∀ {d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (a : d ⟶ V),
          ψ0.app (Opposite.op d)
              (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0) =
            ((sheafToPresheaf J (Type (u + 1))).obj F).map a.op
              (ψ0.app (Opposite.op V) x0) := by
        intro d a
        have h := ConcreteCategory.congr_hom (ψ0.naturality a.op) x0
        simpa using h
      have hξapp : ∀ {d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (a : d ⟶ V), ξ0.app (Opposite.op d) a =
          ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map a.op x0 := by
        intro d a
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (yonedaEquiv_symm_naturality_left a
              ((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)) x0)
            (Opposite.op d)) (𝟙 d)
        show (yonedaEquiv.symm x0).app (Opposite.op d) a = _
        simpa using h
      have hιapp : ∀ e : (Functor.Elements P0)ᵒᵖ,
          (equalizer.ι φ0 ψ0).app (Opposite.op (dom e))
              ((pullback.fst (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val) =
            ξ0.app (Opposite.op (dom e)) (ae e) :=
        fun e => ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := equalizer.ι φ0 ψ0) (g := ξ0))
            (Opposite.op (dom e))) e.unop.val
      have hae : ∀ e : (Functor.Elements P0)ᵒᵖ, S'.arrows (ae e) := by
        intro e
        have heq : φ0.app (Opposite.op (dom e))
              (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map (ae e).op x0) =
            ψ0.app (Opposite.op (dom e))
              (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map (ae e).op x0) := by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (equalizer.condition φ0 ψ0) (Opposite.op (dom e)))
            ((pullback.fst (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [hιapp e, hξapp (ae e)] at h
          exact h
        show ((sheafToPresheaf J (Type (u + 1))).obj F).map (ae e).op
              (φ0.app (Opposite.op V) x0) =
            ((sheafToPresheaf J (Type (u + 1))).obj F).map (ae e).op
              (ψ0.app (Opposite.op V) x0)
        rw [← hnatφ (ae e), ← hnatψ (ae e)]
        exact heq
      have hinjsnd : ∀ e : (Functor.Elements P0)ᵒᵖ,
          (Functor.Elements.yonedaCocone P0).ι.app e ≫
              pullback.snd (equalizer.ι φ0 ψ0) ξ0 = yoneda.map (ae e) := by
        intro e
        rw [Functor.Elements.yonedaCocone_ι_app, yonedaEquiv_symm_naturality_right]
        show yonedaEquiv.symm (ae e) = yoneda.map (ae e)
        apply yonedaEquiv.injective
        simp only [Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
      have hσeq : ∀ e : (Functor.Elements P0)ᵒᵖ,
          σf (dom e) (ae e) (hae e) = (Functor.Elements.yonedaCocone P0).ι.app e := by
        intro e
        apply pullback.hom_ext
        · apply (cancel_mono (equalizer.ι φ0 ψ0)).mp
          rw [hσfst (dom e) (ae e) (hae e), Category.assoc, pullback.condition,
            ← Category.assoc, hinjsnd e]
          show yonedaEquiv.symm
              (((sheafToPresheaf J (Type (u + 1))).obj (Y.obj V)).map (ae e).op x0) =
            yoneda.map (ae e) ≫ yonedaEquiv.symm x0
          rw [yonedaEquiv_symm_naturality_left]
        · rw [hσsnd (dom e) (ae e) (hae e), hinjsnd e]
      have hcol : IsColimit (L0.mapCocone (Functor.Elements.yonedaCocone P0)) :=
        isColimitOfPreserves L0 (Functor.Elements.isColimitYonedaCocone P0)
      have hΨepi : Epi (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
          uyNat.inv.app (dom e) ≫
            L0.map ((Functor.Elements.yonedaCocone P0).ι.app e)) := by
        refine ⟨?_⟩
        intro Z p q hpq
        apply hcol.hom_ext
        intro j
        rw [Functor.mapCocone_ι_app]
        apply (cancel_epi (uyNat.inv.app (dom j))).mp
        have hj := congrArg (Sigma.ι (fun e : (Functor.Elements P0)ᵒᵖ =>
            uFunc.obj (dom e)) j ≫ ·) hpq
        simp only [← Category.assoc, Sigma.ι_comp_desc] at hj
        simp only [Category.assoc] at hj
        exact hj
      have hfactΨ : (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            uyNat.inv.app (dom e) ≫
              L0.map ((Functor.Elements.yonedaCocone P0).ι.app e)) =
          (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { a : d ⟶ V // S'.arrows a } => uFunc.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { a : d ⟶ V // S'.arrows a } =>
            uyNat.inv.app i.1 ≫
              L0.map (σf i.1 i.2.1 i.2.2)) := by
        apply Sigma.hom_ext
        intro e
        simp only [← Category.assoc, Sigma.ι_comp_desc]
        rw [hσeq e]
      haveI : Epi ((Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { a : d ⟶ V // S'.arrows a } => uFunc.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { a : d ⟶ V // S'.arrows a } =>
            uyNat.inv.app i.1 ≫
              L0.map (σf i.1 i.2.1 i.2.2))) := hfactΨ.symm ▸ hΨepi
      refine ⟨?_⟩
      intro Z p q hpq
      apply (cancel_epi ((Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { a : d ⟶ V // S'.arrows a } => uFunc.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { a : d ⟶ V // S'.arrows a } =>
            uyNat.inv.app i.1 ≫
              L0.map (σf i.1 i.2.1 i.2.2)))).mp
      simp only [Category.assoc, hpq]
    have hmS : Epi (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { a : d ⟶ V // S'.arrows a } => uFunc.map i.2.1) := by
      have hfact : (Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { a : d ⟶ V // S'.arrows a } =>
          uyNat.inv.app i.1 ≫
            L0.map (σf i.1 i.2.1 i.2.2)) ≫
          (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫
            uyNat.hom.app V) =
          Sigma.desc fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { a : d ⟶ V // S'.arrows a } => uFunc.map i.2.1 := by
        apply Sigma.hom_ext
        intro i
        simp only [← Category.assoc, Sigma.ι_comp_desc]
        simp only [Category.assoc]
        rw [← Category.assoc (L0.map (σf i.1 i.2.1 i.2.2))
          (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0))
          (uyNat.hom.app V),
          ← L0.map_comp, hσsnd i.1 i.2.1 i.2.2]
        rw [show L0.map (yoneda.map i.2.1) ≫
            uyNat.hom.app V =
            uyNat.hom.app i.1 ≫
              uFunc.map i.2.1 from
          (uyNat.hom.naturality i.2.1)]
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      rw [← hfact]
      haveI := hΦepi
      haveI := hπiso
      infer_instance
    exact hmS
  have hScover : S' ∈ J V := by
    apply sectionPairReflectsCoveringAtlas hS f hf a hX V S'
    haveI : (SimplicialSpaceEtaleSite.degreeInclusion Dd
        (Opposite.op (SemiSimplexCategory.mk 0))).IsCocontinuous
        (etaleTopology (ofAlgSpace
          (Dd.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor) K :=
      simplicial_degreeInclusion_isCocontinuous_aux Dd _
    exact relativeCechPullbackEpiTransportDegree0 hS f hf a hX V S' hE1
  have hab : φ0.app (Opposite.op V) x0 = ψ0.app (Opposite.op V) x0 := by
    have hsep := (CategoryTheory.isSheaf_iff_isSheaf_of_type J F.obj).1 F.property S' hScover
    exact hsep.isSeparatedFor.ext fun W k hk => hk
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).injective
  apply yonedaEquiv.injective
  show φ0.app (Opposite.op V) x0 = ψ0.app (Opposite.op V) x0
  exact hab

end HodgeAtoms.Stack
