module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.first_projection_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- Module pullback along a ringed-topos morphism preserves finite local freeness. -/
theorem chartModulePullbackFiniteLocallyFree
    {C D : Type 1} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{1}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify J (Type 1)] [HasSheafify K (Type 1)]
    [HasSheafify J AddCommGrpCat.{1}] [HasSheafify K AddCommGrpCat.{1}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{1}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{1}]
    (R : Sheaf J CommRingCat.{1}) (S : Sheaf K CommRingCat.{1})
    (φ : Sheaf.RingedToposMorphism R S)
    {M : SheafOfModules.{1} (ringCatSheaf R)}
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)
      ((Sheaf.modulePullback R S φ).obj M) := by
  obtain ⟨q, hq, hqfin⟩ := HodgeAtoms.exists_finite_local_bases R M hM
  obtain ⟨q', hq'loc, hq'fin⟩ := modulePullbackPreservesFiniteLocalGenerators R S φ q hq
    (fun i => (hqfin.isFiniteType i).finite)
  haveI : q'.IsLocallyFreeData := hq'loc
  haveI : q'.IsFiniteType := ⟨fun i => ⟨hq'fin i⟩⟩
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩

/-- Fibre vanishing over an affine-open chart of the etale scheme cover: the
native model on the pulled-back scheme `Z x_V` has vanishing fibre cohomology
in positive degrees, exactly the fibre hypothesis of the scheme theorem. -/
theorem chartFibreVanishing {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    {U : Scheme.{0}} {p : StackInGroupoids.Hom (schemeStack U) M.X}
    (R0 : SpaceRep π.left p)
    {X0 : Scheme.{0}} (w : X0 ⟶ U) {Z : Scheme.{0}} (z : Z ⟶ X0)
    (b : yoneda.obj Z ⟶ R0.space)
    (hb : IsPullback b (yoneda.map z) R0.toBase (yoneda.map w))
    (hzProper : IsProper z)
    (F : ModEt[C.X]) (hFfin : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (Vop : X0.Opens) :
    ∃ (E : (pullback z Vop.ι).Modules),
      Scheme.Modules.isFiniteLocallyFree (pullback z Vop.ι) E ∧
      Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} (pullback z Vop.ι)).1
          (RingEt[schemeStack (pullback z Vop.ι)])
          (etaleZariskiRingedToposMorphism (pullback z Vop.ι))).obj
            ((nativeZariskiModuleLift (pullback z Vop.ι)).obj E) ≅
        (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack (pullback z Vop.ι)])
          (inducedEtaleRingedToposMorphism
            ((HodgeAtoms.schemeStackMap (pullback.fst z Vop.ι)).vcomp
              ((HodgeAtoms.Stack.ofPresheafHom b :
                (schemeStack Z).toSchPseudofunctor ⟶
                  Pseudofunctor.ofPresheaf.{1} R0.space) ≫
                R0.bicategoricalEquivalence.hom ≫
                TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p))
            hC (schemeStack_isDeligneMumford (pullback z Vop.ι)))).obj F) ∧
      ∀ (s : ↥Vop) (i : ℕ), 1 ≤ i →
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback ((pullback.snd z Vop.ι).fiberι s)).obj E) i) := by
  classical
  haveI : IsProper (pullback.snd z Vop.ι) := by
    haveI : IsProper z := hzProper
    infer_instance
  have hWfin : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack (pullback z Vop.ι)])
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack (pullback z Vop.ι)])
        (inducedEtaleRingedToposMorphism
          ((HodgeAtoms.schemeStackMap (pullback.fst z Vop.ι)).vcomp
            ((HodgeAtoms.Stack.ofPresheafHom b :
              (schemeStack Z).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} R0.space) ≫
              R0.bicategoricalEquivalence.hom ≫
                TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p))
          hC (schemeStack_isDeligneMumford (pullback z Vop.ι)))).obj F) :=
    chartModulePullbackFiniteLocallyFree _ _ _ hFfin
  obtain ⟨E, hEfin, ⟨eE⟩⟩ := exists_nativeModel_of_etaleFiniteLocallyFree _ hWfin
  refine ⟨E, hEfin, ⟨eE⟩, ?_⟩
  intro s i hi
  let k := AlgebraicClosure ↥(Vop.toScheme.residueField s)
  let gk : Spec (CommRingCat.of k) ⟶ Vop.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(Vop.toScheme.residueField s) k)) ≫
      Vop.toScheme.fromSpecResidueField s
  let gw : Spec (CommRingCat.of k) ⟶ U := gk ≫ Vop.ι ≫ w
  let sk : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) M.X :=
    (HodgeAtoms.schemeStackMap gw).vcomp p
  obtain ⟨R, D, d, eD, heD, hdProper, hdimD, hH1D⟩ := hFibre k sk
  obtain ⟨Rc, eRc, heRc, hfRc, hnatRc⟩ := spaceRep_comp_schemeStackMap_fst π.left p R0 gw
  obtain ⟨e2, he2⟩ := space_representation_iso_over_base Rc R
  let θ : yoneda.obj D ≅ pullback R0.toBase (yoneda.map gw) :=
    eD.symm ≪≫ e2.symm ≪≫ eRc
  have hθsnd : θ.hom ≫ pullback.snd R0.toBase (yoneda.map gw) = yoneda.map d := by
    have h1 : e2.inv ≫ Rc.toBase = R.toBase := by
      rw [← he2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h2 : eD.inv ≫ R.toBase = yoneda.map d := by
      rw [← heD, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hθhom : θ.hom = eD.inv ≫ e2.inv ≫ eRc.hom := rfl
    calc θ.hom ≫ pullback.snd R0.toBase (yoneda.map gw)
        = eD.inv ≫ e2.inv ≫ Rc.toBase := by
          rw [hθhom, ← Category.assoc eD.inv e2.inv eRc.hom,
            Category.assoc (eD.inv ≫ e2.inv) eRc.hom
              (pullback.snd R0.toBase (yoneda.map gw)), heRc,
            ← Category.assoc eD.inv e2.inv Rc.toBase]
      _ = eD.inv ≫ R.toBase := by rw [h1]
      _ = yoneda.map d := h2
  let toZyon : yoneda.obj D ⟶ yoneda.obj Z :=
    hb.lift (θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw)) (yoneda.map (d ≫ gk ≫ Vop.ι)) (by
      have hcc : (θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw)) ≫ R0.toBase =
          yoneda.map d ≫ yoneda.map gw := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hθsnd]
      rw [hcc, ← yoneda.map_comp, ← yoneda.map_comp]
      congr 1)
  have hzfst : toZyon ≫ b = θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw) :=
    hb.lift_fst _ _ _
  have hzsnd : toZyon ≫ yoneda.map z = yoneda.map (d ≫ gk ≫ Vop.ι) :=
    hb.lift_snd _ _ _
  let toZ : D ⟶ Z := yoneda.preimage toZyon
  have htoZ : yoneda.map toZ = toZyon := yoneda.map_preimage _
  let toZV : D ⟶ pullback z Vop.ι := pullback.lift toZ (d ≫ gk) (by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, htoZ, hzsnd, Category.assoc])
  let δ : D ⟶ pullback (pullback.snd z Vop.ι) gk :=
    pullback.lift toZV d (pullback.lift_snd toZ (d ≫ gk) _)
  have hδiso : IsIso δ := by
    have hAθ : IsPullback (θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw))
        (θ.hom ≫ pullback.snd R0.toBase (yoneda.map gw)) R0.toBase (yoneda.map gw) :=
      IsPullback.of_iso_pullback ⟨by
        rw [Category.assoc, Category.assoc, pullback.condition]⟩ θ rfl rfl
    have hQ3 : IsPullback toZyon (yoneda.map d) (yoneda.map z)
        (yoneda.map (gk ≫ Vop.ι)) := by
      have he : toZyon ≫ yoneda.map z = yoneda.map d ≫ yoneda.map (gk ≫ Vop.ι) := by
        rw [hzsnd, ← yoneda.map_comp]
      have houter : IsPullback (toZyon ≫ b) (yoneda.map d) R0.toBase
          (yoneda.map (gk ≫ Vop.ι) ≫ yoneda.map w) := by
        have h1 : yoneda.map gw = yoneda.map (gk ≫ Vop.ι) ≫ yoneda.map w := by
          rw [← yoneda.map_comp]
          congr 1
        rw [← hzfst, hθsnd, h1] at hAθ
        exact hAθ
      exact (IsPullback.paste_horiz_iff hb he).mp houter
    have hT1 : IsPullback (yoneda.map toZV) (yoneda.map d)
        (yoneda.map (pullback.snd z Vop.ι)) (yoneda.map gk) := by
      have hS1 : IsPullback (yoneda.map (pullback.fst z Vop.ι))
          (yoneda.map (pullback.snd z Vop.ι)) (yoneda.map z) (yoneda.map Vop.ι) :=
        (IsPullback.of_hasPullback z Vop.ι).map yoneda
      have he2 : yoneda.map toZV ≫ yoneda.map (pullback.snd z Vop.ι) =
          yoneda.map d ≫ yoneda.map gk := by
        rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.lift_snd]
      have houter2 : IsPullback (yoneda.map toZV ≫ yoneda.map (pullback.fst z Vop.ι))
          (yoneda.map d) (yoneda.map z) (yoneda.map gk ≫ yoneda.map Vop.ι) := by
        rw [show yoneda.map toZV ≫ yoneda.map (pullback.fst z Vop.ι) = toZyon from by
          rw [← yoneda.map_comp, pullback.lift_fst, htoZ],
          show yoneda.map gk ≫ yoneda.map Vop.ι = yoneda.map (gk ≫ Vop.ι) from
            (yoneda.map_comp _ _).symm]
        exact hQ3
      exact (IsPullback.paste_horiz_iff hS1 he2).mp houter2
    let hiso : yoneda.obj D ≅ yoneda.obj (pullback (pullback.snd z Vop.ι) gk) :=
      IsLimit.conePointUniqueUpToIso hT1.isLimit
        ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).isLimit
    have hδeq : yoneda.map δ = hiso.hom := by
      apply ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).hom_ext
      · have h2 := IsLimit.conePointUniqueUpToIso_hom_comp hT1.isLimit
          ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).isLimit
          WalkingCospan.left
        rw [← yoneda.map_comp, pullback.lift_fst]
        show yoneda.map toZV = (IsLimit.conePointUniqueUpToIso hT1.isLimit
          ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).isLimit).hom ≫
          yoneda.map (pullback.fst (pullback.snd z Vop.ι) gk)
        simpa using h2.symm
      · have h2 := IsLimit.conePointUniqueUpToIso_hom_comp hT1.isLimit
          ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).isLimit
          WalkingCospan.right
        rw [← yoneda.map_comp, pullback.lift_snd]
        show yoneda.map d = (IsLimit.conePointUniqueUpToIso hT1.isLimit
          ((IsPullback.of_hasPullback (pullback.snd z Vop.ι) gk).map yoneda).isLimit).hom ≫
          yoneda.map (pullback.snd (pullback.snd z Vop.ι) gk)
        simpa using h2.symm
    haveI : IsIso (yoneda.map δ) := by
      rw [hδeq]
      infer_instance
    exact CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map δ
  have hPB : IsPullback toZV d (pullback.snd z Vop.ι) gk :=
    IsPullback.of_iso_pullback ⟨pullback.lift_snd toZ (d ≫ gk) _⟩ (asIso δ)
      (pullback.lift_fst toZV d _) (pullback.lift_snd toZV d _)
  have he' : (e2 ≪≫ eD).hom ≫ yoneda.map d = Rc.toBase := by
    rw [Iso.trans_hom, Category.assoc, heD, he2]
  obtain ⟨N, hNfin, ⟨eN⟩, hNvan⟩ := (stackFibreAcyclic_iff π hC hM F).mp hFV k sk Rc D d
    (e2 ≪≫ eD) he' hdProper hdimD hH1D
  obtain ⟨eFP⟩ := firstProjection_pullback_iso π.left p R0 gw Rc eRc hfRc hnatRc
  have eMapIso : (HodgeAtoms.schemeStackMap toZV ≫
        HodgeAtoms.schemeStackMap (pullback.fst z Vop.ι) ≫
          ((HodgeAtoms.Stack.ofPresheafHom b :
            (schemeStack Z).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} R0.space) ≫
            R0.bicategoricalEquivalence.hom ≫
              TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p)) ≅
      ((HodgeAtoms.Stack.ofPresheafHom (e2 ≪≫ eD).symm.hom :
        (schemeStack D).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} Rc.space) ≫
        Rc.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left sk) := by
    rw [show (e2 ≪≫ eD).symm.hom = eD.inv ≫ e2.inv from by simp]
    have hθhom : θ.hom = eD.inv ≫ e2.inv ≫ eRc.hom := rfl
    refine (Bicategory.associator _ _ _).symm.trans ?_
    refine (Bicategory.whiskerRightIso (eqToIso
      ((HodgeAtoms.Stack.schemeStackMap_comp_eq toZV (pullback.fst z Vop.ι)).symm.trans
        (congrArg HodgeAtoms.schemeStackMap (pullback.lift_fst toZ (d ≫ gk) _)))) _).trans ?_
    refine (Bicategory.associator _ _ _).symm.trans ?_
    rw [show HodgeAtoms.schemeStackMap toZ =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map toZ) from rfl, htoZ]
    refine (Bicategory.whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp toZyon b).symm _).trans ?_
    rw [hzfst, hθhom]
    refine (Bicategory.whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (eD.inv ≫ e2.inv ≫ eRc.hom) (pullback.fst R0.toBase (yoneda.map gw))) _).trans ?_
    refine (Bicategory.associator _ _ _).trans ?_
    refine (Bicategory.whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      eD.inv (e2.inv ≫ eRc.hom)) _).trans ?_
    refine (Bicategory.associator _ _ _).trans ?_
    refine (Bicategory.whiskerLeftIso _
      (Bicategory.whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        e2.inv eRc.hom) _)).trans ?_
    refine (Bicategory.associator _ _ _).symm.trans ?_
    refine (Bicategory.whiskerRightIso (Bicategory.associator _ _ _).symm _).trans ?_
    refine (Bicategory.associator _ _ _).trans ?_
    refine (Bicategory.whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      eD.inv e2.inv).symm _).trans ?_
    exact Bicategory.whiskerLeftIso _ eFP
  obtain ⟨e1⟩ := etaleRealization_pullback_rel hC F _ ⟨eE⟩ toZV
  have eReal : (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
        (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
          ((nativeZariskiModuleLift D).obj ((Scheme.Modules.pullback toZV).obj E)) ≅
      (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
        (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
          ((nativeZariskiModuleLift D).obj N) :=
    e1 ≪≫
      (etaleModuleTwoIso eMapIso hC (schemeStack_isDeligneMumford D)).app F ≪≫ eN.symm
  obtain ⟨eEN⟩ := nativeIso_of_etaleRealizationIso hNfin
    (isFiniteLocallyFree_schemePullback toZV hEfin) eReal.symm
  obtain ⟨s', hs'⟩ : ∃ s' : ↥(Spec (CommRingCat.of k)), gk s' = s := ⟨default, by
    show Vop.toScheme.fromSpecResidueField s
      (Spec.map (CommRingCat.ofHom (algebraMap ↥(Vop.toScheme.residueField s) k)) default) = s
    exact Vop.toScheme.fromSpecResidueField_apply s _⟩
  haveI : CompactSpace ↥((pullback.snd z Vop.ι).fiber (gk s')) :=
    QuasiCompact.compactSpace_of_compactSpace
      ((pullback.snd z Vop.ι).fiberToSpecResidueField (gk s'))
  haveI : QuasiSeparatedSpace ↥((pullback.snd z Vop.ι).fiber (gk s')) :=
    quasiSeparatedSpace_of_quasiSeparated
      ((pullback.snd z Vop.ι).fiberToSpecResidueField (gk s'))
  haveI : E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E hEfin
  haveI : ((Scheme.Modules.pullback ((pullback.snd z Vop.ι).fiberι (gk s'))).obj
      E).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.pullback_isQuasicoherent _ _
  have hLHSvan : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (d.fiberι s')).obj ((Scheme.Modules.pullback toZV).obj E)) i) := by
    haveI : IsIso (d.fiberι s') := by
      refine ⟨⟨pullback.lift (𝟙 D)
        (d ≫ inv ((Spec (CommRingCat.of k)).fromSpecResidueField s')) (by
          rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]), ?_, ?_⟩⟩
      · apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp,
            Scheme.Hom.fiberι]
        · apply_fun (· ≫ (Spec (CommRingCat.of k)).fromSpecResidueField s')
          · simp only [Category.assoc, pullback.lift_snd, IsIso.inv_hom_id, Category.comp_id,
              Category.id_comp, Scheme.Hom.fiberι]
            exact pullback.condition
          · intro a b h
            have h2 := congrArg (· ≫ inv ((Spec (CommRingCat.of k)).fromSpecResidueField s')) h
            simpa using h2
      · exact pullback.lift_fst _ _ _
    have hvan : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (d.fiberι s')).obj N) i) :=
      subsingleton_cohomology_pullback_schemeIso (asIso (d.fiberι s')) N i (hNvan i hi)
    exact (Scheme.Modules.subsingleton_cohomology_congr
      ((Scheme.Modules.pullback (d.fiberι s')).mapIso eEN.symm) i).mpr hvan
  have hiff := hPB.subsingleton_cohomology_fiber_baseChange_iff E i s'
  rw [← hs']
  exact hiff.mp hLHSvan

end HodgeAtoms.Stack
