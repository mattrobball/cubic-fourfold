module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_relative_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_embedding_charts
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry
  TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Étale module rank is invariant under isomorphism of sheaves of modules. -/
theorem etaleModuleHasRank_of_iso {Y : SchPseudofunctor.{u}}
    {F G : SheafOfModules.{u + 1} (structureSheaf Y)} (e : F ≅ G) {r : ℕ}
    (h : EtaleModuleHasRank F r) : EtaleModuleHasRank G r := by
  obtain ⟨q, hq_lf, hq_rk⟩ := EtaleModuleHasRank.exists_frames h
  have hIso (i : q.I) : IsIso (e.hom.over (q.X i)) :=
    ⟨e.inv.over (q.X i),
      by ext U x; exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app _) e.hom_inv_id) x,
      by ext U x; exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app _) e.inv_hom_id) x⟩
  let q' : G.LocalGeneratorsData.{u + 1} :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i =>
        letI := hIso i
        (q.generators i).ofEpi (e.hom.over (q.X i)) }
  refine EtaleModuleHasRank.intro q' ?_ ?_
  · constructor
    intro i
    have := hIso i
    exact (q.generators i).isIso_ofEpi_π (e.hom.over (q.X i)) (hq_lf.isIso i)
  · intro i
    exact hq_rk i

/-- The two resolution terms of a relative perfect obstruction theory have constant rank
when the theory is the termwise étale pullback of a theory whose terms have those ranks. -/
theorem hasRanks_of_termwise
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (eTerm : let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution)
    (ranks : E.HasRanks r₁ r₀) :
    EU.HasRanks r₁ r₀ := by
  have hj_etale : IsRepresentableWith (HoldsViaSome @Etale) j.left := by
    refine ⟨openImmersion.1, openImmersion.2.1, fun T t => ?_⟩
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    refine ⟨R, ⟨U₀, eU.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eU.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
    change Etale (yoneda.preimage (eU.inv ≫ R.toBase))
    infer_instance
  have h₁ := etale_modulePullback_preserves_rank_and_finiteLocallyFree hX.1 hU.1 j.left hj_etale
    (E.resolution.X (-1)) r₁ ranks.1
  have h₀ := etale_modulePullback_preserves_rank_and_finiteLocallyFree hX.1 hU.1 j.left hj_etale
    (E.resolution.X 0) r₀ ranks.2
  constructor
  · exact etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars (structureSheafComparison U.X).inv).mapIso
        (HomologicalComplex.Hom.isoApp eTerm (-1))) h₁.1
  · exact etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars (structureSheafComparison U.X).inv).mapIso
        (HomologicalComplex.Hom.isoApp eTerm 0)) h₀.1

/-- The cone hypotheses for a relative perfect obstruction theory follow from the three
geometric clauses for its projection together with the two resolution ranks. -/
theorem coneHypotheses_of_components
    {K : Type} [Field K]
    {U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (pU : StackOver.Hom U B)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (hLFT : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) B.X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct pU.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} pU.left t)))))
    (hDM : IsRepresentableWith (HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType))
      (relativeStackDiagonal pU.left))
    (hCharts : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (x : T),
      ∃ (W : RelativeConeEmbeddingChart pU.left) (R : SpaceRep W.toSource t)
        (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hRanks : EU.HasRanks r₁ r₀) :
    EU.ConeHypotheses hU hB pU r₁ r₀ where
  locallyFiniteType := hLFT
  relativeDM := hDM
  charts := hCharts
  perfect := pot_perfectAmplitudeComplex_of_hasRanks hU hB pU EU hRanks
  ranks := hRanks

/-- Transferring `LocallyOfFiniteType` across right-composition with an isomorphic composite
strong transformation. -/
theorem locallyOfFiniteType_preimage_vcomp_of_iso
    {V U : Scheme.{u}} {F G : SchPseudofunctor.{u}}
    (a : (schemeStack V).toSchPseudofunctor ⟶ F)
    (b : F ⟶ G)
    (d : G ⟶ (schemeStack U).toSchPseudofunctor)
    (s : F ⟶ (schemeStack U).toSchPseudofunctor)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F) (G := (schemeStack U).toSchPseudofunctor)) (b ≫ d) s)
    (h : LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj V) (Y := yoneda.obj U) ((a ≫ b) ≫ d)))) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj V) (Y := yoneda.obj U) (a ≫ s))) := by
  let iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack V).toSchPseudofunctor)
      (G := (schemeStack U).toSchPseudofunctor)) ((a ≫ b) ≫ d) (a ≫ s) :=
    (α_ a b d) ≪≫ Bicategory.whiskerLeftIso a e
  have hpre := preimage_homOfStrongTrans_eq_of_iso (V := V) (U := U) iso
  exact Eq.mp (congrArg LocallyOfFiniteType hpre) h

/-- Termwise-presented compatible relative perfect obstruction theories over a
representable open immersion inherit the geometric cone hypotheses. -/
theorem behrendFantechi_openRestriction_coneHypotheses
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (flat : IsFlatMorphismDMStacks j.left) (pure : IsPureRelativeDimensionDMStacks j.left 0)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (compatible : E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e)
    (termwise : let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; ∃ (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution), (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ DerivedCategory.Q.map eTerm.hom ≫ EU.morphism = (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫ (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e E.presentation EU.presentation).val)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    EU.ConeHypotheses hU hB pU r₁ r₀ := by
  obtain ⟨eTerm, hterm⟩ := termwise
  have hRanks : EU.HasRanks r₁ r₀ :=
    hasRanks_of_termwise hX hU hB j openImmersion p pU E EU eTerm hE.geometry.ranks
  let f : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := j.left.vcomp p.left
  let g : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := pU.left
  have e0 : f ≅ g := e ≪≫ Pseudofunctor.StrongTrans.rightUnitor pU.left
  let P : BaseHomProperty.{0} :=
    HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType)
  have hDM : IsRepresentableWith P (relativeStackDiagonal pU.left) := by
    have hDMf : IsRepresentableWith P (relativeStackDiagonal f) := by
      exact openRestriction_relativeDM p.left j.left openImmersion hE.geometry.relativeDM
    let D : U.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} f f :=
      relativeStackDiagonal f
    let E' : U.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} g g :=
      relativeStackDiagonal g
    let l : TauCeti.Stack.twoFiberProduct.{1, 0} f f ⟶ U.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} f f
    let r : TauCeti.Stack.twoFiberProduct.{1, 0} f f ⟶ U.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} f f
    let lg : TauCeti.Stack.twoFiberProduct.{1, 0} g g ⟶ U.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} g g
    let rg : TauCeti.Stack.twoFiberProduct.{1, 0} g g ⟶ U.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} g g
    let θ : l ≫ g ≅ r ≫ g :=
      Bicategory.whiskerLeftIso l e0.symm ≪≫
        twoFibreProductComm f f ≪≫
        Bicategory.whiskerLeftIso r e0
    let c : TauCeti.Stack.twoFiberProduct.{1, 0} f f ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} g g :=
      TauCeti.Stack.twoFiberProduct.lift.{1, 0} g g l r θ
    let cF : c ≫ lg ≅ l :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} g g l r θ
    let cS : c ≫ rg ≅ r :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} g g l r θ
    have hcEquiv : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (c.app b).toFunctor.IsEquivalence := by
      intro b
      exact twoFiberProduct_lift_app_isEquivalence_of_iso
        (s := g) (t := f) (f' := g) (g' := f) e0.symm e0.symm b
    letI : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (c.app b).toFunctor.IsEquivalence := hcEquiv
    let eEquiv : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{1, 0} f f)
        (TauCeti.Stack.twoFiberProduct.{1, 0} g g) :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence c
    have hDMc : IsRepresentableWith P (relativeStackDiagonal f ≫ c) :=
      (isRepresentableWith_vcomp_equivalence_hom_iff P eEquiv (relativeStackDiagonal f)).mp hDMf
    obtain ⟨eAf, eBf, hcohf⟩ := relativeStackDiagonal_projection_isos_general f
    obtain ⟨eAg, eBg, hcohg⟩ := relativeStackDiagonal_projection_isos_general g
    let Pg : ((E' ≫ lg) ≫ g) ⟶ ((E' ≫ rg) ≫ g) :=
      (α_ E' lg g).hom ≫ E' ◁ (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
        (α_ E' rg g).inv
    let Pf : ((D ≫ l) ≫ f) ⟶ ((D ≫ r) ≫ f) :=
      (α_ D l f).hom ≫ D ◁ (twoFibreProductComm f f).hom ≫
        (α_ D r f).inv
    have hcohg' : eAg.hom ▷ g = Pg ≫ eBg.hom ▷ g := by
      dsimp only [Pg]
      simp only [Category.assoc]
      exact hcohg
    have hcohf' : eAf.hom ▷ f = Pf ≫ eBf.hom ▷ f := by
      dsimp only [Pf]
      simp only [Category.assoc]
      exact hcohf
    have hAgInv : eAg.inv ▷ g ≫ Pg = eBg.inv ▷ g := by
      have hins : Pg ≫ (eBg.hom ▷ g) ≫ (eBg.inv ▷ g) = Pg := by
        rw [Bicategory.hom_inv_whiskerRight eBg g, Category.comp_id]
      calc
        eAg.inv ▷ g ≫ Pg
            = eAg.inv ▷ g ≫ (Pg ≫ (eBg.hom ▷ g) ≫ (eBg.inv ▷ g)) := by rw [hins]
        _ = eAg.inv ▷ g ≫ ((Pg ≫ (eBg.hom ▷ g)) ≫ (eBg.inv ▷ g)) := by
              simp only [Category.assoc]
        _ = eAg.inv ▷ g ≫ ((eAg.hom ▷ g) ≫ (eBg.inv ▷ g)) := by
              rw [← hcohg']
        _ = (eAg.inv ▷ g ≫ eAg.hom ▷ g) ≫ (eBg.inv ▷ g) := by
              simp only [Category.assoc]
        _ = eBg.inv ▷ g := by
              rw [Bicategory.inv_hom_whiskerRight eAg g, Category.id_comp]
    have hA3 : eAf.hom ▷ g =
        (D ≫ l) ◁ e0.inv ≫ Pf ≫ eBf.hom ▷ f ≫ (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom := by
      have hex := Bicategory.whisker_exchange eAf.hom e0.hom
      calc
        eAf.hom ▷ g
            = (D ≫ l) ◁ e0.inv ≫ ((D ≫ l) ◁ e0.hom ≫ eAf.hom ▷ g) := by
                rw [← Category.assoc, Bicategory.whiskerLeft_inv_hom (D ≫ l) e0, Category.id_comp]
        _ = (D ≫ l) ◁ e0.inv ≫ (eAf.hom ▷ f ≫ (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom) := by
                rw [hex]
        _ = (D ≫ l) ◁ e0.inv ≫ Pf ≫ eBf.hom ▷ f ≫
              (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom := by
                rw [hcohf']
                simp only [Category.assoc]
    have hθ : θ.hom =
        (l ◁ e0.inv) ≫ (twoFibreProductComm f f).hom ≫ (r ◁ e0.hom) := by
      dsimp only [θ]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    let QU : ((c ≫ lg) ≫ g) ⟶ (r ≫ g) :=
      (α_ c lg g).hom ≫ c ◁ (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
        (α_ c rg g).inv ≫ cS.hom ▷ g
    have hliftEq : cF.hom ▷ g ≫ θ.hom = QU := by
      have h : c ◁ (TauCeti.Stack.twoFiberProduct.iso g g).hom =
          (α_ c lg g).inv ≫ cF.hom ▷ g ≫ θ.hom ≫ cS.inv ▷ g ≫
            (α_ c rg g).hom := by
        exact TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom g g l r θ
      dsimp only [QU]
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Bicategory.inv_hom_whiskerRight, Category.id_comp, Category.comp_id]
    have hP0 : cF.hom ▷ g ≫ (l ◁ e0.inv ≫ (twoFibreProductComm f f).hom) =
        QU ≫ (r ◁ e0.inv) := by
      have hcancel : (r ◁ e0.hom) ≫ (r ◁ e0.inv) = 𝟙 (r ≫ f) :=
        Bicategory.whiskerLeft_hom_inv r e0
      have hcomb : cF.hom ▷ g ≫
          (l ◁ e0.inv ≫ (twoFibreProductComm f f).hom ≫ (r ◁ e0.hom)) = QU := by
        rw [← hθ]
        exact hliftEq
      calc
        cF.hom ▷ g ≫ (l ◁ e0.inv ≫ (twoFibreProductComm f f).hom)
            = (cF.hom ▷ g ≫ (l ◁ e0.inv ≫ (twoFibreProductComm f f).hom)) ≫
                ((r ◁ e0.hom) ≫ (r ◁ e0.inv)) := by
                rw [hcancel, Category.comp_id]
        _ = (cF.hom ▷ g ≫
              (l ◁ e0.inv ≫ (twoFibreProductComm f f).hom ≫ (r ◁ e0.hom))) ≫
                (r ◁ e0.inv) := by
                simp only [Category.assoc]
        _ = QU ≫ (r ◁ e0.inv) := by rw [hcomb]
    have hbrL : (α_ D l g).inv ≫ (D ≫ l) ◁ e0.inv ≫ (α_ D l f).hom =
        D ◁ (l ◁ e0.inv) := by
      have h := Bicategory.comp_whiskerLeft D l e0.inv
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    have hbrR : D ◁ (r ◁ e0.inv) ≫ (α_ D r f).inv =
        (α_ D r g).inv ≫ (D ≫ r) ◁ e0.inv := by
      have h := Bicategory.comp_whiskerLeft D r e0.inv
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    have hB : ((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫ Pf =
        (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫ (D ≫ r) ◁ e0.inv := by
      have hA2 := Bicategory.whisker_assoc D cF.hom g
      calc
        ((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫ Pf
            = (α_ D (c ≫ lg) g).hom ≫
                (D ◁ (cF.hom ▷ g) ≫
                  ((α_ D l g).inv ≫ (D ≫ l) ◁ e0.inv ≫ (α_ D l f).hom) ≫
                    D ◁ (twoFibreProductComm f f).hom ≫ (α_ D r f).inv) := by
                rw [hA2]
                dsimp only [Pf]
                simp only [Category.assoc]
        _ = (α_ D (c ≫ lg) g).hom ≫
                (D ◁ (cF.hom ▷ g) ≫ D ◁ (l ◁ e0.inv) ≫
                  D ◁ (twoFibreProductComm f f).hom ≫ (α_ D r f).inv) := by
                rw [hbrL]
        _ = (α_ D (c ≫ lg) g).hom ≫
                (D ◁ (cF.hom ▷ g ≫ l ◁ e0.inv ≫
                  (twoFibreProductComm f f).hom) ≫ (α_ D r f).inv) := by
                rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
                simp only [Category.assoc]
        _ = (α_ D (c ≫ lg) g).hom ≫
                (D ◁ (QU ≫ r ◁ e0.inv) ≫ (α_ D r f).inv) := by
                rw [hP0]
        _ = (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫
                (D ≫ r) ◁ e0.inv := by
                rw [Bicategory.whiskerLeft_comp]
                rw [Category.assoc, hbrR]
    have hcancR : (D ≫ r) ◁ e0.inv ≫ eBf.hom ▷ f ≫
        (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom = eBf.hom ▷ g := by
      have hex := Bicategory.whisker_exchange eBf.hom e0.hom
      calc
        (D ≫ r) ◁ e0.inv ≫ eBf.hom ▷ f ≫
            (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom
            = (D ≫ r) ◁ e0.inv ≫
                ((D ≫ r) ◁ e0.hom ≫ eBf.hom ▷ g) := by
                rw [hex]
        _ = ((D ≫ r) ◁ e0.inv ≫ (D ≫ r) ◁ e0.hom) ≫ eBf.hom ▷ g := by
                simp only [Category.assoc]
        _ = eBf.hom ▷ g := by
                rw [Bicategory.whiskerLeft_inv_hom (D ≫ r) e0, Category.id_comp]
    let e1 : (D ≫ c) ≫ lg ≅ E' ≫ lg :=
      (α_ D c lg) ≪≫ Bicategory.whiskerLeftIso D cF ≪≫ eAf ≪≫ eAg.symm
    let e2 : (D ≫ c) ≫ rg ≅ E' ≫ rg :=
      (α_ D c rg) ≪≫ Bicategory.whiskerLeftIso D cS ≪≫ eBf ≪≫ eBg.symm
    have hw :
        e1.hom ▷ g ≫ Pg =
          (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
              (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
            (α_ (D ≫ c) rg g).inv ≫ e2.hom ▷ g := by
      have hmain :
          ((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫ Pf ≫ eBf.hom ▷ f ≫
              (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom =
            (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫ eBf.hom ▷ g := by
        calc
          ((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫ Pf ≫ eBf.hom ▷ f ≫
              (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom
              = (((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫ Pf) ≫
                  (eBf.hom ▷ f ≫ (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom) := by
                  simp only [← Category.assoc]
          _ = ((α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫
                  (D ≫ r) ◁ e0.inv) ≫
                (eBf.hom ▷ f ≫ (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom) := by
                  rw [hB]
          _ = (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫
                ((D ≫ r) ◁ e0.inv ≫ eBf.hom ▷ f ≫
                  (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom) := by
                  simp only [Category.assoc]
          _ = (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫ eBf.hom ▷ g := by
                  rw [hcancR]
      have hpref :
          (α_ D c lg).hom ▷ g ≫ (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫
              (α_ D r g).inv =
            (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
              (α_ (D ≫ c) rg g).inv ≫ (α_ D c rg).hom ▷ g ≫
                (D ◁ cS.hom) ▷ g := by
        dsimp only [QU]
        simp only [Bicategory.whiskerLeft_comp]
        bicategory
      have hprefExt :
          (α_ D c lg).hom ▷ g ≫ (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫
              (α_ D r g).inv ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g =
            (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
              (α_ (D ≫ c) rg g).inv ≫ (α_ D c rg).hom ▷ g ≫
                (D ◁ cS.hom) ▷ g ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
        calc
          (α_ D c lg).hom ▷ g ≫ (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫
              (α_ D r g).inv ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g
              = ((α_ D c lg).hom ▷ g ≫ (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫
                  (α_ D r g).inv) ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
                  simp only [Category.assoc]
          _ = ((α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                  (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
                (α_ (D ≫ c) rg g).inv ≫ (α_ D c rg).hom ▷ g ≫
                  (D ◁ cS.hom) ▷ g) ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
                  rw [hpref]
          _ = (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                  (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
                (α_ (D ≫ c) rg g).inv ≫ (α_ D c rg).hom ▷ g ≫
                  (D ◁ cS.hom) ▷ g ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
                  simp only [Category.assoc]
      calc
        e1.hom ▷ g ≫ Pg
            = (α_ D c lg).hom ▷ g ≫ (D ◁ cF.hom) ▷ g ≫ eAf.hom ▷ g ≫
                eAg.inv ▷ g ≫ Pg := by
                dsimp only [e1]
                simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
                  Category.assoc, CategoryTheory.Bicategory.comp_whiskerRight]
        _ = (α_ D c lg).hom ▷ g ≫ (D ◁ cF.hom) ▷ g ≫ eAf.hom ▷ g ≫
                eBg.inv ▷ g := by
                rw [hAgInv]
        _ = (α_ D c lg).hom ▷ g ≫
                (((D ◁ cF.hom) ▷ g ≫ (D ≫ l) ◁ e0.inv) ≫
                  Pf ≫ eBf.hom ▷ f ≫ (𝟙 U.X.toSchPseudofunctor) ◁ e0.hom) ≫
                eBg.inv ▷ g := by
                rw [hA3]
                simp only [Category.assoc]
        _ = (α_ D c lg).hom ▷ g ≫
                ((α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫ (α_ D r g).inv ≫
                  eBf.hom ▷ g) ≫ eBg.inv ▷ g := by
                rw [hmain]
        _ = (α_ D c lg).hom ▷ g ≫ (α_ D (c ≫ lg) g).hom ≫ D ◁ QU ≫
                (α_ D r g).inv ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
                simp only [Category.assoc]
        _ = (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
              (α_ (D ≫ c) rg g).inv ≫ (α_ D c rg).hom ▷ g ≫
                (D ◁ cS.hom) ▷ g ≫ eBf.hom ▷ g ≫ eBg.inv ▷ g := by
                rw [hprefExt]
        _ = (α_ (D ≫ c) lg g).hom ≫ (D ≫ c) ◁
                (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
              (α_ (D ≫ c) rg g).inv ≫ e2.hom ▷ g := by
                dsimp only [e2]
                simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
                  Category.assoc, CategoryTheory.Bicategory.comp_whiskerRight]
    let iso : (relativeStackDiagonal f ≫ c) ≅ relativeStackDiagonal g :=
      TauCeti.Stack.twoFiberProduct.isoMk (α := g) (β := g) e1 e2 hw
    exact isRepresentableWith_of_iso iso hDMc
  have hLFT : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) B.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} pU.left t)))) := by
    intro T t A
    have eMap :
        @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := U.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
          pU.left (𝟙 U.X.toSchPseudofunctor ≫ (j.left.vcomp p.left)) :=
      e0.symm ≪≫
        (Pseudofunctor.StrongTrans.leftUnitor (j.left.vcomp p.left)).symm
    let sw1 : TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} t pU.left :=
      TauCeti.Stack.twoFiberProduct.swap pU.left t
    let mr : TauCeti.Stack.twoFiberProduct.{1, 0} t pU.left ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} t (j.left.vcomp p.left) :=
      TauCeti.Stack.twoFiberProduct.mapRight (α := t) (κ := 𝟙 U.X.toSchPseudofunctor) (e := eMap)
    let sw2 : TauCeti.Stack.twoFiberProduct.{1, 0} t (j.left.vcomp p.left) ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} (j.left.vcomp p.left) t :=
      TauCeti.Stack.twoFiberProduct.swap t (j.left.vcomp p.left)
    let c := sw1 ≫ (mr ≫ sw2)
    have hc (a : LocallyDiscrete Scheme.{0}ᵒᵖ) : (c.app a).toFunctor.IsEquivalence := by
      change (((sw1 ≫ (mr ≫ sw2)).app a).toFunctor.IsEquivalence)
      rw [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.StrongTrans.comp_app,
        CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Cat.Hom.comp_toFunctor]
      have h1 : (sw1.app a).toFunctor.IsEquivalence := by
        dsimp only [sw1]
        exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app (α := pU.left) (β := t) a
      have h2 : (mr.app a).toFunctor.IsEquivalence := by
        dsimp only [mr]
        letI : ((Pseudofunctor.StrongTrans.id U.X.toSchPseudofunctor).app a).toFunctor.IsEquivalence := by
          dsimp only [Pseudofunctor.StrongTrans.id]
          rw [CategoryTheory.Cat.Hom.id_toFunctor]
          infer_instance
        exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app (α := t)
          (κ := 𝟙 U.X.toSchPseudofunctor) (e := eMap) a
      have h3 : (sw2.app a).toFunctor.IsEquivalence := by
        dsimp only [sw2]
        exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app (α := t)
          (β := j.left.vcomp p.left) a
      letI : (sw1.app a).toFunctor.IsEquivalence := h1
      letI : (mr.app a).toFunctor.IsEquivalence := h2
      letI : (sw2.app a).toFunctor.IsEquivalence := h3
      infer_instance
    letI : ∀ a, (c.app a).toFunctor.IsEquivalence := hc
    let eEquiv : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t)
        (TauCeti.Stack.twoFiberProduct.{1, 0} (j.left.vcomp p.left) t) :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence c
    have h0 := openRestriction_locallyFiniteType hX.1 hB.1 p.left j.left openImmersion
      hE.geometry.locallyFiniteType T t
      { U := A.U
        map := A.map.vcomp c
        isSmooth := (isRepresentableWith_vcomp_equivalence_hom_iff
          (HoldsViaSome @Smooth) eEquiv A.map).mp A.isSmooth
        isSurjective := (isRepresentableWith_vcomp_equivalence_hom_iff
          (HoldsViaSome @Surjective) eEquiv A.map).mp A.isSurjective }
    let sj : TauCeti.Stack.twoFiberProduct.{1, 0} (j.left.vcomp p.left) t ⟶
        (schemeStack T).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j.left.vcomp p.left) t
    let sp : TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t ⟶
        (schemeStack T).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} pU.left t
    let Am := A.map
    let hSndIso :
        @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t)
          (G := (schemeStack T).toSchPseudofunctor))
          (c ≫ sj) sp :=
      (α_ sw1 (mr ≫ sw2) sj) ≪≫
      Bicategory.whiskerLeftIso sw1 (α_ mr sw2 sj) ≪≫
      Bicategory.whiskerLeftIso sw1
        (Bicategory.whiskerLeftIso mr
          (TauCeti.Stack.twoFiberProduct.swapCompSnd t (j.left.vcomp p.left))) ≪≫
      Bicategory.whiskerLeftIso sw1
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst t
          (𝟙 U.X.toSchPseudofunctor) eMap) ≪≫
      TauCeti.Stack.twoFiberProduct.swapCompFst pU.left t
    let ηSnd := hSndIso
    exact locallyOfFiniteType_preimage_vcomp_of_iso (V := A.U) (U := T)
      (F := TauCeti.Stack.twoFiberProduct.{1, 0} pU.left t)
      (G := TauCeti.Stack.twoFiberProduct.{1, 0} (j.left.vcomp p.left) t)
      A.map c sj sp ηSnd h0
  have hCharts : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (x : T),
      ∃ (W : RelativeConeEmbeddingChart pU.left) (R : SpaceRep W.toSource t)
        (y : Points R.space), Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨W, R, y, hy⟩ :=
      openRestriction_embeddingCharts p.left j.left openImmersion hE.geometry.charts T t x
    exact ⟨{ W with overTarget := W.overTarget ≪≫ Bicategory.whiskerLeftIso W.toSource e0 }, R, y, hy⟩
  exact coneHypotheses_of_components hU hB pU EU hLFT hDM hCharts hRanks

end HodgeAtoms.Stack
