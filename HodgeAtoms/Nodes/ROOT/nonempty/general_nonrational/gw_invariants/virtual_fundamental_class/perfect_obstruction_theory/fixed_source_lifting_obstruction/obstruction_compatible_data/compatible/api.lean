module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.derived_cech_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.local_lift_pullback.local_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.lift_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.adapted_cover.adapted_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.fixedSourceObstructionClass_eq_affineEtaleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.degree_zero_restriction

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false


local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The obstruction class and the action on global lifts commute with a morphism of
fixed-source square-zero lifting data. On the square category for the special-fibre map,
the map on coefficients pulls back the derivation and composes with the map on ideals. -/
theorem fixedSourceObstructionCompatibleData_of_chart_transport
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (pr₁ : IsProperHom π₁.hom) (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (pr₂ : IsProperHom π₂.hom) (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a')
    (hcf : c ≫ f₂ = f₁) :
    letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let L₁ := {g : X₁' ⟶ AlgSpace.ofScheme.obj Y //
      j₁ ≫ g = f₁ ∧ g ≫ AlgSpace.ofScheme.map q = π₁' ≫ AlgSpace.ofScheme.map b₁}
    let L₂ := {g : X₂' ⟶ AlgSpace.ofScheme.obj Y //
      j₂ ≫ g = f₂ ∧ g ≫ AlgSpace.ofScheme.map q = π₂' ≫ AlgSpace.ofScheme.map b₂}
    let pullLift (g : L₂) : L₁ := ⟨c' ≫ g.val, by
      constructor
      · rw [← Category.assoc, hc, Category.assoc, g.property.1, hcf]
      · rw [Category.assoc, g.property.2, ← Category.assoc, hcπ', Category.assoc,
          ← Functor.map_comp, ha']⟩
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let hΩ := HodgeAtoms.schemeDifferentialPair_isQuasicoherent q
    let OS₁ : Sheaf (Et X₁) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₁).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X₁)⟩
    let Ω₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
      quasiCoherentPullback X₁ Y f₁ Ω hΩ
    let M₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
      quasiCoherentPullback X₁ T₁ π₁ J₁ hJ₁
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let OS₂ : Sheaf (Et X₂) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₂).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X₂)⟩
    let Ω₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
      quasiCoherentPullback X₂ Y f₂ Ω hΩ
    let M₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
      quasiCoherentPullback X₂ T₂ π₂ J₂ hJ₂
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    let ob₁ := fixedSourceObstructionClass i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ fl₁ f₁ hf₁
    let ob₂ := fixedSourceObstructionClass i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ fl₂ f₂ hf₂
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    let chartPullbackData := etaleChartAbelianPullbackData X₁ X₂ c
    let cInv := chartPullbackData.inverseImage
    let Z₁ := (constantSheaf (Et X₁) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    let Z₂ := (constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    let ι := chartPullbackData.chartUnit
    let unit₁ := etaleChartIntegerUnitSource X₁ X₂ c
    let unit₂ := etaleChartIntegerUnitTarget X₁ X₂ c
    (∀ g : L₂, ∃ h : L₁, h.val = c' ≫ g.val) ∧
    (ob₂ = 0 → ob₁ = 0) ∧
    ∃ (κ : cInv.obj Z₂ ≅ Z₁),
      unit₂ ≫ ι Z₂ ≫ Functor.whiskerLeft p₁.op κ.hom.hom = unit₁ ∧
    ∃ (hAdd : cInv.Additive) (hLim : PreservesFiniteLimits cInv)
      (hColim : PreservesFiniteColimits cInv),
    letI := hAdd
    letI := hLim
    letI := hColim
    ∃ (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
      (φ : cInv.obj F₂ ⟶ F₁),
      k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
      (let m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁ :=
        (Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullback i₁).map k
       etaleChartCoefficientEvaluationCompatibility q a (i₁ ≫ b₁) (i₂ ≫ b₂)
         c π₁ f₁ hf₁ π₂ f₂ hf₂ J₁ hJ₁ J₂ hJ₂ m φ) ∧
      let transfer (n : ℕ) (z : Sheaf.H F₂ n) : Sheaf.H F₁ n :=
        Sheaf.H.map φ n (Sheaf.H.pullback cInv κ.inv F₂ n z)
      ob₁ = transfer 1 ob₂ ∧
      ∀ g : L₂,
        let torsor₁ := ((fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
          i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ pr₁ fl₁ f₁ hf₁).2 (pullLift g)).choose
        let torsor₂ := ((fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
          i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ pr₂ fl₂ f₂ hf₂).2 g).choose
        let act₁ := torsor₁.toAddAction.toAddSemigroupAction.toVAdd
        let act₂ := torsor₂.toAddAction.toAddSemigroupAction.toVAdd
        ∀ D : Sheaf.H F₂ 0, pullLift (act₂.vadd D g) = act₁.vadd (transfer 0 D) (pullLift g) := by
  classical
  letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  intro L₁ L₂ pullLift J₁ J₂ hJ₁ hJ₂ Ω hΩ OS₁ Ω₁ M₁ F₁ OS₂ Ω₂ M₂ F₂
    ob₁ ob₂ B p₁ p₂ chartPullbackData cInv Z₁ Z₂ ι unit₁ unit₂
  obtain ⟨κ, hAdd, hLim, hColim, hunit⟩ := obstructionCompatibleInverseImage X₁ X₂ c
  have hκ : etaleChartIntegerUnitTarget X₁ X₂ c ≫ ι Z₂ ≫
      Functor.whiskerLeft p₁.op κ.hom.hom = etaleChartIntegerUnitSource X₁ X₂ c := by
    rw [etaleChartIntegerUnitTarget_eq, etaleChartIntegerUnitSource_eq]
    exact hunit
  obtain ⟨k, φ, hk, heval, hchart⟩ := obstructionCompatibleCoefficientMap
    q i₁ hi₁ i₂ hi₂ b₁ b₂ j₁ π₁ π₁' sq₁ pr₁ fl₁ j₂ π₂ π₂' sq₂ pr₂ fl₂
    f₁ hf₁ f₂ hf₂ a a' ha ha' c c' hc hcπ hcπ' hcf
  refine ⟨fun g => ⟨pullLift g, rfl⟩, ?_, κ, hκ, hAdd, hLim, hColim, k, φ, hk, heval, ?_⟩
  · intro hzero
    obtain ⟨g⟩ := (fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
      i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ pr₂ fl₂ f₂ hf₂).1.mp hzero
    exact (fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
      i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ pr₁ fl₁ f₁ hf₁).1.mpr ⟨pullLift g⟩
  intro transfer
  obtain ⟨ρ, hnat, hact, hglobal⟩ := obstructionCompatibleLocalLiftPullback
    q i₁ hi₁ i₂ hi₂ b₁ b₂ j₁ π₁ π₁' sq₁ pr₁ fl₁ j₂ π₂ π₂' sq₂ pr₂ fl₂
    f₁ hf₁ f₂ hf₂ a a' ha ha' c c' hc hcπ hcπ' hcf k hk φ hchart
  obtain ⟨V, hV, ⟨s⟩⟩ := existsSquareZeroAffineEtaleLocalLifts
    i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂
  obtain ⟨I, W, β, τ, hW, haff⟩ := exists_adapted_affine_square_cover c V.obj hV.1
  let P₁ := canonicalDerivationPseudoTorsor i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ fl₁ f₁ hf₁
  let P₂ := canonicalDerivationPseudoTorsor i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ fl₂ f₂ hf₂
  constructor
  · let W' : ULift.{u+1} I → B.1 := fun i => W i.down
    let U : FormalCoproduct.{u+1} (Charts X₁) := ⟨ULift.{u+1} I, fun i => p₁.obj (W' i)⟩
    have hU : (Et X₁).CoversTop U.obj := by
      intro A
      refine (Et X₁).superset_covering ?_ (hW A)
      rintro Z f ⟨i, ⟨m⟩⟩
      exact ⟨ULift.up i, ⟨m⟩⟩
    let s₁ : ∀ i, P₁.sheaf.obj.obj (op (U.obj i)) := fun i =>
      ρ.app (op (W' i)) (P₂.sheaf.obj.map (τ i.down).op (s (β i.down)))
    refine (fixedSourceObstructionClass_eq_affineEtaleClass
      i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ fl₁ f₁ hf₁ U ⟨hU, fun i => haff i.down⟩ s₁).trans ?_
    refine Eq.trans ?_ (congrArg (transfer 1) (fixedSourceObstructionClass_eq_affineEtaleClass
      i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ fl₂ f₂ hf₂ V hV s)).symm
    exact etaleChartDerivedCechClassPullback c κ hκ φ P₂ P₁ W' V.obj hV.1 hU
      (fun i => β i.down) (fun i => τ i.down) s (fun w x => ρ.app (op w) x)
      (fun m x => (hnat m x).symm) hact
  · obtain ⟨r₁, hinj, hr₁, ht₁⟩ := fixedSourceLift_chart_sections
      i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ pr₁ fl₁ f₁ hf₁
    obtain ⟨r₂, _, hr₂, ht₂⟩ := fixedSourceLift_chart_sections
      i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ pr₂ fl₂ f₂ hf₂
    have hres (g : L₂) (w : B.1) :
        (r₁ (pullLift g)).val (op (p₁.obj w)) =
          ρ.app (op w) ((r₂ g).val (op (p₂.obj w))) :=
      ((hr₁ (pullLift g) (p₁.obj w) _).mpr
        (hglobal g.val g.property.1 g.property.2 w _ ((hr₂ g (p₂.obj w) _).mp rfl))).symm
    intro g torsor₁ torsor₂ act₁ act₂ D
    apply hinj
    refine hW.sections_ext P₁.sheaf fun i => ?_
    rw [hres, ht₂, ht₁, hres]
    have h := hZeroEquivGamma_map_pullback_restrict c κ hκ φ (W i) D
    erw [h]
    exact hact (W i) _ _

end HodgeAtoms.Stack
