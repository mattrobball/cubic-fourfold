module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.compatible.api
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Bundled
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Order.LowerUpperTopology

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

set_option maxHeartbeats 1800000 in
/-- The obstruction class and the action on global lifts commute with a morphism of
fixed-source square-zero lifting data. On the square category for the special-fibre map,
the map on coefficients pulls back the derivation and composes with the map on ideals. -/
@[blueprint "fixed_source_obstruction_compatible_data"]
theorem fixedSourceObstructionCompatibleData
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
  exact fixedSourceObstructionCompatibleData_of_chart_transport q i₁ hi₁ i₂ hi₂ b₁ b₂
    j₁ π₁ π₁' sq₁ pr₁ fl₁ j₂ π₂ π₂' sq₂ pr₂ fl₂ f₁ hf₁ f₂ hf₂
    a a' ha ha' c c' hc hcπ hcπ' hcf

end HodgeAtoms.Stack
