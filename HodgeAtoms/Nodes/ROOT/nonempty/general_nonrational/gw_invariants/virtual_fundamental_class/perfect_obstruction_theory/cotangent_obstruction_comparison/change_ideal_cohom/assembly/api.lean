module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.evaluation_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.kernel_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realize_next.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.differential_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.section_models.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.kernel_models.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

set_option backward.isDefEq.respectTransparency true in
/-- An action on the pulled-back kernels can be tested before expanding its transport along the base equation. -/
theorem chartCoefficientSquare_of_kernel_action
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack (Spec (CommRingCat.of R))))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack (Spec (CommRingCat.of R));
      r.vcomp πP, algebraicSpaceStackMap π))
    (hi₂ : Thickening (Spec.map (CommRingCat.ofHom extE.π.toRingHom)))
    (hi₁ : Thickening (Spec.map (CommRingCat.ofHom extE'.π.toRingHom)))
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom)) :
  let T := Spec (CommRingCat.of R)
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₁' := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
    (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1
  let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  ∀ (V : ((Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf) → (J₂ ⟶ J₁))
    (rev : i₂ = i₁ ≫ a')
    (_ : ∀ k, V k = (Scheme.Modules.pullbackCongr rev).hom.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫ (Scheme.Modules.pullback i₁).map k)
    (hf₂' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂'))
    (hf₁' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁'))
    (w₂ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₂) ≅
      fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')
    (w₁ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₁) ≅
      fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')
    (φ : (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂') ⟶
      (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')),
    isEvaluationCoefficientIso y i₂ b₂' hP fP πP X π f hf₂' r ef eπ w₂ →
    isEvaluationCoefficientIso y i₁ b₁' hP fP πP X π f hf₁' r ef eπ w₁ →
    (
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let F₂ := (SheafOfModules.toSheaf (O X)).obj
    (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')
  let T_sch := Spec (CommRingCat.of R)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M_mod)
  let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N_mod)
  let Ω := (HodgeAtoms.schemeDifferentialPair y).1
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let ΩX : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₂ hJ₂
  let K₁ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₁ hJ₁
  let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  ∃ (eM : J₂ ≅ M₀) (eN : J₁ ≅ N₀)
      (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
    (∀ x : M_mod, ∃ s : Γ(i₂.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE.Ring)).hom (i₂.ker.sheafι.app ⊤ s) = extE.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M_mod) ⊤ x) ∧
    (∀ x : N_mod, ∃ s : Γ(i₁.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE'.Ring)).hom (i₁.ker.sheafι.app ⊤ s) =
        extE'.ι x ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app i₁.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N_mod) ⊤ x) ∧
    k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
    let v : J₂ ⟶ J₁ :=
      V k
    v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m) ∧
    ∀ (V : ChartsX) (D : F₂.obj.obj (op V)) (x : ΩX.val.obj (op V)),
      let tv := schemeChartToBase V (algebraicSpaceStackMap π)
      let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₂ V D).val.app
        (op (Over.mk (𝟙 V)))
      let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₁ V
        (φ.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))
      evalNew x = ULift.up (((Scheme.Modules.pullback tv).map v).app ⊤ (eval x).down)) →
    dmChartCoefficientSquare (SDM Y) (SDM T) hP fP πP X r TY (squareZeroIdealChangeMap hi₁ hi₂ ha')
      ((SheafOfModules.toSheaf (O X)).mapIso w₂) ((SheafOfModules.toSheaf (O X)).mapIso w₁) φ := by
  intro T i₂ b₂' i₁ b₁' a' Ω TY J₂ J₁ V rev hV hf₂' hf₁' w₂ w₁ φ htst₂ htst₁ hφ
  let α : comparisonIdeal i₂ ⟶ comparisonIdeal i₁ := squareZeroIdealChangeMap hi₁ hi₂ ha'
  obtain ⟨eM, eN, k, hkernel⟩ := hφ
  have hMgen := hkernel.1
  have hk := hkernel.2.2.1
  have hval := hkernel.2.2.2.2
  have hv' := chartKernelPullback_model_map (R := CommRingCat.of R)
    (L := ModuleCat.of (CommRingCat.of R) M_mod) (i₁ := i₁) (i₂ := i₂) (b := a')
    hi₁ hi₂ ha' rev k hk eM
    (fun z => by obtain ⟨s, _, hs⟩ := hMgen z; exact ⟨s, hs⟩)
  rw [← hV k] at hv'
  exact chartCoefficientSquare_of_kernel_models y i₂ i₁ b₂' b₁' hP fP πP X π f r ef eπ α
    hf₂' hf₁' w₂ w₁ φ (V k) htst₂ htst₁ hv' hval

set_option backward.isDefEq.respectTransparency true in
/-- Two evaluation-preserving realizations intertwine change of the square-zero ideal. -/
theorem chartCoefficientSquare_of_realizations
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack (Spec (CommRingCat.of R))))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack (Spec (CommRingCat.of R));
      r.vcomp πP, algebraicSpaceStackMap π))
    (hi₂ : Thickening (Spec.map (CommRingCat.ofHom extE.π.toRingHom)))
    (hi₁ : Thickening (Spec.map (CommRingCat.ofHom extE'.π.toRingHom)))
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom)) :
  let T := Spec (CommRingCat.of R)
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₁' := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
    (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1
  let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
  ∀ (hf₂' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂'))
    (hf₁' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁'))
    (w₂ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₂) ≅
      fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')
    (w₁ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₁) ≅
      fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')
    (φ : (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂') ⟶
      (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')),
    isEvaluationCoefficientIso y i₂ b₂' hP fP πP X π f hf₂' r ef eπ w₂ →
    isEvaluationCoefficientIso y i₁ b₁' hP fP πP X π f hf₁' r ef eπ w₁ →
    isChangeIdealCoefficientMap extE extE' toPush m y X π f ha' hf₂' hf₁' φ →
    dmChartCoefficientSquare (SDM Y) (SDM T) hP fP πP X r TY (squareZeroIdealChangeMap hi₁ hi₂ ha')
      ((SheafOfModules.toSheaf (O X)).mapIso w₂) ((SheafOfModules.toSheaf (O X)).mapIso w₁) φ := by
  exact chartCoefficientSquare_of_kernel_action extE extE' toPush m y hP fP πP X π f r ef eπ hi₂ hi₁ ha'
    (
      let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
      let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
      let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
      fun k => (Scheme.Modules.pullbackCongr (isChangeIdealCoefficientMap._proof_5 extE extE' toPush ha')).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k)
    (isChangeIdealCoefficientMap._proof_5 extE extE' toPush ha') (fun _ => rfl)

set_option backward.isDefEq.respectTransparency true in
/-- Evaluation on the two models commutes with restriction of the change of ideal. -/
theorem pushoutChartCoefficientSquare
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (hCoeff : ∀ t : SquareZeroLiftingTest p b,
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let model := models t.T t.g
    let w := witnesses t
    let P_t := twoFibreProductStack πU t.g.left
    let πP : StackInGroupoids.Hom P_t (schemeStack t.T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
    let fP : StackInGroupoids.Hom P_t (schemeStack Y) :=
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
    let hf := model.hf.trans
      (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    let coeff' := eqToIso (congrArg (fun M =>
        dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left) hP fP πP model.X model.r M
          (comparisonIdeal t.i)) hTY.symm) ≪≫ w.coeffModule
    isEvaluationCoefficientIso y t.i t.b' hP fP πP model.X model.π model.f hf
      model.r model.ef model.eπ coeff')
    {R : Type u} [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    (hi₂ : Thickening (Spec.map (CommRingCat.ofHom extE.π.toRingHom)))
    (hi₁ : Thickening (Spec.map (CommRingCat.ofHom extE'.π.toRingHom)))
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hb₂ : Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (hb₁ : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (_ha'b : Spec.map (CommRingCat.ofHom toPush.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring)))
    (g : StackOver.Hom
      (schemeOverStack (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))) moduli)
    (h₂' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of extE.Ring))) B)
    (hb₂' : Cell(schemeStack (Spec (CommRingCat.of extE.Ring)), schemeStack (Spec (CommRingCat.of A));
      h₂'.vcomp b, schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)))))
    (γ₂ : Cell(schemeStack (Spec (CommRingCat.of R)), B;
      g.left.vcomp p, (schemeStackMap (Spec.map (CommRingCat.ofHom extE.π.toRingHom))).vcomp h₂')) :
  let S : Scheme.{u} := Spec (CommRingCat.of A)
  let T_over : Over S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R)))
  letI : IsAffine T_over.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₁' := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let t₂ : SquareZeroLiftingTest p b :=
    { T := T_over, affineT := inferInstance, g := g,
      T' := Spec (CommRingCat.of extE.Ring), affineT' := inferInstance,
      i := i₂, hi := hi₂, b' := b₂', hbT := hb₂, h' := h₂', hb' := hb₂', γ := γ₂ }
  let model := models t₂.T t₂.g
  let hf₂ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm)
  let hf₁ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) hb₁.symm)
  let hf₂' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂') := hf₂
  let hf₁' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁') := hf₁
  ∀ (φ : (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule i₂ b₂' y model.X model.π model.f hf₂') ⟶
      (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule i₁ b₁' y model.X model.π model.f hf₁')),
    isChangeIdealCoefficientMap extE extE' toPush m y model.X model.π model.f ha' hf₂' hf₁' φ →
  (∀ (hb : Cell(schemeStack (Spec (CommRingCat.of extE'.Ring)), schemeStack S;
      ((schemeStackMap a').vcomp t₂.h').vcomp b, schemeStackMap b₁'))
    (γ : Cell(schemeStack t₂.T.left, B;
      t₂.g.left.vcomp p, (schemeStackMap i₁).vcomp ((schemeStackMap a').vcomp t₂.h'))),
  let t₁ : SquareZeroLiftingTest p b :=
    { t₂ with
      T' := (Spec (CommRingCat.of extE'.Ring)), affineT' := inferInstance, i := i₁, hi := hi₁, b' := b₁', hbT := hb₁,
      h' := (schemeStackMap a').vcomp t₂.h', hb' := hb, γ := γ }
  let model := models t₂.T t₂.g
  let w₂ := witnesses t₂
  let w₁ := witnesses t₁
  letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let hT := SDM t₂.T.left
  let α : comparisonIdeal t₂.i ⟶ comparisonIdeal i₁ := squareZeroIdealChangeMap hi₁ t₂.hi ha'
  let hP := dmStackFibreProduct_isDeligneMumford πU t₂.g.left hU hM hT
  let fP : StackInGroupoids.Hom (twoFibreProductStack πU t₂.g.left) (schemeStack Y) :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t₂.g.left).vcomp F
  let πP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t₂.g.left
  let coeff₂ := (SheafOfModules.toSheaf (O model.X)).mapIso w₂.coeffModule
  let coeff₁ := (SheafOfModules.toSheaf (O model.X)).mapIso w₁.coeffModule
  dmChartCoefficientSquare (SDM Y) hT hP fP πP model.X model.r TY α coeff₂ coeff₁ φ) := by
  subst TY
  intro S T_over i₂ b₂' i₁ b₁' a' t₂ model hf₂ hf₁ hf₂' hf₁' φ hφ hb γ
    t₁ model' w₂ w₁ πU hT α₀ hP fP πP coeff₂ coeff₁
  have htst₂ : isEvaluationCoefficientIso y i₂ b₂' hP fP πP model.X model.π model.f
      hf₂' model.r model.ef model.eπ w₂.coeffModule := by
    have q₂ := hCoeff t₂
    dsimp only [eqToIso_refl, Iso.refl_trans] at q₂
    exact q₂
  have htst₁ : isEvaluationCoefficientIso y i₁ b₁' hP fP πP model.X model.π model.f
      hf₁' model.r model.ef model.eπ w₁.coeffModule := by
    have q₁ := hCoeff t₁
    dsimp only [eqToIso_refl, Iso.refl_trans] at q₁
    exact q₁
  exact chartCoefficientSquare_of_realizations extE extE' toPush m y hP fP πP
    model.X model.π model.f model.r model.ef model.eπ hi₂ hi₁ ha' hf₂' hf₁'
    w₂.coeffModule w₁.coeffModule φ htst₂ htst₁ hφ

/-- Promote the family coefficient law and pointwise geometry to ideal naturality. -/
theorem stableMapCotangentComparison_of_pushout
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (hCoeff : ∀ t : SquareZeroLiftingTest p b,
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let model := models t.T t.g
    let w := witnesses t
    let P_t := twoFibreProductStack πU t.g.left
    let πP : StackInGroupoids.Hom P_t (schemeStack t.T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
    let fP : StackInGroupoids.Hom P_t (schemeStack Y) :=
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
    let hf := model.hf.trans
      (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    let coeff' := eqToIso (congrArg (fun M =>
        dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left) hP fP πP model.X model.r M
          (comparisonIdeal t.i)) hTY.symm) ≪≫ w.coeffModule
    isEvaluationCoefficientIso y t.i t.b' hP fP πP model.X model.π model.f hf
      model.r model.ef model.eπ coeff')
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    (hFam : dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY
      (some (fun e' => e' = e)))
    (hGamma : ∀ t : SquareZeroLiftingTest p b,
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ
        (witnesses t).j (models t.T t.g).π (witnesses t).π' (witnesses t).sq
        (models t.T t.g).r (witnesses t).r' (models t.T t.g).eπ (witnesses t).eπ'
        (witnesses t).eC)
    (hEval : ∀ t : SquareZeroLiftingTest p b,
      stableMapEvaluateFormula y p q b F hM hU TY t (models t.T t.g) (witnesses t))
     :
    stableMapCotangentComparisonChangeIdealNaturality y p q b F hM hU E TY models witnesses e := by
  intro R _ _ M_mod N_mod _ _ _ _ extE m hi₂ hi₁ ha' hb₂ hb₁ ha'b g h₂' hb₂' γ₂
  let extE' := extE.pushout m
  let toPush := extE.toPushout m
  let S : Scheme.{u} := Spec (CommRingCat.of A)
  let T_over : Over S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R)))
  let _ : IsAffine T_over.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₁' := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let t₂ : SquareZeroLiftingTest p b :=
    { T := T_over, affineT := inferInstance, g := g,
      T' := Spec (CommRingCat.of extE.Ring), affineT' := inferInstance,
      i := i₂, hi := hi₂, b' := b₂', hbT := hb₂, h' := h₂', hb' := hb₂', γ := γ₂ }
  let model := models t₂.T t₂.g
  let hf₂ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm)
  let hf₁ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) hb₁.symm)
  let hf₂' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂') := hf₂
  let hf₁' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁') := hf₁
  obtain ⟨φ, hφ⟩ := exists_pushoutCoefficientMap extE m y model.X model.π model.f ha' hf₂' hf₁'
  refine ⟨exists_pushoutLiftCompat y p q b F hM hU TY models witnesses
    t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b hGamma hEval, φ, φ, HEq.rfl, hφ, ?_⟩
  exact pushoutCohomComm_of_coefficients y p q b F hM hU E TY models witnesses e
    t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b φ hFam
    (pushoutChartCoefficientSquare y p q b F hM hU TY hTY models witnesses hCoeff
      extE extE' toPush m hi₂ hi₁ ha' hb₂ hb₁ ha'b g h₂' hb₂' γ₂ φ hφ)

end HodgeAtoms.Stack
