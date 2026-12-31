module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource.api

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

/-- Compatibility of the chart identifications with the tensor map induced by α. -/
def dmChartCoefficientSquare
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) {J J' : DifferentialStackModules T} (α : J ⟶ J')
    {F F' : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (e' : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J') ≅ F')
    (φ : F ⟶ F') : Prop :=
  letI := schemeChartsDense X
  ((inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
            Q.object)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
          (etaleTopology (ofAlgSpace X).toSchPseudofunctor)).map
        ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))).map
          ((modulePullback (structureSheafCommRing P.toSchPseudofunctor)
              (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism v hP (algebraicSpace_isDeligneMumford X))).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α))) ≫ e'.hom = e.hom ≫ φ

/-- A coefficient square transports the family law to fixed-source cohomology. -/
theorem dmCohomClassInFixedSource_family_map
    {S : Scheme.{u}} {moduli : StackOver S} {U Y : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y)
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (E : Der moduli.X) (A : Modules Y)
    (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A)
    (he : dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A
      (some (fun e' => e' = e)))
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (J K : Modules (schemeStack T.left))
    (hJ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T.left).toSchPseudofunctor)) J)
    (hK : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T.left).toSchPseudofunctor)) K)
    (α : J ⟶ K) (X : AlgSpace.{u})
    (v : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack π g.left))
    {G G' : Sheaf (Et X) AddCommGrpCat.{u + 1}} (φ : G ⟶ G') :
    let hT := SDM T.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let f := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g.left).vcomp F
    let r := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g.left
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∀ (c : (SheafOfModules.toSheaf (O X)).obj
        (dmTensorCoefficientOnSchemeCharts hY hT hP f r X v A J) ≅ G)
      (c' : (SheafOfModules.toSheaf (O X)).obj
        (dmTensorCoefficientOnSchemeCharts hY hT hP f r X v A K) ≅ G'),
      dmChartCoefficientSquare hY hT hP f r X v A α c c' φ →
      ∀ (n : ℕ) (x : dmExtGroup hM hT g.left E J n),
        dmCohomClassInFixedSource hY hT hP f r X v A K c' n
          (e.equivAt T g K hK n (x ≫
            (DerivedCategory.singleFunctor (Modules (schemeStack T.left)) (-(n : ℤ))).map α)) =
        Sheaf.H.map φ n (dmCohomClassInFixedSource hY hT hP f r X v A J c n
          (e.equivAt T g J hJ n x)) := by
  obtain ⟨e', laws, he'⟩ := he
  change e' = e at he'
  subst e'
  intro hT hP f r c c' hsq n x
  exact (congrArg (dmCohomClassInFixedSource hY hT hP f r X v A K c' n)
    (laws.1 T g J K hJ hK α n x)).trans
      (dmCohomClassInFixedSource_naturality hY hT hP f r X v A
        α c c' φ n (e.equivAt T g J hJ n x) hsq)

/-- A commuting square of chart coefficients gives the two fixed-source
cohomology identities for a family natural in the ideal. -/
theorem pushoutCohomComm_of_coefficients
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁')
    (φ : (SheafOfModules.toSheaf (O (models t₂.T t₂.g).X)).obj
        (fixedSourceChartCoefficientModule t₂.i t₂.b' y (models t₂.T t₂.g).X
          (models t₂.T t₂.g).π (models t₂.T t₂.g).f
          ((models t₂.T t₂.g).hf.trans
            (congrArg (fun u => (models t₂.T t₂.g).π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm))) ⟶
      (SheafOfModules.toSheaf (O (models t₂.T t₂.g).X)).obj
        (fixedSourceChartCoefficientModule i₁ b₁' y (models t₂.T t₂.g).X
          (models t₂.T t₂.g).π (models t₂.T t₂.g).f
          ((models t₂.T t₂.g).hf.trans
            (congrArg (fun u => (models t₂.T t₂.g).π ≫ AlgSpace.ofScheme.map u) hb₁.symm))))
    (he : dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY
      (some (fun e' => e' = e))) :
  (∀ (hb : Cell(schemeStack T₁', schemeStack S;
      ((schemeStackMap a').vcomp t₂.h').vcomp b, schemeStackMap b₁'))
    (γ : Cell(schemeStack t₂.T.left, B;
      t₂.g.left.vcomp p, (schemeStackMap i₁).vcomp ((schemeStackMap a').vcomp t₂.h'))),
  let t₁ : SquareZeroLiftingTest p b :=
    { t₂ with
      T' := T₁', affineT' := ‹IsAffine T₁'›, i := i₁, hi := hi₁, b' := b₁', hbT := hb₁,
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
  dmChartCoefficientSquare (SDM Y) hT hP fP πP model.X model.r TY α coeff₂ coeff₁ φ) →
  stableMapChangeIdealCohomComm y p q b F hM hU E TY models witnesses e
    t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b φ := by
  refine fun hsq => ?_
  let t := pushoutSquareZeroLiftingTest t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b
  let t₁ : SquareZeroLiftingTest p b :=
    { t₂ with
      T' := T₁', affineT' := ‹IsAffine T₁'›, i := i₁, hi := hi₁, b' := b₁', hbT := hb₁,
      h' := (schemeStackMap a').vcomp t₂.h', hb' := t.hb', γ := t.γ }
  let model := models t₂.T t₂.g
  let w₂ := witnesses t₂
  let w₁ := witnesses t₁
  let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let α : comparisonIdeal t₂.i ⟶ comparisonIdeal i₁ := squareZeroIdealChangeMap hi₁ t₂.hi ha'
  let coeff₂ := (SheafOfModules.toSheaf (O model.X)).mapIso w₂.coeffModule
  let coeff₁ := (SheafOfModules.toSheaf (O model.X)).mapIso w₁.coeffModule
  have nat := dmCohomClassInFixedSource_family_map (moduli := moduli) πU F hM hU (SDM Y)
    E TY e he t₂.T t₂.g (comparisonIdeal t₂.i) (comparisonIdeal i₁) w₂.hJ w₁.hJ α
    model.X model.r φ coeff₂ coeff₁ (hsq t.hb' t.γ)
  unfold stableMapChangeIdealCohomComm
  exact ⟨nat 1, nat 0⟩

end HodgeAtoms.Stack
