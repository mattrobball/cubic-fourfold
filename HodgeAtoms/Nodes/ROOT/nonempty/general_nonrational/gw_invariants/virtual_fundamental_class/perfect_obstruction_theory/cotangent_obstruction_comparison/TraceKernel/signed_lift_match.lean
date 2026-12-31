module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_lift_match
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.signed_contraction
public noncomputable section
namespace HodgeAtoms.Stack
universe u v w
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


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] HasDerivedCategory.standard
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

open HodgeAtoms.Nodes.«def».c.square_zero_thickening
local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
variable {S T T' Y : Scheme.{0}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{0}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
  dmDerivedPullbackCompIso dmEtaleDerivedTwoMorphism
set_option cleanup.letToHave false

set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false
include hi square flat in
/-- A contraction of a negative boundary on the curve model is the fixed-source obstruction, if local splittings of the
sequence before tensoring have the prescribed differences on an affine chart cover. -/
theorem traceKernel_signed_lift_match
    {Z T₀ P : StackInGroupoids.{0}} (hY : IsDeligneMumford Z)
    (hT : IsDeligneMumford T₀) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Z) (πP : StackInGroupoids.Hom P T₀)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Z) (J : DifferentialStackModules T₀)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Z])) Ω) :
    let A := (ihom Ω).obj (𝟙_ (DifferentialStackModules Z))
    ∀ (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Z])) A)
    (x : dmCohomGroup hY hT hP fP πP A J 1),
    letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
    let F := (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i b' q X π f hf)
    ∀ (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r A J) ≅ F),
    let hX := algebraicSpace_isDeligneMumford X
    let RX := Ret[ofAlgSpace X]
    let B := ringCatSheaf RX
    let M := dmModulePullbackObj hY hP fP A ⊗ dmModulePullbackObj hT hP πP J
    let g := inducedEtaleRingedToposMorphism r hP hX
    let G := modulePullback (Ret[P]) RX g
    let L := dmStackDerivedPullback r hP hX
    let u := (pullback_symmetric_monoidal (Ret[P]) RX g).toLaxMonoidal.ε
    let C := DifferentialStackModules (ofAlgSpace X)
    let f₂ := r.vcomp fP
    let g₂ := inducedEtaleRingedToposMorphism f₂ hY hX
    let G₂ := modulePullback (Ret[Z]) RX g₂
    let D := G₂.obj A
    let L₂ := dmStackDerivedPullback f₂ hY hX
    let S := DerivedCategory.singleFunctor (DifferentialStackModules Z) 0
    let R := DerivedCategory.singleFunctor C (-1)
    let sh := ((DerivedCategory.singleFunctors C).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
    letI := modulePullbackMonoidal (Ret[Z]) RX g₂
    letI : L₂.Braided := pullback_symmetric_monoidal _ _ g₂
    letI := (traceKernel_single_pairing (X := Z) Ω hΩ hA).choose
    letI := L₂.mapExactPairing (S.obj A) (S.obj Ω)
    ∀ {f₁ : StackInGroupoids.Hom (ofAlgSpace X) Z}
      (κ : (show (ofAlgSpace X).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from f₁) ≅ f₂),
    let Y₀ := dmModulePullbackObj hY hX f₁ Ω
    let a := (etaleModuleTwoIso κ hY hX).app Ω
    ∀ {I₀ U₀ : C} (l : I₀ ⟶ U₀) (p : U₀ ⟶ Y₀) (hz : l ≫ p = 0)
      (hD : (ShortComplex.mk l p hz).ShortExact)
      (hW : _root_.Flat.{1} RX D) (n : L₂.obj (S.obj Ω) ⟶ R.obj I₀)
      (c₀ : G.obj M ≅ D ⊗ I₀),
      (dmEtaleDerivedTwoMorphism hY hX κ).hom.app (S.obj Ω) ≫ n =
        -(ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f₁ hY hX) 0 Ω ≫
          hD.singleδ ≫ sh.app I₀) →
      u ≫ L.map x ≫ ringedToposSinglePullbackComparison g (-1) M ≫ R.map c₀.hom =
        η_ (L₂.obj (S.obj A)) (L₂.obj (S.obj Ω)) ≫
          (ringedToposSinglePullbackComparison g₂ 0 A ⊗ₘ n) ≫
          (flatSingleTensorComparison RX D hW (-1)).choose_spec.choose.hom.app I₀ →
    (∀ (pa : ExactPairing A Ω), @ExactPairing.evaluation _ _ _ A Ω pa = (ihom.ev Ω).app (𝟙_ _) →
    letI := pa
    letI := G₂.mapExactPairing A Ω
    letI : ExactPairing D Y₀ := exactPairingCongrRight a
    let c := -c₀
    ∀ (h₀ : D ◁ l ≫ D ◁ p = 0)
      (_hE : (ShortComplex.mk (D ◁ l) (D ◁ p) h₀).ShortExact),
    let K := etaleTopology (ofAlgSpace X).toSchPseudofunctor
    let ι := inducedFunctor (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
    letI := schemeChartsDense X
    let R := ι.sheafPushforwardContinuous AddCommGrpCat.{1} (Et X) K
    letI : R.Additive := R.additive_of_preserves_binary_products
    let E := ((ShortComplex.mk (c.hom ≫ D ◁ l) (D ◁ p)
      ((Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) h₀).trans comp_zero))).map
        (SheafOfModules.toSheaf B)).map R
    ∀ (e₀ : E.X₁ ≅ F), HEq e₀ e →
    let a : F ⟶ E.X₂ := e₀.inv ≫ E.f
    let H := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    ∃ (V : FormalCoproduct.{1} (Charts X))
      (_hV : (Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U)
      (s : ∀ k, H.sheaf.obj.obj (op (V.obj k)))
      (t : ∀ k, Y₀.over (V.obj k).object ⟶ U₀.over (V.obj k).object),
    (∀ k, t k ≫ p.over (V.obj k).object = 𝟙 _) ∧
    let y : ∀ k, E.X₂.obj.obj (op (V.obj k)) := fun k =>
      (exists_localHom_sections D Y₀).choose U₀ (V.obj k).object (t k)
    (∀ (k k' : V.I) (U : Charts X) (m : U ⟶ V.obj k) (n : U ⟶ V.obj k')
      (v : F.obj.obj (op U)),
      abelianSheafToGrpSheafObjEquiv F (op U) (.ofAdd v) •
        H.sheaf.obj.map n.op (s k') = H.sheaf.obj.map m.op (s k) →
      a.hom.app (op U) v = E.X₂.obj.map n.op (y k') - E.X₂.obj.map m.op (y k))) →
    dmCohomClassInFixedSource hY hT hP fP πP X r A J e 1 x =
      fixedSourceObstructionClass i hi b' q j π π' square flat f hf := by
  intro A hA x F e hX RX B M g G L u C f₂ g₂ G₂ D L₂ S R sh f₁ κ Y₀ a I₀ U₀ l p hz hD hW n c₀ hn hx lifts
  have hs := traceKernel_signed_contraction hY hX κ Ω hΩ hA hW l p hz hD n c₀.hom
    u (L.map x) (ringedToposSinglePullbackComparison g (-1) M) hn hx
  refine hs.elim fun pa hpa => hpa.2.elim fun h₀ hshort => hshort.elim fun hN hb => ?_
  letI := modulePullbackMonoidal (Ret[Z]) RX g₂
  letI := pa
  letI := G₂.mapExactPairing A Ω
  letI : ExactPairing D Y₀ := exactPairingCongrRight a
  exact traceKernel_tensor_lift_match i hi b' q j π π' square flat f hf hY hT hP fP πP r A J x e
    (-c₀) l p h₀ hN hb (lifts pa hpa.1 h₀ hN)

end HodgeAtoms.Stack
