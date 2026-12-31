module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lift_match.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.boundary_kernel_iso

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

include hi square flat in
/-- A connecting class on the curve model which is the boundary along coevaluation of a
tensored short exact sequence is the fixed-source obstruction, if local splittings of the
sequence before tensoring have the prescribed differences on an affine chart cover. -/
theorem traceKernel_tensor_lift_match
    {Z T₀ P : StackInGroupoids.{0}} (hY : IsDeligneMumford Z)
    (hT : IsDeligneMumford T₀) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Z) (πP : StackInGroupoids.Hom P T₀)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Z) (J : DifferentialStackModules T₀)
    (x : dmCohomGroup hY hT hP fP πP A J 1) :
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
    let z := (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫ u ≫ L.map x ≫
      ringedToposSinglePullbackComparison g (-1) M
    let C := DifferentialStackModules (ofAlgSpace X)
    ∀ {D Y₀ I₀ U₀ : C} [ExactPairing D Y₀] (c : G.obj M ≅ D ⊗ I₀) (l : I₀ ⟶ U₀) (p : U₀ ⟶ Y₀)
      (h₀ : D ◁ l ≫ D ◁ p = 0)
      (hE : (ShortComplex.mk (D ◁ l) (D ◁ p) h₀).ShortExact),
    z ≫ (DerivedCategory.singleFunctor C (-1)).map c.hom =
      ((DerivedCategory.singleFunctor C 0).map (η_ D Y₀) ≫ hE.singleδ) ≫
        ((DerivedCategory.singleFunctors C).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app (D ⊗ I₀) →
    let K := etaleTopology (ofAlgSpace X).toSchPseudofunctor
    let ι := inducedFunctor (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
    letI := schemeChartsDense X
    let R := ι.sheafPushforwardContinuous AddCommGrpCat.{1} (Et X) K
    letI : R.Additive := R.additive_of_preserves_binary_products
    let E := ((ShortComplex.mk (c.hom ≫ D ◁ l) (D ◁ p)
      ((Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) h₀).trans comp_zero))).map
        (SheafOfModules.toSheaf B)).map R
    (∀ (e₀ : E.X₁ ≅ F), HEq e₀ e →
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
  refine fun e {D Y₀ I₀ U₀} hDY c l p h₀ hE hz lifts => ?_
  obtain ⟨h₁, hD, hx⟩ :=
    traceKernel_boundary_kernel_iso c (D ◁ l) (D ◁ p) h₀ hE (η_ D Y₀) _ hz
  refine dmCohomClassInFixedSource_eq_obstruction_of_lifts i hi b' q j π π' square flat f hf
    hY hT hP fP πP r A J x e _ _ h₁ hD (η_ D Y₀) hx fun e₀ he₀ => ?_
  obtain ⟨V, hV, s, t, ht, hd⟩ := lifts e₀ he₀
  exact ⟨V, hV, s, _, fun k => localHom_sections_splitting D Y₀ p _ (t k) (ht k), hd⟩

end HodgeAtoms.Stack
