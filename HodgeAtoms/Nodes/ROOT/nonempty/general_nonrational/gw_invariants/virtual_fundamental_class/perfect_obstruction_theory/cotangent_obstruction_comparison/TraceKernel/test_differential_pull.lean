module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Paste the ordinary single-complex comparison with the projection comparison. -/
theorem traceKernel_single_pull_pasting {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {A B E H K : C} {X Y Z W Q N : D}
    {a : A ⟶ B} {b : B ⟶ K} {d : A ⟶ E} {β : E ⟶ H} {c : H ⟶ K}
    (i : X ≅ L.obj E) {k : X ⟶ Y} {e : Y ⟶ Z} {x : Z ⟶ W} {p : W ⟶ L.obj H}
    {m : L.obj B ⟶ Q} {n : Q ⟶ N} {j : L.obj K ⟶ N}
    (h : a ≫ b = d ≫ β ≫ c)
    (hn : L.map b ≫ j = m ≫ n)
    (hp : i.hom ≫ L.map β = k ≫ e ≫ x ≫ p) :
    L.map a ≫ m ≫ n = L.map d ≫ i.inv ≫ k ≫ e ≫ x ≫ p ≫ L.map c ≫ j := by
  rw [← hn, ← Category.assoc, ← L.map_comp, h, L.map_comp, L.map_comp β,
    Category.assoc, Category.assoc, ← reassoc_of% hp, Iso.inv_hom_id_assoc]

/-- Pasting for the comparison chosen in the definition of the test differential. -/
theorem traceKernel_chosen_curve_pull {U M T : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (g : StackInGroupoids.Hom T M)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (K : Der M) (A : Der U) (B : Der T)
    (s : A ⟶ (dmStackDerivedPullback π hM hU).obj K)
    (x : (dmStackDerivedPullback g hM hT).obj K ⟶ B) :
    let P := twoFibreProductStack π g
    let hP := dmStackFibreProduct_isDeligneMumford π g hU hM hT
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g
    let t : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd π g
    ∀ {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (v : StackInGroupoids.Hom X P),
    let L := dmStackDerivedPullback v hP hX
    let θ : Cell(X, M; (v.vcomp r).vcomp π, (v.vcomp t).vcomp g) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) v r π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v (twoFibreProductComm π g) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) v t g).symm
    let e := (dmDerivedPullbackCompIso π (v.vcomp r) hM hU hX).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hX θ).hom.app K ≫
        (dmDerivedPullbackCompIso g (v.vcomp t) hM hT hX).hom.app K
    let u := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g t).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g)).symm ≪≫
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
    let β := ((dmStackDerivedPullback r hU hP).map s ≫ u.inv.app K) ≫
    (dmStackDerivedPullback t hT hP).map x
    (dmDerivedPullbackCompIso r v hU hP hX).hom.app A ≫ L.map β =
      (dmStackDerivedPullback (v.vcomp r) hU hX).map s ≫ e ≫
      (dmStackDerivedPullback (v.vcomp t) hT hX).map x ≫
      (dmDerivedPullbackCompIso t v hT hP hX).hom.app B := by
  intro P hP r t X hX v L θ e u β
  have hcomp : ∀ {X Y Z : StackInGroupoids.{0}}
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y),
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hX hY hZ f g =
        dmDerivedPullbackCompIso f g hX hY hZ := by
    intro X Y Z hX hY hZ f g
    exact dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
      hX hY hZ f g
  have hp := traceKernel_curve_pull hM hU hT hP hX π g r t v (twoFibreProductComm π g) K A B s x
  simp only [β, u, hcomp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  rw [Category.assoc ((dmStackDerivedPullback r hU hP).map s),
    Category.assoc ((dmDerivedPullbackCompIso π r hM hU hP).inv.app K)
      ((dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g)).hom.app K)
      ((dmDerivedPullbackCompIso g t hM hT hP).hom.app K)]
  exact hp

/-- Pull the defining equation of the degree zero morphism past the two
single-complex comparisons, with a prescribed factorization on the model. -/
theorem traceKernel_zero_map_pull {Y U P T X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford T) (hX : IsDeligneMumford X)
    (F : StackInGroupoids.Hom U Y) (r : StackInGroupoids.Hom P U)
    (t : StackInGroupoids.Hom P T) (v : StackInGroupoids.Hom X P)
    (Ω : Modules Y) (J : Modules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let f := r.vcomp F
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω)
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let B := (DerivedCategory.singleFunctor (Modules T) 0).obj J
    let L := dmStackDerivedPullback v hP hX
    let G := inducedEtaleRingedToposMorphism v hP hX
    let d := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
        (dmStackDerivedPullback r hU hP).map (ringedToposSinglePullbackComparison
          (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)
    ∀ (β : (dmStackDerivedPullback r hU hP).obj A ⟶ (dmStackDerivedPullback t hT hP).obj B)
      {E H : Der X}
      (k : (dmStackDerivedPullback (v.vcomp r) hU hX).obj A ⟶ E) (e : E ⟶ H)
      (x : H ⟶ (dmStackDerivedPullback (v.vcomp t) hT hX).obj B),
      (dmDerivedPullbackCompIso r v hU hP hX).hom.app A ≫ L.map β =
        k ≫ e ≫ x ≫ (dmDerivedPullbackCompIso t v hT hP hX).hom.app B →
    let φ := (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose
    L.map (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 Ω) ≫
      ringedToposSinglePullbackComparison G 0 (dmModulePullbackObj hY hP f Ω) ≫
      (DerivedCategory.singleFunctor (Modules X) 0).map ((modulePullback _ _ G).map φ) =
    L.map d ≫ (dmDerivedPullbackCompIso r v hU hP hX).inv.app A ≫
      k ≫ e ≫ x ≫ (dmDerivedPullbackCompIso t v hT hP hX).hom.app B ≫
      L.map (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) 0 J) ≫
      ringedToposSinglePullbackComparison G 0 (dmModulePullbackObj hT hP t J) := by
  intro f A D B L G d β E H k e x hp φ
  refine traceKernel_single_pull_pasting L ((dmDerivedPullbackCompIso r v hU hP hX).app A)
    (β := β) (d := d) (b := (DerivedCategory.singleFunctor (Modules P) 0).map φ)
    (k := k) (e := e) (x := x) (p := (dmDerivedPullbackCompIso t v hT hP hX).hom.app B)
    ?_ ?_ hp
  · exact (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose_spec
  · exact ringedToposSinglePullbackComparison_naturality G 0 φ

end HodgeAtoms.Stack
