module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_lift_of_cech_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_lift_change_localization

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The Čech obstruction and lift action on affine problems over the base give the
Behrend–Fantechi lift conditions for the underlying affine square-zero diagrams. -/
@[blueprint "stable_map_cech_comparison_bf_lift_conditions"]
theorem stableMapCechComparisonBfLiftConditions
    {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y)) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    ∀ (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY)
    (hBase : Nonempty (Cell(moduli.X, schemeStack S; p.vcomp b, moduli.toBase)))
    (hCompare : ∀ t : SquareZeroLiftingTest p b,
      ∃ hJ : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
          (comparisonIdeal t.i),
        stableMapCotangentComparisonAt p q F S y hM hB hU hp I E φ TY
          t.i t.hi t.b' t.g.left t.h' t.γ
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1)),
      ∀ (T T' : Scheme.{0}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ moduli.X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q))
        [HasDerivedCategory.{1} (Modules Y)]
        [HasDerivedCategory.{1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := moduli.X) (X' := schemeStack T) g hM (SDM T)
      let e := (bfSquareZeroCotangentModel hM hB i p hp g h' γ I C).choose
      bfSquareZeroLiftConditions hM.isAlgebraicStack hB i hi p hp g h' γ I C Bpres AΔ
        (F.map φ ≫ e.hom) := by
  intro U π e_obs hBase hCompare T T' i hAffT hAffT' hi g h' γ Y₀ q₀ D₀ C Bpres AΔ
  obtain ⟨baseCell⟩ := hBase
  obtain ⟨b', hb'Eq, _⟩ := schemeStackHom_representation (h'.vcomp b)
  obtain ⟨sT, hsTEq, _⟩ := schemeStackHom_representation (g.vcomp moduli.toBase)
  have hbT : i ≫ b' = sT := by
    have hcell : Cell(schemeStack T, schemeStack S;
        schemeStackMap (i ≫ b'), schemeStackMap sT) :=
      eqToIso (schemeStackMap_comp_eq i b') ≪≫
        eqToIso (congrArg (fun u => (schemeStackMap i).vcomp u) hb'Eq.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap i) h' b).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) γ.symm b ≪≫
        Pseudofunctor.StrongTrans.associator g p b ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g baseCell ≪≫
        eqToIso hsTEq
    have hpt := hom_eq (yoneda.obj S) (T := T)
      ((hcell.hom.as.app ⟨Opposite.op T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (𝟙 T))))
    change 𝟙 T ≫ (i ≫ b') = 𝟙 T ≫ sT at hpt
    simpa only [Category.id_comp] using hpt
  let TOv : Over S := Over.mk sT
  let gOv : StackOver.Hom (schemeOverStack TOv) moduli :=
    Over.homMk g (by
      change g.vcomp moduli.toBase =
        (schemeStackMap sT).vcomp
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
      have h0 : (schemeStackMap sT).vcomp
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
          schemeStackMap sT :=
        stackInGroupoidsCategory.comp_id (schemeStackMap sT)
      rw [h0, hsTEq])
  let t : SquareZeroLiftingTest p b :=
    { T := TOv
      affineT := hAffT
      g := gOv
      T' := T'
      affineT' := hAffT'
      i := i
      hi := hi
      b' := b'
      hbT := hbT
      h' := h'
      hb' := eqToIso hb'Eq
      γ := γ }
  obtain ⟨hJ, hComp⟩ := hCompare t
  have hAmbient := bfLiftOfCechTest y p q b F hM hB hU hp I E φ TY e_obs t hJ hComp C Bpres AΔ
  let hYamb : HasDerivedCategory.{1} (Modules Y₀) := inferInstance
  let hTamb : HasDerivedCategory.{1} (Modules (schemeStack T)) := inferInstance
  intro instY instT
  exact @bfLiftChangeLocalization moduli.X B p hM hB hp I E φ T T' i hAffT hAffT' hi g h' γ
    hYamb hTamb C Bpres AΔ hAmbient instY instT

end HodgeAtoms.Stack
