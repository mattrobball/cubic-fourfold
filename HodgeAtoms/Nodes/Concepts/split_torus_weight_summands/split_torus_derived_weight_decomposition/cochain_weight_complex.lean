module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.moduleWeightSubsheafMap_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors

/-!
# The weight subcomplex retract of an equivariant cochain complex

For any cochain complex `C` of `𝒪_Y`-modules with termwise quasi-coherence and linearizations
for the trivial rank-`r` split torus action, the degreewise image of the weight projector is a
subcomplex `C_χ` of `C`. It is a degreewise retract of `C`, and the reverse composite is the
termwise projector cochain map.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The weight-`χ` subcomplex of a cochain complex `C` with termwise quasi-coherent modules
and linearizations for the trivial split-torus action is a degreewise retract of `C` through
the idempotent weight projector; the inclusion is the degreewise image inclusion, the
retraction is the map through the image, and the reverse composite is the termwise projector
cochain map. -/
theorem cochainWeightComplex_retract_identities {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (C : CochainComplex
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ)
    (hQc : ∀ n : ℤ,
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)))
        (C.X n))
    (lin : ∀ n : ℤ,
      DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
        (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
        (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver S (ULift.{u} (Fin r))).X
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback (trivialDmStackGroupAction
            (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map
            (C.d n (n + 1)))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let Cχ : CochainComplex
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ :=
      CochainComplex.of
        (fun n => moduleWeightSubsheaf r Y hY (C.X n) (hQc n) (lin n) χ)
        (fun n => moduleWeightSubsheafMap r Y hY (hQc n) (hQc (n + 1))
          (lin n) (lin (n + 1)) (C.d n (n + 1)) χ)
        (fun n => by
          apply (cancel_mono (Limits.image.ι
            (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
              (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ))).1
          have h1 := moduleWeightSubsheafMap_comp_ι r Y hY
            (hQc (n + 1)) (hQc (n + 1 + 1))
            (lin (n + 1)) (lin (n + 1 + 1)) (C.d (n + 1) (n + 1 + 1))
            (diff_eq (n + 1)) χ
          have h0 := moduleWeightSubsheafMap_comp_ι r Y hY
            (hQc n) (hQc (n + 1))
            (lin n) (lin (n + 1)) (C.d n (n + 1))
            (diff_eq n) χ
          change (moduleWeightSubsheafMap r Y hY (hQc n) (hQc (n + 1))
                (lin n) (lin (n + 1)) (C.d n (n + 1)) χ ≫
              moduleWeightSubsheafMap r Y hY (hQc (n + 1)) (hQc (n + 1 + 1))
                (lin (n + 1)) (lin (n + 1 + 1)) (C.d (n + 1) (n + 1 + 1)) χ) ≫
              Limits.image.ι (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
                (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ) =
            0 ≫ Limits.image.ι (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
              (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ)
          rw [Category.assoc, h1, ← Category.assoc, h0, Category.assoc,
            C.d_comp_d, comp_zero, zero_comp])
    ∃ (incl : Cχ ⟶ C) (retr : C ⟶ Cχ) (P : C ⟶ C),
      (∀ n : ℤ, P.f n =
        moduleWeightProjector r Y hY (C.X n) (hQc n) (lin n) χ) ∧
      (∀ n : ℤ, incl.f n =
        Limits.image.ι
          (moduleWeightProjector r Y hY (C.X n) (hQc n) (lin n) χ)) ∧
      (∀ n : ℤ, Cχ.X n =
        moduleWeightSubsheaf r Y hY (C.X n) (hQc n) (lin n) χ) ∧
      (∀ n : ℤ, Cχ.d n (n + 1) =
        moduleWeightSubsheafMap r Y hY (hQc n) (hQc (n + 1))
          (lin n) (lin (n + 1)) (C.d n (n + 1)) χ) ∧
      incl ≫ retr = 𝟙 Cχ ∧
      retr ≫ incl = P := by
  classical
  let Cχ : CochainComplex
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ :=
    CochainComplex.of
      (fun n => moduleWeightSubsheaf r Y hY (C.X n) (hQc n) (lin n) χ)
      (fun n => moduleWeightSubsheafMap r Y hY (hQc n) (hQc (n + 1))
        (lin n) (lin (n + 1)) (C.d n (n + 1)) χ)
      (fun n => by
        apply (cancel_mono (Limits.image.ι
          (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
            (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ))).1
        have h1 := moduleWeightSubsheafMap_comp_ι r Y hY
          (hQc (n + 1)) (hQc (n + 1 + 1))
          (lin (n + 1)) (lin (n + 1 + 1)) (C.d (n + 1) (n + 1 + 1))
          (diff_eq (n + 1)) χ
        have h0 := moduleWeightSubsheafMap_comp_ι r Y hY
          (hQc n) (hQc (n + 1))
          (lin n) (lin (n + 1)) (C.d n (n + 1))
          (diff_eq n) χ
        change (moduleWeightSubsheafMap r Y hY (hQc n) (hQc (n + 1))
              (lin n) (lin (n + 1)) (C.d n (n + 1)) χ ≫
            moduleWeightSubsheafMap r Y hY (hQc (n + 1)) (hQc (n + 1 + 1))
              (lin (n + 1)) (lin (n + 1 + 1)) (C.d (n + 1) (n + 1 + 1)) χ) ≫
            Limits.image.ι (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
              (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ) =
          0 ≫ Limits.image.ι (moduleWeightProjector r Y hY (C.X (n + 1 + 1))
            (hQc (n + 1 + 1)) (lin (n + 1 + 1)) χ)
        rw [Category.assoc, h1, ← Category.assoc, h0, Category.assoc,
          C.d_comp_d, comp_zero, zero_comp])
  let p : ∀ n : ℤ, C.X n ⟶ C.X n := fun n =>
    moduleWeightProjector r Y hY (C.X n) (hQc n) (lin n) χ
  have hfac : ∀ n : ℤ, Limits.factorThruImage (p n) ≫ Limits.image.ι (p n) = p n :=
    fun n => Limits.image.fac (p n)
  have hsplit : ∀ n : ℤ,
      Limits.image.ι (p n) ≫ Limits.factorThruImage (p n) = 𝟙 (Limits.image (p n)) := by
    intro n
    have hidem : p n ≫ p n = p n :=
      (splitTorus_moduleWeightProjectors r Y hY).1 (C.X n) (hQc n) (lin n) χ
    have h1 : (Limits.image.ι (p n) ≫ Limits.factorThruImage (p n)) ≫ Limits.image.ι (p n) =
        Limits.image.ι (p n) := by
      apply (cancel_epi (Limits.factorThruImage (p n))).1
      have hcalc : (Limits.factorThruImage (p n) ≫ Limits.image.ι (p n)) ≫
          (Limits.factorThruImage (p n) ≫ Limits.image.ι (p n)) =
          Limits.factorThruImage (p n) ≫ Limits.image.ι (p n) := by
        rw [hfac n, hidem]
      simpa only [Category.assoc] using hcalc
    exact (cancel_mono (Limits.image.ι (p n))).1 h1
  have hpfac : ∀ n : ℤ,
      p n ≫ Limits.factorThruImage (p n) = Limits.factorThruImage (p n) := by
    intro n
    calc p n ≫ Limits.factorThruImage (p n)
        = (Limits.factorThruImage (p n) ≫ Limits.image.ι (p n)) ≫
            Limits.factorThruImage (p n) := by rw [hfac n]
      _ = Limits.factorThruImage (p n) ≫
            (Limits.image.ι (p n) ≫ Limits.factorThruImage (p n)) := by
          simp only [Category.assoc]
      _ = Limits.factorThruImage (p n) := by rw [hsplit n, Category.comp_id]
  have hnat : ∀ n : ℤ, p n ≫ C.d n (n + 1) = C.d n (n + 1) ≫ p (n + 1) := by
    intro n
    exact ((splitTorus_moduleWeightProjectors r Y hY).2.2.1
      (hQc n) (hQc (n + 1)) (lin n) (lin (n + 1)) (C.d n (n + 1))
      (diff_eq n) χ).symm
  let P : C ⟶ C :=
    { f := p
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        exact hnat i }
  let incl : Cχ ⟶ C :=
    { f := fun n => Limits.image.ι (p n)
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        dsimp only [Cχ]
        rw [CochainComplex.of_d]
        exact (moduleWeightSubsheafMap_comp_ι r Y hY
          (hQc i) (hQc (i + 1)) (lin i) (lin (i + 1)) (C.d i (i + 1))
          (diff_eq i) χ).symm }
  let retr : C ⟶ Cχ :=
    { f := fun n => Limits.factorThruImage (p n)
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        dsimp only [Cχ]
        rw [CochainComplex.of_d]
        dsimp only [moduleWeightSubsheafMap]
        change Limits.factorThruImage (p i) ≫
            (Limits.image.ι (p i) ≫ C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1))) =
          C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1))
        calc Limits.factorThruImage (p i) ≫
              (Limits.image.ι (p i) ≫ C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)))
            = (Limits.factorThruImage (p i) ≫ Limits.image.ι (p i)) ≫
                C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                simp only [Category.assoc]
          _ = p i ≫ C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                rw [hfac i]
          _ = (p i ≫ C.d i (i + 1)) ≫ Limits.factorThruImage (p (i + 1)) := by
                simp only [Category.assoc]
          _ = (C.d i (i + 1) ≫ p (i + 1)) ≫ Limits.factorThruImage (p (i + 1)) := by
                rw [hnat i]
          _ = C.d i (i + 1) ≫
                (p (i + 1) ≫ Limits.factorThruImage (p (i + 1))) := by
                simp only [Category.assoc]
          _ = C.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                rw [hpfac (i + 1)] }
  refine ⟨incl, retr, P, fun n => rfl, fun n => rfl, fun n => rfl, fun n => ?_, ?_, ?_⟩
  · dsimp only [Cχ]
    rw [CochainComplex.of_d]
  · apply HomologicalComplex.hom_ext
    intro n
    dsimp only [incl, retr]
    exact hsplit n
  · apply HomologicalComplex.hom_ext
    intro n
    dsimp only [retr, incl, P]
    exact hfac n

end HodgeAtoms
