module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors

/-!
# The retraction onto the weight subbundle complex

For an equivariant vector bundle presentation `V` and a character `χ`, the weight subbundle
complex `V.weightSubbundleComplex χ` is a retract of `V.complex` degreewise through the
idempotent weight projector `e_χ`. The retraction is the degreewise map through the image, and
the composite in the other order is the termwise projector cochain map.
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

/-- The weight subbundle complex `V.weightSubbundleComplex χ` is a degreewise retract of
`V.complex` through the idempotent weight projector `e_χ`; the retraction is given degreewise
by the map through the image, and the reverse composite is the termwise projector cochain
map. -/
theorem EquivariantVectorBundlePresentation.exists_weightSubbundleRetract
    {S : Scheme.{u}} {r : ℕ}
    {Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    {desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))}
    (V : EquivariantVectorBundlePresentation hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ∃ (P : V.complex ⟶ V.complex)
      (retr : V.complex ⟶ V.weightSubbundleComplex χ),
      (∀ n : ℤ, P.f n =
        moduleWeightProjector r Y hY (V.complex.X n) (V.quasicoherent n) (V.lin n) χ) ∧
      V.weightSubbundleInclusion χ ≫ retr = 𝟙 (V.weightSubbundleComplex χ) ∧
      retr ≫ V.weightSubbundleInclusion χ = P := by
  classical
  let p : ∀ n : ℤ, V.complex.X n ⟶ V.complex.X n := fun n =>
    moduleWeightProjector r Y hY (V.complex.X n) (V.quasicoherent n) (V.lin n) χ
  have hfac : ∀ n : ℤ,
      Limits.factorThruImage (p n) ≫ Limits.image.ι (p n) = p n :=
    fun n => Limits.image.fac (p n)
  have hsplit : ∀ n : ℤ,
      Limits.image.ι (p n) ≫ Limits.factorThruImage (p n) = 𝟙 (Limits.image (p n)) := by
    intro n
    have hidem : p n ≫ p n = p n :=
      (splitTorus_moduleWeightProjectors r Y hY).1 (V.complex.X n) (V.quasicoherent n)
        (V.lin n) χ
    have h1 : (Limits.image.ι (p n) ≫ Limits.factorThruImage (p n)) ≫ Limits.image.ι (p n) =
        Limits.image.ι (p n) := by
      apply (cancel_epi (Limits.factorThruImage (p n))).1
      have hcalc : (Limits.factorThruImage (p n) ≫ Limits.image.ι (p n)) ≫
          (Limits.factorThruImage (p n) ≫ Limits.image.ι (p n)) =
          Limits.factorThruImage (p n) ≫ Limits.image.ι (p n) := by
        rw [hfac n, hidem]
      have hcalc' : Limits.factorThruImage (p n) ≫
          (Limits.image.ι (p n) ≫ Limits.factorThruImage (p n)) ≫ Limits.image.ι (p n) =
          Limits.factorThruImage (p n) ≫ Limits.image.ι (p n) := by
        simpa only [Category.assoc] using hcalc
      exact hcalc'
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
  have hnat : ∀ n : ℤ,
      p n ≫ V.complex.d n (n + 1) = V.complex.d n (n + 1) ≫ p (n + 1) := by
    intro n
    exact ((splitTorus_moduleWeightProjectors r Y hY).2.2.1
      (V.quasicoherent n) (V.quasicoherent (n + 1))
      (V.lin n) (V.lin (n + 1)) (V.complex.d n (n + 1))
      (V.diff_equivariant n) χ).symm
  let P : V.complex ⟶ V.complex :=
    { f := p
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        exact hnat i }
  let retr : V.complex ⟶ V.weightSubbundleComplex χ :=
    { f := fun n => Limits.factorThruImage (p n)
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        dsimp only [EquivariantVectorBundlePresentation.weightSubbundleComplex]
        rw [CochainComplex.of_d]
        change Limits.factorThruImage (p i) ≫
            moduleWeightSubsheafMap r Y hY (V.quasicoherent i) (V.quasicoherent (i + 1))
              (V.lin i) (V.lin (i + 1)) (V.complex.d i (i + 1)) χ =
          V.complex.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1))
        dsimp only [moduleWeightSubsheafMap]
        change Limits.factorThruImage (p i) ≫
            (Limits.image.ι (p i) ≫ V.complex.d i (i + 1) ≫
              Limits.factorThruImage (p (i + 1))) =
          V.complex.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1))
        calc Limits.factorThruImage (p i) ≫
              (Limits.image.ι (p i) ≫ V.complex.d i (i + 1) ≫
                Limits.factorThruImage (p (i + 1)))
            = (Limits.factorThruImage (p i) ≫ Limits.image.ι (p i)) ≫
                V.complex.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                simp only [Category.assoc]
          _ = p i ≫ V.complex.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                rw [hfac i]
          _ = (p i ≫ V.complex.d i (i + 1)) ≫ Limits.factorThruImage (p (i + 1)) := by
                simp only [Category.assoc]
          _ = (V.complex.d i (i + 1) ≫ p (i + 1)) ≫
                Limits.factorThruImage (p (i + 1)) := by rw [hnat i]
          _ = V.complex.d i (i + 1) ≫
                (p (i + 1) ≫ Limits.factorThruImage (p (i + 1))) := by
                simp only [Category.assoc]
          _ = V.complex.d i (i + 1) ≫ Limits.factorThruImage (p (i + 1)) := by
                rw [hpfac (i + 1)] }
  refine ⟨P, retr, fun n => rfl, ?_, ?_⟩
  · apply HomologicalComplex.hom_ext
    intro n
    dsimp only [retr]
    change Limits.image.ι (p n) ≫ Limits.factorThruImage (p n) = 𝟙 (Limits.image (p n))
    exact hsplit n
  · apply HomologicalComplex.hom_ext
    intro n
    dsimp only [retr, P]
    exact hfac n

end HodgeAtoms
