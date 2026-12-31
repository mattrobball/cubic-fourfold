module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_subcomplex_retract

/-!
# The isomorphism of a weight summand with the weight subbundle complex

Given an equivariant vector bundle presentation `V` of `K`, a splitting `(Kχ, incl, retract)` of
the derived weight projector `e_χ`, and the weight-projector identity on the presented complex,
the weight-`χ` subbundle complex of `V` represents `Kχ`, compatibly with the inclusion into `V`.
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

/-- If the presentation isomorphism carries the derived weight projector `e_χ` to the termwise
projector cochain map on `V.complex`, then the weight-`χ` subbundle complex of `V` represents
any `χ`-summand `Kχ`, compatibly with the inclusion into `V`. -/
theorem EquivariantVectorBundlePresentation.exists_weightSubbundleIso_of_projector_eq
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
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (Kχ : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (incl : Kχ ⟶ K) (retract : K ⟶ Kχ)
    (hincl : incl ≫ retract = 𝟙 Kχ)
    (hretr : retract ≫ incl = derivedWeightProjector r Y hY K desc χ)
    (hproj : ∃ P : V.complex ⟶ V.complex,
      (∀ n : ℤ, P.f n =
        moduleWeightProjector r Y hY (V.complex.X n) (V.quasicoherent n) (V.lin n) χ) ∧
      V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv =
        DerivedCategory.Q.map P) :
    ∃ e : DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ Kχ,
      e.hom ≫ incl = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom := by
  classical
  obtain ⟨P, hP, hproj⟩ := hproj
  obtain ⟨P₀, retr, hP₀, hcomp, hcomp'⟩ := V.exists_weightSubbundleRetract χ
  have hPP₀ : P = P₀ := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [hP n, hP₀ n]
  have hproj₀ : V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv =
      DerivedCategory.Q.map P₀ := by
    rw [← hPP₀]
    exact hproj
  have hιP₀ : V.weightSubbundleInclusion χ ≫ P₀ = V.weightSubbundleInclusion χ := by
    rw [← hcomp', ← Category.assoc, hcomp, Category.id_comp]
  have hQmap : ∀ {A B C : CochainComplex
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ}
      (f : A ⟶ B) (g : B ⟶ C),
      DerivedCategory.Q.map f ≫ DerivedCategory.Q.map g = DerivedCategory.Q.map (f ≫ g) :=
    fun f g => (CategoryTheory.Functor.map_comp _ _ _).symm
  let e : DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ Kχ :=
    { hom := DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫ retract
      inv := incl ≫ V.iso.inv ≫ DerivedCategory.Q.map retr
      hom_inv_id := by
        calc (DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫ retract) ≫
              (incl ≫ V.iso.inv ≫ DerivedCategory.Q.map retr)
            = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫
                (retract ≫ incl) ≫ V.iso.inv ≫ DerivedCategory.Q.map retr := by
                simp only [Category.assoc]
          _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
                (V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv) ≫
                DerivedCategory.Q.map retr := by
                rw [hretr]
                simp only [Category.assoc]
          _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
                (DerivedCategory.Q.map P₀ ≫ DerivedCategory.Q.map retr) := by
                rw [hproj₀]
          _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
                DerivedCategory.Q.map (P₀ ≫ retr) := by
                rw [hQmap P₀ retr]
          _ = DerivedCategory.Q.map
                (V.weightSubbundleInclusion χ ≫ P₀ ≫ retr) := by
                rw [hQmap (V.weightSubbundleInclusion χ) (P₀ ≫ retr)]
          _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ ≫ retr) := by
                rw [← Category.assoc, hιP₀]
          _ = 𝟙 (DerivedCategory.Q.obj (V.weightSubbundleComplex χ)) := by
                rw [hcomp, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        calc (incl ≫ V.iso.inv ≫ DerivedCategory.Q.map retr) ≫
              (DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫ retract)
            = incl ≫ V.iso.inv ≫
                (DerivedCategory.Q.map retr ≫
                  DerivedCategory.Q.map (V.weightSubbundleInclusion χ)) ≫
                V.iso.hom ≫ retract := by
                simp only [Category.assoc]
          _ = incl ≫ V.iso.inv ≫
                DerivedCategory.Q.map (retr ≫ V.weightSubbundleInclusion χ) ≫
                V.iso.hom ≫ retract := by
                rw [hQmap retr (V.weightSubbundleInclusion χ)]
          _ = incl ≫ V.iso.inv ≫ DerivedCategory.Q.map P₀ ≫ V.iso.hom ≫ retract := by
                rw [hcomp']
          _ = incl ≫ V.iso.inv ≫
                (V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv) ≫
                V.iso.hom ≫ retract := by
                rw [hproj₀]
          _ = incl ≫ derivedWeightProjector r Y hY K desc χ ≫ retract := by
                have hgroup : incl ≫ V.iso.inv ≫
                      (V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv) ≫
                      V.iso.hom ≫ retract =
                    incl ≫ (V.iso.inv ≫ V.iso.hom) ≫
                      derivedWeightProjector r Y hY K desc χ ≫
                      (V.iso.inv ≫ V.iso.hom) ≫ retract := by
                  simp only [Category.assoc]
                rw [hgroup]
                simp only [V.iso.inv_hom_id, Category.id_comp]
          _ = incl ≫ (retract ≫ incl) ≫ retract := by
                rw [← hretr]
          _ = (incl ≫ retract) ≫ (incl ≫ retract) := by
                simp only [Category.assoc]
          _ = 𝟙 Kχ := by
                rw [hincl, Category.id_comp] }
  refine ⟨e, ?_⟩
  dsimp only [e]
  calc (DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫ retract) ≫ incl
      = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom ≫
          derivedWeightProjector r Y hY K desc χ := by
          simp only [Category.assoc]
          rw [hretr]
    _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
          (V.iso.hom ≫ derivedWeightProjector r Y hY K desc χ ≫ V.iso.inv) ≫ V.iso.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
          DerivedCategory.Q.map P₀ ≫ V.iso.hom := by
          rw [hproj₀]
    _ = (DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫
          DerivedCategory.Q.map P₀) ≫ V.iso.hom := by
          simp only [Category.assoc]
    _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ ≫ P₀) ≫ V.iso.hom := by
          rw [hQmap (V.weightSubbundleInclusion χ) P₀]
    _ = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom := by
          rw [hιP₀]

end HodgeAtoms
