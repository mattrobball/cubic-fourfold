module
import TauCeti.Algebra.Homology.HomologicalComplex.Double

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.evaluation_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.singleEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_five.arrows.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_five.postcomp
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex

public section
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
namespace HodgeAtoms.Stack
universe u w
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The signed dual of an identity disk is acyclic. -/
theorem dualEvaluation_disk_acyclic (N : SheafOfModules.{u} (ringCatSheaf R)) :
    ((sheafCochainDual R).obj (op ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk (𝟙 N))))).Acyclic := by
  let P := (cochainDoubleFunctor _ (-1)).obj (Arrow.mk (𝟙 N))
  have h (i : ℤ) (h₁ : i ≠ -1) (h₂ : i ≠ 0) : IsZero (P.X i) :=
    HomologicalComplex.isZero_double_X (𝟙 N)
      (show (ComplexShape.up ℤ).Rel (-1) (-1 + 1) from rfl) i h₁ (by omega)
  obtain ⟨a⟩ := sheafCochainDual_twoTerm R P h
  have hd : IsIso (P.d (-1) 0) := by
    change IsIso (((cochainDoubleFunctor _ (-1)).obj (Arrow.mk (𝟙 N))).d (-1) (-1 + 1))
    rw [cochainDoubleFunctor_obj_d]
    have : IsIso (Arrow.mk (𝟙 N)).hom := inferInstanceAs (IsIso (𝟙 N))
    infer_instance
  have hi : IsIso ((pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))) :=
    inferInstanceAs (IsIso (((internalHom.flip.obj (SheafOfModules.unit (ringCatSheaf R))).map
      (P.d (-1) 0).op)))
  have ha := HomologicalComplex.acyclic_double_of_isIso
    ((pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R)))
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
  exact fun i => (ha i).of_iso a.symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with single-term dual evaluation on tests through
degree one, including the endpoint injectivity in degree zero. -/
theorem singleDualEvaluation_postcomp
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (n : ℤ)
    (hp : ∀ i, i ≠ n → IsZero (P.X i))
    (Z : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (hz : DerivedCategory.TStructure.t.IsLE Z 1) (hn : n = -1 ∨ n = 0) :
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    let a := fun f : Z ⟶ Q.obj ((sheafCochainDual R).obj (op P)) => f ≫ derivedDualEvaluation R P
    Function.Injective a ∧
      (n = -1 ∨ SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X n) → Function.Surjective a) := by
  intro Q a
  let := derived_monoidal_structure R
  let := (derivedSheafMonoidalClosed R).some
  let A := SheafOfModules.{u} (ringCatSheaf R)
  have : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  have : P.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hp i (by omega)
  have : P.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hp i (by omega)
  let D := (sheafCochainDual R).obj (op P)
  have : D.IsStrictlyLE (-n) := by
    apply (CochainComplex.isStrictlyLE_iff _ _).2
    intro i hi
    let b : D.X i ≅ (ihom (P.X (-i))).obj (𝟙_ A) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    apply IsZero.of_iso _ b
    rw [IsZero.iff_id_eq_zero]
    apply uncurry_injective
    exact ((tensorRight _).map_isZero (hp (-i) (by omega))).eq_of_src _ _
  have hD : DerivedCategory.TStructure.t.IsLE (Q.obj D) (-n) :=
    (DerivedCategory.isLE_Q_obj_iff D (-n)).2 inferInstance
  have ht := isIso_truncLE_singleDualEvaluation R n P _ (isDerivedCochainDualEvaluation_derivedDualEvaluation R P)
  have hz' : DerivedCategory.TStructure.t.IsLE Z (-n + 1) :=
    DerivedCategory.TStructure.t.isLE_of_le Z 1 _ (by omega)
  obtain ⟨hi, hs⟩ := injective_postcomp_of_truncLE DerivedCategory.TStructure.t
    (derivedDualEvaluation R P) (-n) hD ht Z hz'
  refine ⟨hi, ?_⟩
  rintro (rfl | h)
  · exact hs hz
  · have he := isDerivedCochainDualEvaluation_isIso R P n n
      (fun i hi => hp i (by omega)) (fun i hl hr => by obtain rfl := le_antisymm hl hr; exact h)
      _ (isDerivedCochainDualEvaluation_derivedDualEvaluation R P)
    intro f
    exact ⟨f ≫ inv (derivedDualEvaluation R P), by unfold a; simp⟩


/-- Hom tests at the two endpoints of an arrow for a comparison with the internal dual. -/
def ArrowDualEndpointTests
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    [MonoidalCategory (DerivedCategory A)] [MonoidalClosed (DerivedCategory A)]
    (D : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ)
    (Z I : DerivedCategory A) :
    let P := cochainDoubleFunctor A (-1)
    let Q := DerivedCategory.Q (C := A)
    (∀ X : Arrow A, Q.obj (D.obj (op (P.obj X))) ⟶ (ihom (Q.obj (P.obj X))).obj I) → (A → Prop) → Prop :=
  fun ev H =>
    let P := cochainDoubleFunctor A (-1)
    let Q := DerivedCategory.Q (C := A)
    let a := fun (X : Arrow A) (x : Z ⟶ Q.obj (D.obj (op (P.obj X)))) => x ≫ ev X
    (∀ B : A, Function.Bijective (a (Arrow.mk (0 : B ⟶ 0)))) ∧
    (∀ B : A, Function.Injective (a (Arrow.mk (0 : 0 ⟶ B))) ∧
      (H B → Function.Surjective (a (Arrow.mk (0 : 0 ⟶ B)))))

set_option backward.isDefEq.respectTransparency false in
/-- A natural comparison to the internal dual of two-term complexes
can be tested on the four single-term complexes by adjunction. -/
theorem derivedArrowEvaluation_five
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    [MonoidalCategory (DerivedCategory A)] [MonoidalClosed (DerivedCategory A)]
    (D : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ)
    (hD : ∀ (L : ShortComplex (CochainComplex A ℤ)),
      (∀ i : ℤ, Nonempty ((L.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).Splitting)) →
      ∃ h : D.map L.g.op ≫ D.map L.f.op = 0, (ShortComplex.mk _ _ h).ShortExact)
    (Z I : DerivedCategory A) [(tensorRight Z).CommShift ℤ] [(tensorRight Z).IsTriangulated]
    {M N : A} (d : M ⟶ N) :
    let P := cochainDoubleFunctor A (-1)
    let Q := DerivedCategory.Q (C := A)
    (D.obj (op (P.obj (Arrow.mk (𝟙 N))))).Acyclic →
    ∀ ev : ∀ X : Arrow A, Q.obj (D.obj (op (P.obj X))) ⟶ (ihom (Q.obj (P.obj X))).obj I,
      (∀ {X Y : Arrow A} (f : X ⟶ Y),
        Q.map (D.map (P.map f).op) ≫ ev X = ev Y ≫ (pre (Q.map (P.map f))).app I) →
      let a := fun (X : Arrow A) (x : Z ⟶ Q.obj (D.obj (op (P.obj X)))) => x ≫ ev X
      ∀ (H : A → Prop), H N →
      ArrowDualEndpointTests D Z I ev H →
      Function.Bijective (a (Arrow.mk d)) := by
  intro P Q ac ev he a H hN hs
  obtain ⟨left, right⟩ := hs
  have h₁ := (left N).surjective
  have h₂ := left M
  have h₄ : Function.Bijective (a (Arrow.mk (0 : 0 ⟶ N))) := ⟨(right N).1, (right N).2 hN⟩
  have h₅ := (right M).1
  let T := tensorRight Z
  let E := fun X : Arrow A => ((ihom.adjunction (Q.obj (P.obj X))).homEquiv Z I).symm
  let e (X : Arrow A) : (Z ⟶ Q.obj (D.obj (op (P.obj X)))) →+
      (T.obj (Q.obj (P.obj X)) ⟶ I) :=
    have : (tensorLeft (Q.obj (P.obj X))).IsLeftAdjoint :=
      (ihom.adjunction _).isLeftAdjoint
    have : (tensorLeft (Q.obj (P.obj X))).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_isLeftAdjoint _
    have : PreservesBinaryBiproducts (tensorLeft (Q.obj (P.obj X))) :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    have : (tensorLeft (Q.obj (P.obj X))).Additive :=
      Functor.additive_of_preservesBinaryBiproducts _
    { toFun := fun x => uncurry (x ≫ ev X)
      map_zero' := by
                      rw [zero_comp, uncurry_eq]
                      change (tensorLeft (Q.obj (P.obj X))).map 0 ≫ _ = _
                      rw [Functor.map_zero, zero_comp]
      map_add' := by
        intro x y
        rw [Preadditive.add_comp, uncurry_eq, uncurry_eq, uncurry_eq]
        change (tensorLeft (Q.obj (P.obj X))).map (_ + _) ≫ _ = _ + _
        rw [Functor.map_add, Preadditive.add_comp]
        rfl }
  have nat {X Y : Arrow A} (f : X ⟶ Y) (x : Z ⟶ Q.obj (D.obj (op (P.obj Y)))) :
      e X (x ≫ Q.map (D.map (P.map f).op)) = T.map (Q.map (P.map f)) ≫ e Y x := by
    change uncurry ((x ≫ Q.map (D.map (P.map f).op)) ≫ ev X) = _
    rw [Category.assoc, he, ← Category.assoc, uncurry_pre_app]
    rfl
  apply (Equiv.comp_bijective (a (Arrow.mk d)) (E (Arrow.mk d))).mp
  exact derivedArrowHom_five D hD T Z I d ac e nat
    ((E _).surjective.comp h₁) ((E _).bijective.comp h₂)
    ((E _).bijective.comp h₄) ((E _).injective.comp h₅)

set_option backward.isDefEq.respectTransparency false in
/-- Hom tests for evaluation on arrows supported at one endpoint. -/
theorem singleArrowDualEvaluation_postcomp
    (Z : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (hZ : DerivedCategory.TStructure.t.IsLE Z 1) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    ArrowDualEndpointTests (sheafCochainDual R) Z (𝟙_ _)
      (fun X => derivedDualEvaluation R ((cochainDoubleFunctor _ (-1)).obj X))
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)) := by
  unfold ArrowDualEndpointTests
  intro P Q e
  let A := SheafOfModules.{u} (ringCatSheaf R)
  constructor
  · intro B
    let X := Arrow.mk (0 : B ⟶ 0)
    have hp (i : ℤ) (hi : i ≠ -1) : IsZero ((P.obj X).X i) := by
      by_cases h : i = -1 + 1
      · subst i
        unfold P
        rw [cochainDoubleFunctor_obj_X_right]
        exact isZero_zero A
      exact HomologicalComplex.isZero_double_X X.hom
        (show (ComplexShape.up ℤ).Rel (-1) (-1 + 1) from rfl) i hi h
    obtain ⟨hi, hs⟩ := singleDualEvaluation_postcomp R (P.obj X) (-1) hp Z hZ (.inl rfl)
    exact ⟨hi, hs (.inl rfl)⟩
  · intro B
    let X := Arrow.mk (0 : 0 ⟶ B)
    have hp (i : ℤ) (hi : i ≠ 0) : IsZero ((P.obj X).X i) := by
      by_cases h : i = -1
      · subst i
        unfold P
        rw [cochainDoubleFunctor_obj_X_left]
        exact isZero_zero A
      exact HomologicalComplex.isZero_double_X X.hom
        (show (ComplexShape.up ℤ).Rel (-1) (-1 + 1) from rfl) i h (by omega)
    obtain ⟨hi, hs⟩ := singleDualEvaluation_postcomp R (P.obj X) 0 hp Z hZ (.inr rfl)
    refine ⟨hi, fun hb => hs (.inr ?_)⟩
    change SheafOfModules.isFiniteLocallyFree _ (((cochainDoubleFunctor A (-1)).obj X).X (-1 + 1))
    rw [cochainDoubleFunctor_obj_X_right]
    exact hb

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of evaluation for a square of arrows. -/
theorem derivedDualEvaluation_natural_arrow :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let P := cochainDoubleFunctor A (-1)
    let D := sheafCochainDual R
    let Q := DerivedCategory.Q (C := A)
    let ev := fun X : Arrow A => derivedDualEvaluation R (P.obj X)
    ∀ {X Y : Arrow A} (f : X ⟶ Y),
      Q.map (D.map (P.map f).op) ≫ ev X = ev Y ≫ (pre (Q.map (P.map f))).app (𝟙_ _) := by
  intro A P D Q ev X Y f
  exact isDerivedCochainDualEvaluation_naturality R (P.map f)
    (ev Y) (isDerivedCochainDualEvaluation_derivedDualEvaluation R (P.obj Y))
    (ev X) (isDerivedCochainDualEvaluation_derivedDualEvaluation R (P.obj X))

/-- The two-term evaluation induces bijections on Hom from complexes bounded
above by one. -/
theorem twoTermDualEvaluation_postcomp
    {M N : SheafOfModules.{u} (ringCatSheaf R)} (d : M ⟶ N)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N)
    (Z : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (hZ : DerivedCategory.TStructure.t.IsLE Z 1) :
    let P := (cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)
    Function.Bijective (fun x : Z ⟶ DerivedCategory.Q.obj ((sheafCochainDual R).obj (op P)) =>
      x ≫ derivedDualEvaluation R P) := by
  intro P₀
  let := derived_monoidal_structure R
  let := (derivedSheafMonoidalClosed R).some
  let cs := (derivedSheafTensorRight_triangulated R Z).choose
  have hT := (derivedSheafTensorRight_triangulated R Z).choose_spec
  have res := derivedArrowEvaluation_five (sheafCochainDual R) (sheafCochainDual_split_exact R)
    Z (𝟙_ _) d (dualEvaluation_disk_acyclic R N)
    (fun X => derivedDualEvaluation R ((cochainDoubleFunctor _ (-1)).obj X))
    (derivedDualEvaluation_natural_arrow R)
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)) hN
    (singleArrowDualEvaluation_postcomp R Z hZ)
  exact res

set_option backward.isDefEq.respectTransparency false in
/-- On a complex in degrees minus one and zero, signed dual evaluation is
an isomorphism through degree one if the degree-zero term is finite locally free. -/
theorem isIso_truncLE_derivedDualEvaluation
    {M N : SheafOfModules.{u} (ringCatSheaf R)} (d : M ⟶ N)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N) :
    IsIso ((DerivedCategory.TStructure.t.truncLE 1).map
      (derivedDualEvaluation R ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))) := by
  exact isIso_truncLE_of_postcomp _ _ _ (twoTermDualEvaluation_postcomp R d hN)

end HodgeAtoms.Stack
