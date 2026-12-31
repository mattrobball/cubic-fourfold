module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.dualPullbackInv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.dual_arrow_natural

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance 100000] CategoryTheory.Limits.hasFiniteLimits_of_hasLimits

universe u

/-- The signed dual comparison transforms the double of a factorization
of the transpose into the dual of the original map of double complexes. -/
theorem transpose_preArrow_square
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {a b d : Arrow (SheafOfModules.{u} (ringCatSheaf R))}
    (s : a ⟶ b)
    (t : Arrow.mk ((pre b.hom).app (𝟙_ _)) ⟶ d)
    (r : d ⟶ Arrow.mk ((pre a.hom).app (𝟙_ _)))
    (hl : t.left ≫ r.left = (pre s.right).app (𝟙_ _))
    (hr : t.right ≫ r.right = (pre s.left).app (𝟙_ _))
    (ha : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i))
    (hb : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj b).X i)) :
    let D := cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0
    let P := cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)
    D.map t ≫ D.map r ≫ (sheafCochainDualArrowIso R a ha).inv =
      (sheafCochainDualArrowIso R b hb).inv ≫ (sheafCochainDual R).map (P.map s).op := by
  intro D P
  have ht : t ≫ r = preArrow s :=
    Arrow.hom_ext _ _ (hl.trans (preArrow_left s).symm) (hr.trans (preArrow_right s).symm)
  have h := sheafCochainDualArrowIsoNatural R s ha hb
  apply (cancel_epi (sheafCochainDualArrowIso R b hb).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc (D.map t), ← D.map_comp, ht,
    ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An arrow map that acts by transposition against the module pullback
comparison gives the signed dual transpose on the two double complexes. -/
theorem cochainDualArrow_transpose
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K_top : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K_top AddCommGrpCat.{u}] [K_top.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R₀ : Sheaf J CommRingCat.{u}) (R₁ : Sheaf K_top CommRingCat.{u})
    (φ : Sheaf.RingedToposMorphism R₀ R₁)
    (a : Arrow (SheafOfModules.{u} (ringCatSheaf R₀)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₀)) (-1)).obj a).X i))
    (b : Arrow (SheafOfModules.{u} (ringCatSheaf R₁)))
    (hB : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) (-1)).obj b).X i))
    (s : (Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj a ⟶ b)
    (t : Arrow.mk ((MonoidalClosed.pre b.hom).app (SheafOfModules.unit (ringCatSheaf R₁))) ⟶
      (Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj
        (Arrow.mk ((MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R₀))))) :
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
    let F := Sheaf.modulePullback R₀ R₁ φ
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let D := cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) 0
    let P := cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) (-1)
    t.left ≫ monoidalInternalDualComparison F a.right = (pre s.right).app (𝟙_ _) →
    t.right ≫ monoidalInternalDualComparison F a.left = (pre s.left).app (𝟙_ _) →
      (D.map t ≫ (cochainDoubleFunctorMapComplexIso F 0).hom.app
          (Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf R₀))))) ≫
          Fc.map (sheafCochainDualArrowIso R₀ a hP).inv ≫
          pullbackCochainDualComparison R₀ R₁ φ
            ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₀)) (-1)).obj a) =
        (sheafCochainDualArrowIso R₁ b hB).inv ≫
          (sheafCochainDual R₁).map
            ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app a ≫ P.map s).op := by
  let _ : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  let _ : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
  intro F Fc D P hl hr
  let dualCompArr : F.mapArrow.obj
          (Arrow.mk ((MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R₀)))) ⟶
        Arrow.mk ((MonoidalClosed.pre (F.map a.hom)).app (SheafOfModules.unit (ringCatSheaf R₁))) :=
      Arrow.homMk (monoidalInternalDualComparison F a.right)
        (monoidalInternalDualComparison F a.left)
        (HodgeAtoms.monoidalInternalDualComparison_naturality F a.hom)
  have hA : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero ((P.obj (F.mapArrow.obj a)).X i) :=
    fun i hi hj => HomologicalComplex.isZero_double_X (F.map a.hom)
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i hi hj
  have h₁ := sheafCochainDualArrowIso_pullback_inv R₀ R₁ φ a hP hA
  have h₂ := transpose_preArrow_square R₁ s t dualCompArr hl hr hA hB
  let H := sheafCochainDual R₁
  have paste : ∀ {A B C D E G I J : CochainComplex (SheafOfModules.{u} (ringCatSheaf R₁)) ℤ}
      {t : A ⟶ B} {j : B ⟶ C} {i : C ⟶ D} {p : D ⟶ E} {r : B ⟶ G}
      {s : I ⟶ J} {k : J ⟶ E} {l : G ⟶ J} {m : A ⟶ I} {v : I ⟶ E},
      j ≫ i ≫ p = r ≫ l ≫ k → t ≫ r ≫ l = m ≫ s → v = s ≫ k →
      (t ≫ j) ≫ i ≫ p = m ≫ v := by
    intro A B C D E G I J t j i p r s k l m v h1 h2 h3
    rw [Category.assoc, h1, ← Category.assoc r, ← Category.assoc, h2, Category.assoc, h3]
  refine paste h₁ h₂ ?_
  exact H.map_comp (P.map s).op ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app a).op

end HodgeAtoms.Stack
