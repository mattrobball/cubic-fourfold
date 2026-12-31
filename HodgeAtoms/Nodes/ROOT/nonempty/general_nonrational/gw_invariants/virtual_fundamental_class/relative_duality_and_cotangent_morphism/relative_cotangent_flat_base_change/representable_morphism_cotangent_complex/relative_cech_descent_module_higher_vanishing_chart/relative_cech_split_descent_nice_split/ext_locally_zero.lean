module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.free_abelian_sheaf_elements
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Sites.EpiMono
import StacksFrontier.CategoryTheory.Sites.FunctorialInjectiveEmbeddings

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace HodgeAtoms

universe w u

/-- The free abelian sheaf on an object of a site. -/
noncomputable abbrev freeAbelianSheafAt {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (W : C) : Sheaf J AddCommGrpCat.{u} :=
  (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj (yoneda.obj W)

/-- The map of free abelian sheaves given by an arrow. -/
noncomputable abbrev freeAbelianSheafAtMap {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {Y W : C} (f : Y ⟶ W) :
    freeAbelianSheafAt J Y ⟶ freeAbelianSheafAt J W :=
  (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).map (yoneda.map f)

/-- The section given by the identity. -/
noncomputable def sectionAt {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {W : C}
    {F : Sheaf J AddCommGrpCat.{u}} (g : freeAbelianSheafAt J W ⟶ F) : F.obj.obj (op W) :=
  g.hom.app (op W) ((freeUnit J (yoneda.obj W)).app (op W) (𝟙 W))

theorem sectionAt_eq {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {W : C}
    {F : Sheaf J AddCommGrpCat.{u}} (g : freeAbelianSheafAt J W ⟶ F) :
    sectionAt J g = g.hom.app (op W) ((freeUnit J (yoneda.obj W)).app (op W) (𝟙 W)) := by
  unfold sectionAt
  rfl

theorem sectionAt_comp {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {W : C}
    {F F' : Sheaf J AddCommGrpCat.{u}} (g : freeAbelianSheafAt J W ⟶ F) (φ : F ⟶ F') :
    sectionAt J (g ≫ φ) = φ.hom.app (op W) (sectionAt J g) := by
  rw [sectionAt_eq, sectionAt_eq]
  rfl

theorem sectionAt_map {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {Y W : C}
    (f : Y ⟶ W) {F : Sheaf J AddCommGrpCat.{u}} (g : freeAbelianSheafAt J W ⟶ F) :
    sectionAt J (freeAbelianSheafAtMap J f ≫ g) = F.obj.map f.op (sectionAt J g) := by
  rw [sectionAt_eq, sectionAt_eq, ← abelian_naturality, ← forgetAbelian_naturality]
  refine congrArg (g.hom.app (op Y)) ?_
  refine (freeAbelianSheaf_map_freeUnit J (yoneda.map f) (op Y) (𝟙 Y)).trans ?_
  refine congrArg ((freeUnit J (yoneda.obj W)).app (op Y)) ?_
  exact (Category.id_comp f).trans (Category.comp_id f).symm

theorem exists_sectionAt {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {W : C}
    {F : Sheaf J AddCommGrpCat.{u}} (s : F.obj.obj (op W)) :
    ∃ g : freeAbelianSheafAt J W ⟶ F, sectionAt J g = s := by
  refine ⟨ofElements J ((yonedaEquiv (F := Stacks.CategoryTheory.Presheaf.forgetAbelian.obj
    F.obj)).symm s), ?_⟩
  rw [sectionAt_eq, ofElements_freeUnit]
  exact (yonedaEquiv (F := Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F.obj)).apply_symm_apply s

theorem sectionAt_injective {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {W : C}
    {F : Sheaf J AddCommGrpCat.{u}} {g g' : freeAbelianSheafAt J W ⟶ F}
    (h : sectionAt J g = sectionAt J g') : g = g' := by
  apply hom_ext_freeUnit J
  intro X p
  have hp : p = (yoneda.obj W).map p.op (𝟙 W) := (Category.comp_id p).symm
  rw [sectionAt_eq, sectionAt_eq] at h
  rw [hp, forgetAbelian_naturality, abelian_naturality, abelian_naturality, h]

/-- A class of positive degree over an object of a site dies on a covering of that object. -/
theorem exists_covering_ext_eq_zero {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    [HasExt.{w} (Sheaf J AddCommGrpCat.{u})] {W : C} (n : ℕ) :
    ∀ {F : Sheaf J AddCommGrpCat.{u}} (ξ : Ext.{w} (freeAbelianSheafAt J W) F (n + 1)),
      ∃ S ∈ J W, ∀ ⦃Y : C⦄ (f : Y ⟶ W), S f →
        (Ext.mk₀ (freeAbelianSheafAtMap J f)).comp ξ (zero_add _) = 0 := by
  have := Stacks.CategoryTheory.Sheaf.enoughInjectives_addCommGrpCat (J := J)
  induction n with
  | zero =>
    intro F ξ
    let T : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π _) (cokernel.condition _)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ _ hT ξ
      (Ext.eq_zero_of_injective (I := Injective.under F) _) rfl
    obtain ⟨η, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have hs : Sheaf.IsLocallySurjective T.g := (Sheaf.isLocallySurjective_iff_epi' _ _).2 hT.epi_g
    refine ⟨_, hs.imageSieve_mem (sectionAt J η), ?_⟩
    rintro Y f ⟨t, ht⟩
    obtain ⟨l, rfl⟩ := exists_sectionAt J t
    have h : freeAbelianSheafAtMap J f ≫ η = l ≫ T.g := by
      apply sectionAt_injective
      rw [sectionAt_map, sectionAt_comp]
      exact ht.symm
    refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
    rw [h]
    refine (Ext.mk₀_comp_mk₀_assoc _ _ _).symm.trans ?_
    rw [hT.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro F ξ
    let T : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π _) (cokernel.condition _)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ _ hT ξ
      (Ext.eq_zero_of_injective (I := Injective.under F) _) rfl
    obtain ⟨S, hS, h⟩ := ih x
    refine ⟨S, hS, fun Y f hf => ?_⟩
    refine (Ext.comp_assoc _ _ _ (zero_add _) rfl (by omega)).symm.trans ?_
    rw [h f hf, Ext.zero_comp]

end HodgeAtoms
