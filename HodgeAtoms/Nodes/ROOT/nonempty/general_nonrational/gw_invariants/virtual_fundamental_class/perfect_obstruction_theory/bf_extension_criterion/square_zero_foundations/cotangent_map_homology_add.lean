module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.conormal_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# Additivity of the cotangent map in the base ring map

Let `φ : A ⟶ B` be a surjection of ring sheaves with two sections `σ₁`, `σ₂`, for example the
diagonal of a morphism with its two projections. Consider squares from `φ` to a surjection `φ'` whose
base ring maps `a₁₂`, `a₂₃`, `a₁₃` are given on the images of the sections by three maps `S₁`, `S₂`,
`S₃`. On cohomology in degree `-1` the cotangent map of the third square is the sum of the cotangent
maps of the first two: on the class of `σ₂ b - σ₁ b` the values are the classes of the differences.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The base ring map of a square sends the kernel of `φ` to the kernel of `φ'`. -/
private theorem pulledBackRingSections_mem_ker (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : A.obj.obj (op V)) (hy : y ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)) :
    cotangentPulledBackRingSections g.geometric a p y ∈
      Stacks.Sites.Conormal.kernelIdeal φ'.hom (op U) := by
  have h := congrArg (fun r => r y) (cotangentPulledBackRingSections_square g.geometric φ φ' a
    g.structureMap comm p)
  have hy' : φ.hom.app (op V) y = 0 := hy
  exact RingHom.mem_ker.mpr (h.trans ((congrArg (cotangentPulledBackRingSections g.geometric
    g.structureMap p) hy').trans (map_zero _)))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The pullback of a section followed by the base ring map of a square, on sections. -/
private theorem pulledBackRingSections_section (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (σ : B ⟶ A) (S : (ringedInverseImage g.geometric).obj B ⟶ A')
    (h : (ringedInverseImage g.geometric).map σ ≫ a = S) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    cotangentPulledBackRingSections g.geometric a p (σ.hom.app (op V) b) =
      cotangentPulledBackRingSections g.geometric S p b :=
  (congrArg (fun r => r b) (cotangentPulledBackRingSections_square g.geometric σ (𝟙 A') S a
    (h.trans (Category.comp_id S).symm) p)).symm

omit [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The class of a sum in the conormal sheaf is the sum of the classes. -/
private theorem conormalClass_add_of_eq [Sheaf.IsLocallySurjective φ'] {U : D} (x y z : Stacks.Sites.Conormal.kernelIdeal φ'.hom (op U))
    (h : z.val = x.val + y.val) :
    Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} K A' A' B' (𝟙 A') φ' (op U) z =
      Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} K A' A' B' (𝟙 A') φ' (op U) x +
      Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} K A' A' B' (𝟙 A') φ' (op U) y := by
  have hz : z = x + y := Subtype.ext h
  subst hz
  exact (congrArg _ (map_add _ x y)).trans
    (Stacks.Sites.Conormal.toAssociatedModule_add _ _ _ _ _ _ _ _)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- On the difference of the two sections, the third base ring map is the sum of the first two. -/
private theorem pulledBackRingSections_sub_add (σ₁ σ₂ : B ⟶ A)
    (S₁ S₂ S₃ : (ringedInverseImage g.geometric).obj B ⟶ A')
    (a₁₂ a₂₃ a₁₃ : (ringedInverseImage g.geometric).obj A ⟶ A')
    (h₁₂ : (ringedInverseImage g.geometric).map σ₁ ≫ a₁₂ = S₁)
    (h₁₂' : (ringedInverseImage g.geometric).map σ₂ ≫ a₁₂ = S₂)
    (h₂₃ : (ringedInverseImage g.geometric).map σ₁ ≫ a₂₃ = S₂)
    (h₂₃' : (ringedInverseImage g.geometric).map σ₂ ≫ a₂₃ = S₃)
    (h₁₃ : (ringedInverseImage g.geometric).map σ₁ ≫ a₁₃ = S₁)
    (h₁₃' : (ringedInverseImage g.geometric).map σ₂ ≫ a₁₃ = S₃) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    cotangentPulledBackRingSections g.geometric a₁₃ p
        (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b) =
      cotangentPulledBackRingSections g.geometric a₁₂ p
          (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b) +
        cotangentPulledBackRingSections g.geometric a₂₃ p
          (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b) := by
  rw [map_sub, map_sub, map_sub, pulledBackRingSections_section g a₁₃ σ₁ S₁ h₁₃,
    pulledBackRingSections_section g a₁₃ σ₂ S₃ h₁₃', pulledBackRingSections_section g a₁₂ σ₁ S₁ h₁₂,
    pulledBackRingSections_section g a₁₂ σ₂ S₂ h₁₂', pulledBackRingSections_section g a₂₃ σ₁ S₂ h₂₃,
    pulledBackRingSections_section g a₂₃ σ₂ S₃ h₂₃']
  exact (sub_add_sub_cancel' _ _ _).symm

omit [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The value of a composite of module maps on a section. -/
private theorem comp_app_value {P Q R : SheafOfModules.{u + 1} (ringCatSheaf B)} (x : P ⟶ Q) (y : Q ⟶ R)
    {V : C} (c : P.val.obj (op V)) :
    ((x ≫ y).val.app (op V)).hom c = (y.val.app (op V)).hom ((x.val.app (op V)).hom c) :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- Two sections of a direct image agree when their values at all points agree. -/
private theorem moduleDirectImage_section_ext (Q : SheafOfModules.{u + 1} (ringCatSheaf B')) {V : C}
    (x y : ((moduleDirectImage g).obj Q).val.obj (op V))
    (h : ∀ (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p x =
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p y) : x = y :=
  evaluateDirectImageSection_ext g.geometric h

omit [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- Two maps into a direct image, precomposed with an isomorphism, agree on a section when their values at
all points agree. -/
private theorem iso_comp_app_eq_of_values {N N₀ : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (Q : SheafOfModules.{u + 1} (ringCatSheaf B')) (e : N ≅ N₀)
    (k k' : N ⟶ (moduleDirectImage g).obj Q) {V : C} (c : N₀.val.obj (op V))
    (h : ∀ (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
          ((k.val.app (op V)).hom ((e.inv.val.app (op V)).hom c)) =
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
          ((k'.val.app (op V)).hom ((e.inv.val.app (op V)).hom c))) :
    ((e.inv ≫ k).val.app (op V)).hom c = ((e.inv ≫ k').val.app (op V)).hom c :=
  (comp_app_value e.inv k c).trans ((moduleDirectImage_section_ext g Q _ _ h).trans
    (comp_app_value e.inv k' c).symm)

/-- Values of the adjoints of two maps at a point agree when the values of the maps agree. -/
private theorem evaluate_adjoint_eq (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf B')) (f f' : (modulePullback B B' g).obj N ⟶ Q)
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (w : N.val.obj (op V))
    (h : (f.val.app (op U)).hom (modulePullbackPointValue g N p w) =
      (f'.val.app (op U)).hom (modulePullbackPointValue g N p w))
    (k k' : N ⟶ (moduleDirectImage g).obj Q)
    (hk : k = (modulePullbackDirectImageAdjunction B B' g).homEquiv N Q f)
    (hk' : k' = (modulePullbackDirectImageAdjunction B B' g).homEquiv N Q f') :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
        ((k.val.app (op V)).hom w) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
        ((k'.val.app (op V)).hom w) := by
  subst hk hk'
  have h₁ := evaluateDirectImageSection_homEquiv g N Q f p w
  have h₂ := evaluateDirectImageSection_homEquiv g N Q f' p w
  exact h₁.trans (h.trans h₂.symm)

section Ext

variable [Sheaf.IsLocallySurjective φ]
    (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map φ)).obj N).val) σ₂.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (σ₁.hom.app X b) = D₂.d (σ₁.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : A.obj.obj X), D₁.d x = D₂.d x)
    (N : SheafOfModules.{u + 1} (ringCatSheaf B)) (Q : SheafOfModules.{u + 1} (ringCatSheaf B'))
    (e : N ≅ Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ)

omit [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
include hσ₁ hσ₂ hdet in
/-- Two maps from a module isomorphic to the conormal sheaf to a direct image agree when their values at
all points agree on the classes of `σ₂ b - σ₁ b`. -/
private theorem conormal_directImage_hom_ext (k k' : N ⟶ (moduleDirectImage g).obj Q)
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V))
      (hb : σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
        Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
          ((k.val.app (op V)).hom ((e.inv.val.app (op V)).hom
            (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
              ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩))) =
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
          ((k'.val.app (op V)).hom ((e.inv.val.app (op V)).hom
            (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
              ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩)))) : k = k' := by
  refine (Iso.cancel_iso_inv_left e _ _).mp ?_
  refine conormalSheaf_hom_ext_of_derivation_unique φ σ₁ σ₂ hσ₁ hσ₂
    (N := (moduleDirectImage g).obj Q) (hdet ((moduleDirectImage g).obj Q)) fun X b hb => ?_
  exact iso_comp_app_eq_of_values g Q e k k' (V := X.unop) _ fun U p => h X.unop U p b hb

include hσ₁ hσ₂ hdet in
/-- Two maps out of the pullback of a module isomorphic to the conormal sheaf agree when they agree on
the pullbacks of the classes of `σ₂ b - σ₁ b`. -/
private theorem modulePullback_conormal_hom_ext (f f' : (modulePullback B B' g).obj N ⟶ Q)
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V))
      (hb : σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
        Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
      (f.val.app (op U)).hom (modulePullbackPointValue g N p ((e.inv.val.app (op V)).hom
        (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
          ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩))) =
      (f'.val.app (op U)).hom (modulePullbackPointValue g N p ((e.inv.val.app (op V)).hom
        (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
          ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩)))) : f = f' := by
  obtain ⟨k, hk⟩ : ∃ k, k = (modulePullbackDirectImageAdjunction B B' g).homEquiv N Q f := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k, k = (modulePullbackDirectImageAdjunction B B' g).homEquiv N Q f' := ⟨_, rfl⟩
  have hkk : k = k' := conormal_directImage_hom_ext φ g σ₁ σ₂ hσ₁ hσ₂ hdet N Q e k k'
    fun V U p b hb => evaluate_adjoint_eq g N Q f f' p _ (h V U p b hb) k k' hk hk'
  exact ((modulePullbackDirectImageAdjunction B B' g).homEquiv N Q).injective
    (hk.symm.trans (hkk.trans hk'))

include hσ₁ hσ₂ hdet in
/-- Two maps out of the pullback of a module isomorphic to the conormal sheaf of `φ` agree when their
values agree on the pullbacks of the classes of `σ₂ b - σ₁ b`, for two sections `σ₁`, `σ₂` of `φ`. -/
theorem modulePullback_hom_ext_of_conormal_iso (f f' : (modulePullback B B' g).obj N ⟶ Q)
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V))
      (hb : σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
        Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
      (f.val.app (op U)).hom (modulePullbackPointValue g N p ((e.inv.val.app (op V)).hom
        (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
          ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩))) =
      (f'.val.app (op U)).hom (modulePullbackPointValue g N p ((e.inv.val.app (op V)).hom
        (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
          ⟨σ₂.hom.app (op V) b - σ₁.hom.app (op V) b, hb⟩)))) : f = f' :=
  modulePullback_conormal_hom_ext φ g σ₁ σ₂ hσ₁ hσ₂ hdet N Q e f f' h

end Ext

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The value of a sum of maps, composed on both sides, is the sum of the values. -/
private theorem comp_add_comp_value {P P' Q Q' : SheafOfModules.{u + 1} (ringCatSheaf B')} (t : P' ⟶ P)
    (x y : P ⟶ Q) (e : Q ⟶ Q') {U : D} (z : P'.val.obj (op U)) :
    ((t ≫ (x + y) ≫ e).val.app (op U)).hom z =
      ((t ≫ x ≫ e).val.app (op U)).hom z + ((t ≫ y ≫ e).val.app (op U)).hom z := by
  rw [Preadditive.add_comp, Preadditive.comp_add]
  rfl

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- The cotangent map on conormal classes: under the identifications of the cohomology in degree `-1`
with the conormal sheaves, it sends the class of `y` to the class of the image of `y`. -/
private theorem ringedToposCotangentMap_value_on_class
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    [hφ : Sheaf.IsLocallySurjective φ] [hφ' : Sheaf.IsLocallySurjective φ'] :
    ∃ (e : (DerivedCategory.homologyFunctor _ (-1)).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) ≅
        Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ)
      (e' : (DerivedCategory.homologyFunctor _ (-1)).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ')) ≅
        Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} K A' B' φ'),
      ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
        (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') {V : C} {U : D}
        (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (y : A.obj.obj (op V)) (hy : y ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
        (((derivedPullbackTopHomologyIso g
              (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) hK).inv ≫
            (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a comm) ≫
            e'.hom).val.app (op U)).hom
          (modulePullbackPointValue g _ p ((e.inv.val.app (op V)).hom
            (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
              ⟨y, hy⟩))) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} K A' A' B' (𝟙 A') φ' (op U)
            ⟨cotangentPulledBackRingSections g.geometric a p y,
              pulledBackRingSections_mem_ker φ φ' g a comm p y hy⟩ := by
  obtain ⟨e₀, he₀⟩ := cotangentConormalHomology_exists (φ := φ) hφ
  obtain ⟨e₀', he₀'⟩ := cotangentConormalHomology_exists (φ := φ') hφ'
  let f := (DerivedCategory.homologyFunctorFactors _ (-1)).app
    (cotangentCochainComplexOfSheafMap.{u + 1} φ)
  let f' := (DerivedCategory.homologyFunctorFactors _ (-1)).app
    (cotangentCochainComplexOfSheafMap.{u + 1} φ')
  refine ⟨f ≪≫ e₀, f' ≪≫ e₀', fun a comm V U p y hy => ?_⟩
  obtain ⟨z, hz, hz₁⟩ := he₀ V y hy
  obtain ⟨z', hz', hz₁'⟩ := he₀' U _ (pulledBackRingSections_mem_ker φ φ' g a comm p y hy)
  have key := ringedToposCotangentMap_value_on_cycle φ φ' g a comm hK p y z hz z' hz'
  have h₁ : ((f ≪≫ e₀).inv.val.app (op V)).hom
      (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V) ⟨y, hy⟩) =
      ((((cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ (-1) ≫ f.inv).val.app (op V))).hom z := by
    refine (congrArg ((f ≪≫ e₀).inv.val.app (op V)).hom hz₁.symm).trans ?_
    refine congrArg (fun m => (m.val.app (op V)).hom z)
      (show ((cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ (-1) ≫ e₀.hom) ≫
        (f ≪≫ e₀).inv = _ from
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (e₀.hom_inv_id_assoc f.inv)))
  refine (congrArg _ (congrArg (modulePullbackPointValue g _ p) h₁)).trans ?_
  refine (congrArg (e₀'.hom.val.app (op U)).hom key).trans hz₁'

/-- **Additivity of the cotangent map.** Let the structure map `φ` have sections `σ₁`, `σ₂` such that
derivations along `σ₂` are determined by their values on the image of `σ₁`. If the base ring maps of
three squares are given on the images of the sections by `(S₁, S₂)`, `(S₂, S₃)` and `(S₁, S₃)`, then
on cohomology in degree `-1` the third cotangent map is the sum of the first two. -/
@[blueprint "cotangent_map_homology_add_of_sections"]
theorem ringedToposCotangentMap_homology_add
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    [hφ : Sheaf.IsLocallySurjective φ] [hφ' : Sheaf.IsLocallySurjective φ']
    (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map φ)).obj N).val) σ₂.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (σ₁.hom.app X b) = D₂.d (σ₁.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : A.obj.obj X), D₁.d x = D₂.d x)
    (S₁ S₂ S₃ : (ringedInverseImage g.geometric).obj B ⟶ A')
    (a₁₂ a₂₃ a₁₃ : (ringedInverseImage g.geometric).obj A ⟶ A')
    (c₁₂ : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a₁₂ ≫ φ')
    (c₂₃ : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a₂₃ ≫ φ')
    (c₁₃ : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a₁₃ ≫ φ')
    (h₁₂ : (ringedInverseImage g.geometric).map σ₁ ≫ a₁₂ = S₁)
    (h₁₂' : (ringedInverseImage g.geometric).map σ₂ ≫ a₁₂ = S₂)
    (h₂₃ : (ringedInverseImage g.geometric).map σ₁ ≫ a₂₃ = S₂)
    (h₂₃' : (ringedInverseImage g.geometric).map σ₂ ≫ a₂₃ = S₃)
    (h₁₃ : (ringedInverseImage g.geometric).map σ₁ ≫ a₁₃ = S₁)
    (h₁₃' : (ringedInverseImage g.geometric).map σ₂ ≫ a₁₃ = S₃) :
    (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a₁₂ c₁₂) +
        (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a₂₃ c₂₃) =
      (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a₁₃ c₁₃) := by
  obtain ⟨e, e', he⟩ := ringedToposCotangentMap_value_on_class φ φ' g hK
  let t := derivedPullbackTopHomologyIso g
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) hK
  refine (Iso.cancel_iso_hom_right _ _ e').mp ((Iso.cancel_iso_inv_left t _ _).mp ?_)
  refine modulePullback_conormal_hom_ext φ g σ₁ σ₂ hσ₁ hσ₂ hdet _ _ e _ _ fun V U p b hb => ?_
  have hsum := conormalClass_add_of_eq φ'
    ⟨_, pulledBackRingSections_mem_ker φ φ' g a₁₂ c₁₂ p _ hb⟩
    ⟨_, pulledBackRingSections_mem_ker φ φ' g a₂₃ c₂₃ p _ hb⟩
    ⟨_, pulledBackRingSections_mem_ker φ φ' g a₁₃ c₁₃ p _ hb⟩
    (pulledBackRingSections_sub_add g σ₁ σ₂ S₁ S₂ S₃ a₁₂ a₂₃ a₁₃ h₁₂ h₁₂' h₂₃ h₂₃' h₁₃ h₁₃' p b)
  exact (comp_add_comp_value _ _ _ _ _).trans
    ((congrArg₂ (· + ·) (he a₁₂ c₁₂ p _ hb) (he a₂₃ c₂₃ p _ hb)).trans
      (hsum.symm.trans (he a₁₃ c₁₃ p _ hb).symm))

/-- **Every map in degree `-1` is a cotangent map.** Let the structure map `φ` have sections `σ₁`, `σ₂` such
that derivations along `σ₂` are determined by their values on the image of `σ₁`. For a map `f` between the
cohomology sheaves in degree `-1` there is a map `q` between the conormal sheaves such that a square whose
base ring map is given by `S`, `S'` on the images of the sections induces `f` as soon as the class of
`S' b - S b` is `q` of the class of `σ₂ b - σ₁ b`. -/
theorem exists_conormal_map_of_homology_map
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    [hφ : Sheaf.IsLocallySurjective φ] [hφ' : Sheaf.IsLocallySurjective φ']
    (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map φ)).obj N).val) σ₂.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (σ₁.hom.app X b) = D₂.d (σ₁.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : A.obj.obj X), D₁.d x = D₂.d x)
    (f : (DerivedCategory.homologyFunctor _ (-1)).obj ((ringedToposTotalLeftPullback B B' g).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ))) ⟶
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ'))) :
    ∃ q : (modulePullback B B' g).obj
        (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ) ⟶
          Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} K A' B' φ',
      ∀ (S S' : (ringedInverseImage g.geometric).obj B ⟶ A')
        (a : (ringedInverseImage g.geometric).obj A ⟶ A')
        (c : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ'),
        (ringedInverseImage g.geometric).map σ₁ ≫ a = S →
        (ringedInverseImage g.geometric).map σ₂ ≫ a = S' →
        (∀ (V : C) (U : D) (p : (g.geometric.L.obj
            ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V))
          (hb : σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
            Stacks.Sites.Conormal.kernelIdeal φ.hom (op V))
          (hb' : cotangentPulledBackRingSections g.geometric S' p b -
              cotangentPulledBackRingSections g.geometric S p b ∈
            Stacks.Sites.Conormal.kernelIdeal φ'.hom (op U)),
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} K A' A' B' (𝟙 A') φ' (op U)
              ⟨_, hb'⟩ =
            (q.val.app (op U)).hom (modulePullbackPointValue g _ p
              (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
                ⟨_, hb⟩))) →
        (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a c) = f := by
  obtain ⟨e, e', he⟩ := ringedToposCotangentMap_value_on_class φ φ' g hK
  let t := derivedPullbackTopHomologyIso g
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) hK
  refine ⟨(modulePullback B B' g).map e.inv ≫ t.inv ≫ f ≫ e'.hom, fun S S' a c h₁ h₂ hval => ?_⟩
  refine (Iso.cancel_iso_hom_right _ _ e').mp ((Iso.cancel_iso_inv_left t _ _).mp ?_)
  refine modulePullback_conormal_hom_ext φ g σ₁ σ₂ hσ₁ hσ₂ hdet _ _ e _ _ fun V U p b hb => ?_
  have hd : cotangentPulledBackRingSections g.geometric a p (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b) =
      cotangentPulledBackRingSections g.geometric S' p b -
        cotangentPulledBackRingSections g.geometric S p b := by
    rw [map_sub, pulledBackRingSections_section g a σ₁ S h₁, pulledBackRingSections_section g a σ₂ S' h₂]
  have hb' := pulledBackRingSections_mem_ker φ φ' g a c p _ hb
  refine (he a c p _ hb).trans ((congrArg _ (Subtype.ext hd)).trans ((hval V U p b hb (hd ▸ hb')).trans ?_))
  refine (comp_app_value _ _ _).trans ?_
  exact congrArg ((t.inv ≫ f ≫ e'.hom).val.app (op U)).hom (modulePullbackPointValue_naturality g e.inv p _)

end HodgeAtoms.Stack
