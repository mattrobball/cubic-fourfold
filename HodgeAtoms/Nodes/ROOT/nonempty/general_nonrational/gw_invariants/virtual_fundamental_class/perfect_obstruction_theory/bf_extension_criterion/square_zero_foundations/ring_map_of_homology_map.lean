module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_homology_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.ring_map_change_by_conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.conormal_square_zero
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.pointwise_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square

/-!
# Changing a ring map so that the cotangent map takes a given value

Let `φ : A ⟶ B` be a surjection of ring sheaves with two sections, for example the diagonal of a morphism
with its two projections, and `φ' : A' ⟶ B'` a surjection with square-zero kernel. Starting from a ring map
`S : g⁻¹ B ⟶ A'`, every map between the cotangent cohomology sheaves in degree `-1` is induced by a pair
`(S, S')`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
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
/-- The pullback of a section along a composite with the pullback of a ring map. -/
private theorem pulledBackRingSections_map (g : GeometricMorphism J K) {E : Sheaf J CommRingCat.{u + 1}}
    (c : E ⟶ B) (S : (ringedInverseImage g).obj B ⟶ A') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (x : E.obj.obj (op V)) :
    cotangentPulledBackRingSections g ((ringedInverseImage g).map c ≫ S) p x =
      cotangentPulledBackRingSections g S p (c.hom.app (op V) x) :=
  congrArg (fun r => r x) (cotangentPulledBackRingSections_square g c (𝟙 A')
    ((ringedInverseImage g).map c ≫ S) S (Category.comp_id _).symm p)

omit [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] in
/-- The class of the zero section of the kernel has value zero at every point. -/
private theorem value_of_zero [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [Sheaf.IsLocallySurjective φ] {N : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (q : (modulePullback B B' g).obj
      (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ) ⟶ N) {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)) (hy : y.val = 0) :
    (q.val.app (op U)).hom (modulePullbackPointValue g _ p
      (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V) y)) = 0 := by
  have hy' : y = 0 := Subtype.ext hy
  subst hy'
  have h₀ := (modulePullbackPointValue_linear g
    (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ) p).1 0 0
  rw [add_zero] at h₀
  exact (congrArg (fun z => (q.val.app (op U)).hom (modulePullbackPointValue g _ p z))
    (Stacks.Sites.Conormal.conormalClass_zero.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V))).trans
    ((congrArg (q.val.app (op U)).hom (left_eq_add.mp h₀)).trans (map_zero _))

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- Let the surjection `φ` have sections `σ₁`, `σ₂` such that derivations along `σ₂` are determined by their
values on the image of `σ₁`, let the surjection `φ'` have square-zero kernel, and let `S : g⁻¹ B ⟶ A'` lift
the structure map of `g`. For every map `f` between the cotangent cohomology sheaves in degree `-1` there is
a second lift `S'`, equal to `S` on every ring sheaf where `σ₁` and `σ₂` agree, such that each square whose
base ring map is given on the images of the sections by `(S, S')` induces `f`. -/
@[blueprint "ring_map_of_cotangent_homology_map"]
theorem exists_ringMap_of_homology_map
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    [hφ : Sheaf.IsLocallySurjective φ] [hφ' : Sheaf.IsLocallySurjective φ']
    (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map φ)).obj N).val) σ₂.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (σ₁.hom.app X b) = D₂.d (σ₁.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : A.obj.obj X), D₁.d x = D₂.d x)
    (sq : ∀ (U : D) (x y : A'.obj.obj (op U)), x ∈ Stacks.Sites.Conormal.kernelIdeal φ'.hom (op U) →
      y ∈ Stacks.Sites.Conormal.kernelIdeal φ'.hom (op U) → x * y = 0)
    (S : (ringedInverseImage g.geometric).obj B ⟶ A') (hS : S ≫ φ' = g.structureMap)
    (f : (DerivedCategory.homologyFunctor _ (-1)).obj ((ringedToposTotalLeftPullback B B' g).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ))) ⟶
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ'))) :
    ∃ S' : (ringedInverseImage g.geometric).obj B ⟶ A', S' ≫ φ' = g.structureMap ∧
      (∀ (E : Sheaf J CommRingCat.{u + 1}) (c : E ⟶ B), c ≫ σ₁ = c ≫ σ₂ →
        (ringedInverseImage g.geometric).map c ≫ S' = (ringedInverseImage g.geometric).map c ≫ S) ∧
      ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
        (c : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ'),
        (ringedInverseImage g.geometric).map σ₁ ≫ a = S →
        (ringedInverseImage g.geometric).map σ₂ ≫ a = S' →
        (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a c) = f := by
  obtain ⟨q, hq⟩ := exists_conormal_map_of_homology_map φ φ' g hK σ₁ σ₂ hσ₁ hσ₂ hdet f
  obtain ⟨m, madd, msmul, mmap, hm, hcls⟩ := exists_conormal_section_of_square_zero φ' sq
  have h : ∀ (V : C) (b : B.obj.obj (op V)), σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
      Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) := by
    intro V b
    have e₁ : φ.hom.app (op V) (σ₁.hom.app (op V) b) = b :=
      congrArg (fun f : B ⟶ B => f.hom.app (op V) b) hσ₁
    have e₂ : φ.hom.app (op V) (σ₂.hom.app (op V) b) = b :=
      congrArg (fun f : B ⟶ B => f.hom.app (op V) b) hσ₂
    exact RingHom.mem_ker.mpr ((map_sub (φ.hom.app (op V)).hom _ _).trans
      ((congrArg₂ (· - ·) e₂ e₁).trans (sub_self b)))
  obtain ⟨S', hS', hval⟩ := exists_ringMap_add_conormal φ φ' g σ₁ σ₂ hσ₁ hσ₂ h S hS
    (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} K A' B' φ') m madd msmul
    (fun U U' f x => mmap U U' f x) (fun U x => hm U x) (fun U x y => sq U _ _ (hm U x) (hm U y)) q
  have hm₀ : ∀ U, m U 0 = 0 := fun U => by
    have h₀ := madd U 0 0
    rw [add_zero] at h₀
    exact left_eq_add.mp h₀
  refine ⟨S', hS', fun E c hc => ringedInverseImage_hom_ext_sections g.geometric fun V U p x => ?_,
    fun a c h₁ h₂ => hq S S' a c h₁ h₂ fun V U p b hb hb' => ?_⟩
  · refine (pulledBackRingSections_map g.geometric c S' p x).trans
      (Eq.trans ?_ (pulledBackRingSections_map g.geometric c S p x).symm)
    refine (hval V U p _).trans ?_
    have hz : σ₂.hom.app (op V) (c.hom.app (op V) x) - σ₁.hom.app (op V) (c.hom.app (op V) x) = 0 :=
      sub_eq_zero.mpr (congrArg (fun k : E ⟶ A => k.hom.app (op V) x) hc).symm
    exact (congrArg (_ + ·) ((congrArg (m U) (value_of_zero φ g q p ⟨_, h V _⟩ hz)).trans (hm₀ U))).trans
      (add_zero _)
  · refine Eq.trans ?_ (hcls U _)
    refine congrArg _ (Subtype.ext ?_)
    exact sub_eq_of_eq_add' (hval V U p b)

end HodgeAtoms.Stack
