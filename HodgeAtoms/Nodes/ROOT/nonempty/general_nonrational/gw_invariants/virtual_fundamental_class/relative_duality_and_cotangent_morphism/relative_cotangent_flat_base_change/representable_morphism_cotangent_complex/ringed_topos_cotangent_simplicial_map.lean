module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')

local notation "Simp" φ:arg => cotangentSimplicialModuleOfSheafMap φ
local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))


omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluating a section of a direct image commutes with the direct image of a map
of sheaves. -/
theorem evaluateDirectImageSection_map (g : GeometricMorphism J K) {F F' : Sheaf K (Type w)}
    (h : F ⟶ F') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (s : (g.R.obj F).obj.obj (op V)) :
    evaluateDirectImageSection g p ((g.R.map h).hom.app (op V) s) =
      h.hom.app (op U) (evaluateDirectImageSection g p s) := by
  have e : yonedaEquiv.symm ((g.R.map h).hom.app (op V) s) =
      yonedaEquiv.symm s ≫ (sheafToPresheaf J _).map (g.R.map h) := by
    apply yonedaEquiv.injective
    simp [yonedaEquiv_comp]
  unfold evaluateDirectImageSection
  rw [e, Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm]
  rfl

/-- The simplicial operators of the sheafified cotangent module send the generator of a
polynomial section to the generator of its image. -/
theorem cotangentSheafGenerator_map {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) {m n : ℕ}
    (θ : op (SimplexCategory.mk n) ⟶ op (SimplexCategory.mk m)) (V : C)
    (x : (Poly φ n).left.right.obj (op V)) :
    ((Simp φ).map θ).val.app (op V) (cotangentSheafGenerator φ n V x) =
      cotangentSheafGenerator φ m V
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map θ).left.right.app (op V) x) := by
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
  let f := (presheafCotangentSimplicialModule φ.hom).map θ
  have h := η.naturality f
  have e : f.app (op V) (PresheafCotangent.generator (Poly φ n) (op V) x) =
      PresheafCotangent.generator (Poly φ m) (op V)
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map θ).left.right.app (op V) x) :=
    PresheafCotangent.augmentedModuleMap_generator _ _ _
  have h2 : (η.app _).app (op V) (f.app (op V) (PresheafCotangent.generator (Poly φ n) (op V) x)) =
      ((Simp φ).map θ).val.app (op V)
        ((η.app _).app (op V) (PresheafCotangent.generator (Poly φ n) (op V) x)) :=
    congr_arg (fun t => t.app (op V) (PresheafCotangent.generator (Poly φ n) (op V) x)) h
  rw [e] at h2
  have en : cotangentSheafGenerator φ n V x =
      (η.app _).app (op V) (PresheafCotangent.generator (Poly φ n) (op V) x) :=
    cotangentSheafGenerator_eq φ n V x
  have em : cotangentSheafGenerator φ m V
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map θ).left.right.app
          (op V) x) =
      (η.app _).app (op V) (PresheafCotangent.generator (Poly φ m) (op V)
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map θ).left.right.app
          (op V) x)) :=
    cotangentSheafGenerator_eq φ m V _
  rw [en, em]
  exact h2.symm


end

end HodgeAtoms.Stack
