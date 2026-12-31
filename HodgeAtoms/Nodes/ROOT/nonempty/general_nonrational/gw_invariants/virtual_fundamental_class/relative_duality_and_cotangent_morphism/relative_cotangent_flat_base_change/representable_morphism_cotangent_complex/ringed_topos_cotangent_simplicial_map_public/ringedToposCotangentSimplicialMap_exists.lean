module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_degree_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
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




/-- At a commutative square of ringed sites the simplicial cotangent module map
is the unique one whose adjoint sends each differential of a polynomial section
to the differential of its image under the coefficient and variable maps. -/
@[blueprint "ringed_topos_cotangent_simplicial_map"]
theorem ringedToposCotangentSimplicialMap_exists
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') :
    ∃! (k : Simp φ ⟶ Simp φ' ⋙ Sheaf.moduleDirectImage g),
      ∀ (n : ℕ) (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : (Poly φ n).left.right.obj (op V)),
        let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})
        let α := cotangentPulledBackRingSections g.geometric a p
        let β := cotangentPulledBackRingSections g.geometric g.structureMap p
        evaluateDirectImageSection (F := F.obj ((Simp φ').obj (op (SimplexCategory.mk n)))) g.geometric p
          ((k.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator φ n V x)) =
          cotangentSheafGenerator φ' n U
            ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
              (TauCeti.PolynomialResolution.map α β (n + 1)
                (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x))) := by
  -- Sections of a direct image are determined by their evaluations.
  have sec_ext : ∀ {F : Sheaf K (Type w)} {V : C} (s s' : (g.geometric.R.obj F).obj.obj (op V)),
      (∀ (U : D) (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U)),
        evaluateDirectImageSection g.geometric p s = evaluateDirectImageSection g.geometric p s') →
      s = s' := by
    intro F V s s' h
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm.injective
    apply (g.geometric.adj.homEquiv _ _).symm.injective
    ext U p
    exact h U.unop p
  -- A map out of a sheafified cotangent module is determined by the generators.
  have gen_ext : ∀ (n : ℕ) {M : SheafOfModules.{w} (ringCatSheaf B)}
      (f f' : (Simp φ).obj (op (SimplexCategory.mk n)) ⟶ M),
      (∀ (V : C) (x : (Poly φ n).left.right.obj (op V)),
        f.val.app (op V) (cotangentSheafGenerator φ n V x) =
          f'.val.app (op V) (cotangentSheafGenerator φ n V x)) → f = f' := by
    intro n M f f' h
    apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).homEquiv _ _).injective
    apply PresheafCotangent.augmentedModule_hom_ext (Poly φ n)
    intro V x
    have e : cotangentSheafGenerator φ n V.unop x =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
          (PresheafCotangent.augmentedModule (Poly φ n))).app V
          (PresheafCotangent.generator (Poly φ n) V x) :=
      cotangentSheafGenerator_eq φ n V.unop x
    have h2 := h V.unop x
    rw [e] at h2
    exact h2
  choose kn hkn using fun n => ringedToposCotangentDegreeMap_exists φ φ' g a comm n
  have hkn' : ∀ (n : ℕ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : (Poly φ n).left.right.obj (op V)),
      evaluateDirectImageSection g.geometric p
          ((kn n).val.app (op V) (cotangentSheafGenerator φ n V x)) =
        cotangentSheafGenerator φ' n U
          ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
            (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g.geometric a p)
              (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1)
              (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x))) := by
    intro n V U p x
    have eφ : cotangentSheafGenerator φ n V x =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
          (PresheafCotangent.augmentedModule (Poly φ n))).app (op V)
          (PresheafCotangent.generator (Poly φ n) (op V) x) :=
      cotangentSheafGenerator_eq φ n V x
    have eφ' : cotangentSheafGenerator φ' n U
          ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
            (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g.geometric a p)
              (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1)
              (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x))) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit.app
          (PresheafCotangent.augmentedModule (Poly φ' n))).app (op U)
          (PresheafCotangent.generator (Poly φ' n) (op U)
            ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
              (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g.geometric a p)
                (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1)
                (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x)))) :=
      cotangentSheafGenerator_eq φ' n U _
    rw [eφ, eφ']
    exact hkn n V U p x
  have nat : ∀ {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ'),
      (Simp φ).map θ ≫ kn Δ'.unop.len =
        kn Δ.unop.len ≫ (Sheaf.moduleDirectImage g).map ((Simp φ').map θ) := by
    intro Δ Δ' θ
    obtain ⟨⟨n⟩⟩ := Δ
    obtain ⟨⟨m⟩⟩ := Δ'
    apply gen_ext n
    intro V x
    apply sec_ext
    intro U p
    change evaluateDirectImageSection g.geometric p ((kn m).val.app (op V)
        (((Simp φ).map θ).val.app (op V) (cotangentSheafGenerator φ n V x))) =
      evaluateDirectImageSection g.geometric p
        (((Sheaf.moduleDirectImage g).map ((Simp φ').map θ)).val.app (op V)
          ((kn n).val.app (op V) (cotangentSheafGenerator φ n V x)))
    rw [cotangentSheafGenerator_map φ θ V x, hkn' m V U p]
    let Fsh := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    refine Eq.trans ?_ (evaluateDirectImageSection_map g.geometric (Fsh.map ((Simp φ').map θ)) p
      ((kn n).val.app (op V) (cotangentSheafGenerator φ n V x))).symm
    rw [hkn' n V U p x]
    refine Eq.trans ?_ (cotangentSheafGenerator_map φ' θ U _).symm
    congr 1
    exact presheafPolynomialStageMap_simplicial φ.hom φ'.hom _ _
      (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p) θ.unop x
  refine ⟨{ app := fun Δ => kn Δ.unop.len, naturality := fun _ _ θ => nat θ }, ?_, ?_⟩
  · intro n V U p x
    exact hkn' n V U p x
  · intro k' hk'
    apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    apply gen_ext n
    intro V x
    apply sec_ext
    intro U p
    exact (hk' n V U p x).trans (hkn' n V U p x).symm

end

end HodgeAtoms.Stack
