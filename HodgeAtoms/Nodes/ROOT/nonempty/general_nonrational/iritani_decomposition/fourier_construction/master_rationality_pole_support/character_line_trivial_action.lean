module

public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.torus_character_line_sections.api
import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_diff
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Right-translation action on trivial torsors and character lines

For a flat affine group scheme `G` locally of finite presentation over `S`, every `U`-point
`g : U ⟶ G` defines a canonical vertical automorphism `trivialTorsorRightTranslation G g` of
the trivial `G`-torsor over `U` sending the unit section to `g • sec`.

When `S = Spec K` for a field `K` and `Tgrp ≅ splitTorusOver S σ` is a split torus, we identify
the induced transition morphism of `torusCharacterLine split χ` on any vertical automorphism
corresponding to `trivialTorsorRightTranslation Tgrp g`: it is multiplication by the character
unit `charUnit split χ g`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry Polynomial
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section TrivialTorsorRightTranslation

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- An equivariant morphism `φ : E₁ ⟶ E₂` intertwines the point action `g • s`. -/
private lemma modHom_smul_comp {S : Scheme.{u}} {G E₁ E₂ : Over S}
    [GrpObj G] [ModObj G E₁] [ModObj G E₂] (φ : E₁ ⟶ E₂) [h : IsModHom G φ]
    {Z : Over S} (g : Z ⟶ G) (s : Z ⟶ E₁) :
    (g • s) ≫ φ = g • (s ≫ φ) := by
  have hmod : γ[G, E₁] ≫ φ = (G ◁ φ) ≫ γ[G, E₂] := h.smul_hom
  change (lift g s ≫ γ[G, E₁]) ≫ φ = lift g (s ≫ φ) ≫ γ[G, E₂]
  rw [Category.assoc, hmod, lift_whiskerLeft_assoc]

omit [IsAffineHom G.X.hom] in
/-- The base of `(trivialTorsorFunctor G).obj U` equals `U`. -/
private lemma ttfBaseEq (U : Over S) :
    ((trivialTorsorFunctor G).obj U).base = U :=
  Functor.congr_obj (trivialTorsorFunctor_forget G) U

omit [IsAffineHom G.X.hom] in
/-- The base map of `(trivialTorsorFunctor G).map f` is `f` conjugated by `ttfBaseEq`. -/
private lemma ttfMapBase {U' U : Over S} (f : U' ⟶ U) :
    ((trivialTorsorFunctor G).map f).base =
      eqToHom (ttfBaseEq G U') ≫ f ≫ eqToHom (ttfBaseEq G U).symm :=
  Functor.congr_hom (trivialTorsorFunctor_forget G) f

omit [IsAffineHom G.X.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- The image of the unit section under `g` is a section over `eqToHom (ttfBaseEq G U).symm`. -/
private lemma trivialTorsor_smul_sec_π {U : Over S} (g : U ⟶ G.X) :
    letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
      ((trivialTorsorFunctor G).obj U).fiber.act
    (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U)) ≫
      ((trivialTorsorFunctor G).obj U).fiber.π = eqToHom (ttfBaseEq G U).symm := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  let _ : IsFppfGTorsor (G := G.X) ((trivialTorsorFunctor G).obj U).fiber.π :=
    ((trivialTorsorFunctor G).obj U).fiber.isTorsor
  change (lift g (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U) ≫
      γ[G.X, _]) ≫ ((trivialTorsorFunctor G).obj U).fiber.π = _
  rw [Category.assoc, IsFppfGTorsor.actOver (G := G.X) (π := ((trivialTorsorFunctor G).obj U).fiber.π),
    ← Category.assoc, lift_snd, Category.assoc, (trivialTorsorPointedFamily G).sec_π U,
    Category.comp_id]

/-- Right translation by `g : U ⟶ G.X` on the trivial `G`-torsor over `U`: the unique
vertical automorphism of `(trivialTorsorFunctor G).obj U` carrying the unit section to
`(eqToHom _ ≫ g) • sec U`. -/
def trivialTorsorRightTranslation {U : Over S} (g : U ⟶ G.X) :
    (trivialTorsorFunctor G).obj U ⟶ (trivialTorsorFunctor G).obj U :=
  letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
    (eqToHom (ttfBaseEq G U).symm)
    (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
    (trivialTorsor_smul_sec_π G g) (ttfBaseEq G U)).choose

set_option backward.isDefEq.respectTransparency false in
/-- Right translation on the trivial torsor lies over the identity of its base. -/
theorem trivialTorsorRightTranslation_base {U : Over S} (g : U ⟶ G.X) :
    (trivialTorsorRightTranslation G g).base = 𝟙 ((trivialTorsorFunctor G).obj U).base := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  have h : (trivialTorsorRightTranslation G g).base =
      eqToHom (ttfBaseEq G U) ≫ eqToHom (ttfBaseEq G U).symm :=
    (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
      (eqToHom (ttfBaseEq G U).symm)
      (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
      (trivialTorsor_smul_sec_π G g) (ttfBaseEq G U)).choose_spec.1.1
  exact h.trans (by rw [eqToHom_trans, eqToHom_refl])

set_option backward.isDefEq.respectTransparency false in
/-- Right translation by `g` sends the unit section to `(eqToHom _ ≫ g) • sec U`. -/
theorem trivialTorsorRightTranslation_sec {U : Over S} (g : U ⟶ G.X) :
    letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
      ((trivialTorsorFunctor G).obj U).fiber.act
    (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map (trivialTorsorRightTranslation G g)).hom =
      (eqToHom (show ((trivialTorsorFunctor G).obj U).base = U from
          Functor.congr_obj (trivialTorsorFunctor_forget G) U) ≫ g) •
        (trivialTorsorPointedFamily G).sec U := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  have h : (trivialTorsorPointedFamily G).sec U ≫
        ((torsorTotalSpace G).map (trivialTorsorRightTranslation G g)).hom =
      eqToHom (ttfBaseEq G U) ≫
        (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U)) :=
    (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
      (eqToHom (ttfBaseEq G U).symm)
      (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
      (trivialTorsor_smul_sec_π G g) (ttfBaseEq G U)).choose_spec.1.2
  refine h.trans ?_
  rw [ModObj.comp_smul, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Right translation by the identity point is the identity automorphism. -/
theorem trivialTorsorRightTranslation_one (U : Over S) :
    trivialTorsorRightTranslation G (1 : U ⟶ G.X) = 𝟙 ((trivialTorsorFunctor G).obj U) := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  have huniq := (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
    (eqToHom (ttfBaseEq G U).symm)
    ((1 : U ⟶ G.X) • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
    (trivialTorsor_smul_sec_π G (1 : U ⟶ G.X)) (ttfBaseEq G U)).choose_spec.2
  symm
  apply huniq
  refine ⟨by simp, ?_⟩
  rw [(torsorTotalSpace G).map_id, Mod.id_hom', Category.comp_id, one_smul,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Helper: combine two `eqToHom`-conjugated point actions on an abstract `G`-module object. -/
private lemma smul_smul_of_comp_id {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {G E : C} [GrpObj G] [ModObj G E]
    {U B : C} (e : B ⟶ U) (g₁ g₂ : U ⟶ G) (sec : B ⟶ E) :
    (e ≫ g₁) • ((e ≫ g₂) • sec) = (e ≫ (g₁ * g₂)) • sec := by
  rw [← mul_smul, ← MonObj.comp_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: an endomorphism of the trivial `G`-torsor over `𝟙` sending `sec U` to
`(eqToHom _ ≫ g) • sec U` equals `trivialTorsorRightTranslation G g`. -/
private lemma trivialTorsorRightTranslation_eq_of_sec {U : Over S} (g : U ⟶ G.X)
    (α : (trivialTorsorFunctor G).obj U ⟶ (trivialTorsorFunctor G).obj U)
    (hbase : α.base = 𝟙 ((trivialTorsorFunctor G).obj U).base)
    (hsec : letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
        ((trivialTorsorFunctor G).obj U).fiber.act
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map α).hom =
        (eqToHom (ttfBaseEq G U) ≫ g) • (trivialTorsorPointedFamily G).sec U) :
    α = trivialTorsorRightTranslation G g := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  have huniq := (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
    (eqToHom (ttfBaseEq G U).symm)
    (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
    (trivialTorsor_smul_sec_π G g) (ttfBaseEq G U)).choose_spec.2
  apply huniq
  refine ⟨hbase.trans (by rw [eqToHom_trans, eqToHom_refl]), ?_⟩
  rw [hsec, ModObj.comp_smul, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Helper: naturality of `eqToHom`-conjugated point actions on an abstract `G`-module object. -/
private lemma naturality_smul_of_iso {S : Scheme.{u}} {G E : Over S} [GrpObj G] [ModObj G E]
    {U' U B' B : Over S} (e' : B' ⟶ U') (e : B ⟶ U) (ei : U ⟶ B)
    (eie : ei ≫ e = 𝟙 U) (f : U' ⟶ U) (g : U ⟶ G) (sec : B ⟶ E) :
    (e' ≫ f ≫ ei) ≫ ((e ≫ g) • sec) = e' ≫ (f ≫ (g • (ei ≫ sec))) := by
  rw [ModObj.comp_smul, Category.assoc, Category.assoc, ← Category.assoc ei e g,
    eie, Category.id_comp, ModObj.comp_smul, ModObj.comp_smul]
  simp only [Category.assoc]

/-- Helper: left-hand side of naturality for `eqToHom`-conjugated point actions. -/
private lemma naturality_smul_left_of_iso {S : Scheme.{u}} {G E : Over S} [GrpObj G] [ModObj G E]
    {U' U B' B : Over S} (e' : B' ⟶ U') (ei : U ⟶ B)
    (f : U' ⟶ U) (g : U ⟶ G) (sec : B ⟶ E) :
    (e' ≫ f ≫ g) • ((e' ≫ f ≫ ei) ≫ sec) = e' ≫ (f ≫ (g • (ei ≫ sec))) := by
  rw [ModObj.comp_smul, ModObj.comp_smul]
  simp only [Category.assoc]

omit [IsAffineHom G.X.hom] in
/-- Helper: action of a composition of two endomorphisms of the trivial torsor on the unit section,
abstracted over `α₁, α₂` so the kernel does not unfold `trivialTorsorRightTranslation`. -/
private lemma trivialTorsorRightTranslation_mul_sec {U : Over S} (g₁ g₂ : U ⟶ G.X)
    (α₁ α₂ : (trivialTorsorFunctor G).obj U ⟶ (trivialTorsorFunctor G).obj U)
    (h₁ : letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
        ((trivialTorsorFunctor G).obj U).fiber.act
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map α₁).hom =
        (eqToHom (ttfBaseEq G U) ≫ g₁) • (trivialTorsorPointedFamily G).sec U)
    (h₂ : letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
        ((trivialTorsorFunctor G).obj U).fiber.act
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map α₂).hom =
        (eqToHom (ttfBaseEq G U) ≫ g₂) • (trivialTorsorPointedFamily G).sec U) :
    letI : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
      ((trivialTorsorFunctor G).obj U).fiber.act
    (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map (α₁ ≫ α₂)).hom =
      (eqToHom (ttfBaseEq G U) ≫ (g₁ * g₂)) • (trivialTorsorPointedFamily G).sec U := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  let _ : IsModHom G.X ((torsorTotalSpace G).map α₂).hom :=
    ((torsorTotalSpace G).map α₂).isModHom
  rw [(torsorTotalSpace G).map_comp, Mod.comp_hom', ← Category.assoc, h₁,
    modHom_smul_comp, h₂]
  exact smul_smul_of_comp_id (eqToHom (ttfBaseEq G U)) g₁ g₂ ((trivialTorsorPointedFamily G).sec U)

/-- Right translations compose via multiplication in `G`. -/
theorem trivialTorsorRightTranslation_mul {U : Over S} (g₁ g₂ : U ⟶ G.X) :
    trivialTorsorRightTranslation G g₁ ≫ trivialTorsorRightTranslation G g₂ =
      trivialTorsorRightTranslation G (g₁ * g₂) := by
  have hbase : (trivialTorsorRightTranslation G g₁ ≫ trivialTorsorRightTranslation G g₂).base =
      𝟙 ((trivialTorsorFunctor G).obj U).base := by
    change (trivialTorsorRightTranslation G g₁).base ≫ (trivialTorsorRightTranslation G g₂).base = _
    rw [trivialTorsorRightTranslation_base, trivialTorsorRightTranslation_base, Category.id_comp]
  exact trivialTorsorRightTranslation_eq_of_sec G (g₁ * g₂)
    (trivialTorsorRightTranslation G g₁ ≫ trivialTorsorRightTranslation G g₂) hbase
    (trivialTorsorRightTranslation_mul_sec G g₁ g₂
      (trivialTorsorRightTranslation G g₁) (trivialTorsorRightTranslation G g₂)
      (trivialTorsorRightTranslation_sec G g₁) (trivialTorsorRightTranslation_sec G g₂))

set_option backward.isDefEq.respectTransparency false in
/-- Right translation is natural with respect to base change `f : U' ⟶ U`. -/
theorem trivialTorsorRightTranslation_naturality {U' U : Over S} (f : U' ⟶ U) (g : U ⟶ G.X) :
    trivialTorsorRightTranslation G (f ≫ g) ≫ (trivialTorsorFunctor G).map f =
      (trivialTorsorFunctor G).map f ≫ trivialTorsorRightTranslation G g := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U').fiber.E :=
    ((trivialTorsorFunctor G).obj U').fiber.act
  let f' : U' ⟶ ((trivialTorsorFunctor G).obj U).base := f ≫ eqToHom (ttfBaseEq G U).symm
  let s' : U' ⟶ ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)).X :=
    f ≫ (g • (eqToHom (ttfBaseEq G U).symm ≫ (trivialTorsorPointedFamily G).sec U))
  have hsπ : s' ≫ ((trivialTorsorFunctor G).obj U).fiber.π = f' := by
    dsimp only [s', f']
    rw [Category.assoc, trivialTorsor_smul_sec_π G g]
  obtain ⟨h₀, -, huniq⟩ := trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
    f' s' hsπ (ttfBaseEq G U')
  have h1 : trivialTorsorRightTranslation G (f ≫ g) ≫ (trivialTorsorFunctor G).map f = h₀ := by
    apply huniq
    refine ⟨?_, ?_⟩
    · change (trivialTorsorRightTranslation G (f ≫ g)).base ≫ ((trivialTorsorFunctor G).map f).base = _
      rw [trivialTorsorRightTranslation_base, Category.id_comp, ttfMapBase]
    · rw [(torsorTotalSpace G).map_comp, Mod.comp_hom', ← Category.assoc,
        trivialTorsorRightTranslation_sec]
      let _ : IsModHom G.X ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map f)).hom :=
        ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map f)).isModHom
      rw [modHom_smul_comp, (trivialTorsorPointedFamily G).sec_map f, ttfMapBase]
      exact naturality_smul_left_of_iso (eqToHom (ttfBaseEq G U')) (eqToHom (ttfBaseEq G U).symm)
        f g ((trivialTorsorPointedFamily G).sec U)
  have h2 : (trivialTorsorFunctor G).map f ≫ trivialTorsorRightTranslation G g = h₀ := by
    apply huniq
    refine ⟨?_, ?_⟩
    · change ((trivialTorsorFunctor G).map f).base ≫ (trivialTorsorRightTranslation G g).base = _
      rw [trivialTorsorRightTranslation_base, Category.comp_id, ttfMapBase]
    · rw [(torsorTotalSpace G).map_comp, Mod.comp_hom', ← Category.assoc,
        (trivialTorsorPointedFamily G).sec_map f, Category.assoc,
        trivialTorsorRightTranslation_sec, ttfMapBase]
      exact naturality_smul_of_iso (eqToHom (ttfBaseEq G U')) (eqToHom (ttfBaseEq G U))
        (eqToHom (ttfBaseEq G U).symm) (by rw [eqToHom_trans, eqToHom_refl])
        f g ((trivialTorsorPointedFamily G).sec U)
  exact h1.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
/-- Every endomorphism of the trivial `G`-torsor over the identity of its base is right translation
by a unique point `g : U ⟶ G.X`. -/
theorem trivialTorsorRightTranslation_existsUnique {U : Over S}
    (α : (trivialTorsorFunctor G).obj U ⟶ (trivialTorsorFunctor G).obj U)
    (hα : α.base = 𝟙 ((trivialTorsorFunctor G).obj U).base) :
    ∃! g : U ⟶ G.X, α = trivialTorsorRightTranslation G g := by
  let _ : ModObj G.X ((trivialTorsorFunctor G).obj U).fiber.E :=
    ((trivialTorsorFunctor G).obj U).fiber.act
  let _ : IsFppfGTorsor (G := G.X) ((trivialTorsorFunctor G).obj U).fiber.π :=
    ((trivialTorsorFunctor G).obj U).fiber.isTorsor
  let sec := (trivialTorsorPointedFamily G).sec U
  have hπ : (sec ≫ ((torsorTotalSpace G).map α).hom) ≫
      ((trivialTorsorFunctor G).obj U).fiber.π = sec ≫
      ((trivialTorsorFunctor G).obj U).fiber.π := by
    rw [Category.assoc, torsorTotalSpace_map_π α, hα, Category.comp_id]
  let g₀ : ((trivialTorsorFunctor G).obj U).base ⟶ G.X :=
    torsorDiff (G := G.X) ((trivialTorsorFunctor G).obj U).fiber.π
      sec (sec ≫ ((torsorTotalSpace G).map α).hom) hπ
  have hg₀ : g₀ • sec = sec ≫ ((torsorTotalSpace G).map α).hom :=
    torsorDiff_smul (G := G.X) ((trivialTorsorFunctor G).obj U).fiber.π
      sec (sec ≫ ((torsorTotalSpace G).map α).hom) hπ
  let g : U ⟶ G.X := eqToHom (ttfBaseEq G U).symm ≫ g₀
  refine ⟨g, ?_, ?_⟩
  · have huniq := (trivialTorsorFunctor_existsUnique_hom G ((trivialTorsorFunctor G).obj U)
      (eqToHom (ttfBaseEq G U).symm)
      (g • (eqToHom (ttfBaseEq G U).symm ≫ sec))
      (trivialTorsor_smul_sec_π G g) (ttfBaseEq G U)).choose_spec.2
    apply huniq
    refine ⟨by simpa using hα, ?_⟩
    rw [ModObj.comp_smul]
    dsimp only [g]
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, hg₀]
  · intro g' hg'
    have hdiff : eqToHom (ttfBaseEq G U) ≫ g' = g₀ := by
      apply eq_torsorDiff (G := G.X) ((trivialTorsorFunctor G).obj U).fiber.π
        sec (sec ≫ ((torsorTotalSpace G).map α).hom) hπ
      rw [hg']
      exact (trivialTorsorRightTranslation_sec G g').symm
    change g' = eqToHom (ttfBaseEq G U).symm ≫ g₀
    rw [← hdiff, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end TrivialTorsorRightTranslation

section CharacterLineAction

variable {K : Type u} [Field K] {σ : Type u} [Finite σ]
variable {Tgrp : Grp (Over (Spec (CommRingCat.of K)))}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BT" => quotientStackOver T (Over.mk (𝟙 (Spec (CommRingCat.of K))))
local notation "BG" => quotientSlice T (Over.mk (𝟙 (Spec (CommRingCat.of K))))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice T (Over.mk (𝟙 (Spec (CommRingCat.of K)))))

private abbrev baseA1 (K : Type u) [Field K] : Over (Spec (CommRingCat.of K)) :=
  Over.mk ((AffineSpace (ULift.{u} (Fin 1)) (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K))

/-- Functoriality of `L.carrier.val.map` on sections, isolated to avoid expensive `whnf`. -/
private lemma carrier_map_comp {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {a b c : Z.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c)
    (s : L.carrier.val.obj (op c)) :
    L.carrier.val.map f.op (L.carrier.val.map g.op s) = L.carrier.val.map (f ≫ g).op s := by
  have h := ConcreteCategory.congr_hom
    ((L.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp g.op f.op) s
  exact h.symm

/-- Scalar multiplication of a section of `L.carrier.val.obj (op y)` by a global function
`r : Γ(y.base, ⊤)`, isolated from `StackBigFlatSite.structureSheaf` so goals stay clean. -/
private def gammaSmul {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {y : Z.toSchPseudofunctor.CoGrothendieck} (r : Γ(y.base, ⊤))
    (s : L.carrier.val.obj (op y)) : L.carrier.val.obj (op y) :=
  (show (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y) from r) • s

/-- Semilinearity of `L.carrier.val.map` on `gammaSmul` with explicit base-map, scalar, and
section rewrites, avoiding expensive `whnf`. -/
private lemma carrier_map_smul_gamma_of_eq {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {a b : Z.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) {g : a.base ⟶ b.base}
    (hfg : f.base = g) (r : Γ(b.base, ⊤)) (r' : Γ(a.base, ⊤))
    (hr : g.appTop.hom r = r')
    {s : L.carrier.val.obj (op b)} {s' : L.carrier.val.obj (op a)}
    (hs : L.carrier.val.map f.op s = s') :
    L.carrier.val.map f.op (gammaSmul L r s) = gammaSmul L r' s' := by
  subst hfg
  subst hr
  subst hs
  exact L.carrier.val.map_smul f.op r s

/-- Commuting square of CoGrothendieck morphisms induces commuting pullback on carrier sections. -/
private lemma carrier_map_of_comm {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {a b : Z.toSchPseudofunctor.CoGrothendieck}
    (α' : a ⟶ a) (lf : a ⟶ b) (α : b ⟶ b) (hcomm : α' ≫ lf = lf ≫ α)
    (s : L.carrier.val.obj (op b)) (s' : L.carrier.val.obj (op a))
    (hs : L.carrier.val.map lf.op s = s') :
    L.carrier.val.map α'.op s' = L.carrier.val.map lf.op (L.carrier.val.map α.op s) :=
  (congrArg (L.carrier.val.map α'.op) hs.symm).trans
    ((carrier_map_comp L α' lf s).trans
      ((congrArg (fun m : a ⟶ b => L.carrier.val.map m.op s) hcomm).trans
        (carrier_map_comp L lf α s).symm))

/-- Commuting square of CoGrothendieck morphisms induces commuting pullback on carrier sections
with a global-function scalar action, isolated over an abstract stack `Z`. -/
private lemma carrier_map_comm_smul {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {a b : Z.toSchPseudofunctor.CoGrothendieck}
    (α' : a ⟶ a) (lf : a ⟶ b) (α : b ⟶ b) (hcomm : α' ≫ lf = lf ≫ α)
    {g : a.base ⟶ b.base} (hfg : lf.base = g)
    (c : Γ(b.base, ⊤)) (c' : Γ(a.base, ⊤)) (hc' : g.appTop.hom c = c')
    (s : L.carrier.val.obj (op b)) (s' : L.carrier.val.obj (op a))
    (hs : L.carrier.val.map lf.op s = s')
    (hα : L.carrier.val.map α.op s = gammaSmul L c s) :
    L.carrier.val.map α'.op s' = gammaSmul L c' s' :=
  (carrier_map_of_comm L α' lf α hcomm s s' hs).trans
    ((congrArg (L.carrier.val.map lf.op) hα).trans
      (carrier_map_smul_gamma_of_eq L lf hfg c c' hc' hs))

/-- Multiply two global-function scalar actions on a section of `L.carrier.val.obj (op a)`. -/
private lemma carrier_smul_smul_gamma {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) {a : Z.toSchPseudofunctor.CoGrothendieck}
    (r₁ r₂ r₃ : Γ(a.base, ⊤)) (hr : r₁ * r₂ = r₃) (s : L.carrier.val.obj (op a)) :
    gammaSmul L r₁ (gammaSmul L r₂ s) = gammaSmul L r₃ s := by
  subst hr
  let R := (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op a)
  exact smul_smul (show R from r₁) (show R from r₂) s

/-- `sliceExtensionTotalComparison BG` typed directly on `(BT).X.toSchPseudofunctor.CoGrothendieck`
so that every object and morphism below lives in one syntactic category without unfolding `BT`. -/
private def ΩBT : (BT).X.toSchPseudofunctor.CoGrothendieck ⥤
    (quotientSlice T (Over.mk (𝟙 (Spec (CommRingCat.of K))))).CoGrothendieck :=
  sliceExtensionTotalComparison BG

omit [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
private lemma ΩBT_isEquivalence : (ΩBT (Tgrp := Tgrp)).IsEquivalence :=
  sliceExtensionTotalComparison_isEquivalence BG

omit [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
private lemma ΩBT_map_base_left {y' y : (BT).X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    eqToHom y'.fiber.2.symm ≫ ((ΩBT (Tgrp := Tgrp)).map f).base.left ≫ eqToHom y.fiber.2 = f.base :=
  sliceExtensionTotalComparison_map_base_left BG f

private lemma torusCharacterLine_sections_equiv_BT
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ) :
    letI := characterAct split χ
    ∃ ε : ∀ y : (BT).X.toSchPseudofunctor.CoGrothendieck,
        (torusCharacterLine split χ).carrier.val.obj (op y) →
        ((torsorTotalSpace Tgrp).obj ((ΩBT (Tgrp := Tgrp)).obj y) ⟶
          ({ X := baseA1 K, mod := inferInstance } : Mod (Over (Spec (CommRingCat.of K))) T)),
      (∀ y, Function.Bijective (ε y)) ∧
      ∀ {y' y : (BT).X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
        (s : (torusCharacterLine split χ).carrier.val.obj (op y)),
        ε y' ((torusCharacterLine split χ).carrier.val.map f.op s) =
          (torsorTotalSpace Tgrp).map ((ΩBT (Tgrp := Tgrp)).map f) ≫ ε y s :=
  torusCharacterLine_sections_equiv split χ

/-- The object of `(BT).X.toSchPseudofunctor.CoGrothendieck` over `V` carrying the trivial
`Tgrp`-torsor for `x : V ⟶ Spec K`, with `ΩBT.obj (trivialTorsorObj x) = (trivialTorsorFunctor Tgrp).obj (Over.mk x)`
and `(trivialTorsorObj x).base = V` definitionally. -/
private def trivialTorsorObj {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) :
    (BT).X.toSchPseudofunctor.CoGrothendieck :=
  ⟨V, ⟨(trivialTorsorFunctor Tgrp).obj (Over.mk x),
    congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))⟩⟩

/-- Lift of a morphism `f : V' ⟶ V` over `Spec K` to a morphism
`trivialTorsorObj x' ⟶ trivialTorsorObj x` in `(BT).X.toSchPseudofunctor.CoGrothendieck`. -/
private def trivialTorsorLift {V' V : Scheme.{u}}
    {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') :
    trivialTorsorObj (Tgrp := Tgrp) x' ⟶ trivialTorsorObj (Tgrp := Tgrp) x := by
  letI : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  exact (ΩBT (Tgrp := Tgrp)).preimage
    ((trivialTorsorFunctor Tgrp).map (Over.homMk f hf : Over.mk x' ⟶ Over.mk x))

private lemma trivialTorsorLift_map {V' V : Scheme.{u}}
    {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') :
    (ΩBT (Tgrp := Tgrp)).map (trivialTorsorLift (Tgrp := Tgrp) f hf) =
      (trivialTorsorFunctor Tgrp).map (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) := by
  let _ : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  exact Functor.map_preimage (ΩBT (Tgrp := Tgrp)) _

private lemma trivialTorsorLift_base {V' V : Scheme.{u}}
    {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') :
    (trivialTorsorLift (Tgrp := Tgrp) f hf).base = f := by
  have h := ΩBT_map_base_left (Tgrp := Tgrp) (trivialTorsorLift (Tgrp := Tgrp) f hf)
  rw [trivialTorsorLift_map, ttfMapBase] at h
  have hl : (eqToHom (ttfBaseEq Tgrp (Over.mk x')) ≫
        (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫
        eqToHom (ttfBaseEq Tgrp (Over.mk x)).symm).left =
      eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x'))) ≫ f ≫
        eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))).symm := by
    simp [Over.comp_left]
  rw [hl] at h
  refine h.symm.trans ?_
  change eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x'))).symm ≫
      (eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x'))) ≫ f ≫
        eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))).symm) ≫
      eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))) = f
  rw [← Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma trivialTorsorLift_comp {V'' V' V : Scheme.{u}}
    {x'' : V'' ⟶ Spec (CommRingCat.of K)} {x' : V' ⟶ Spec (CommRingCat.of K)}
    {x : V ⟶ Spec (CommRingCat.of K)}
    (f₁ : V'' ⟶ V') (hf₁ : f₁ ≫ x' = x'') (f₂ : V' ⟶ V) (hf₂ : f₂ ≫ x = x') :
    trivialTorsorLift (Tgrp := Tgrp) f₁ hf₁ ≫ trivialTorsorLift (Tgrp := Tgrp) f₂ hf₂ =
      trivialTorsorLift (Tgrp := Tgrp) (f₁ ≫ f₂) (by rw [Category.assoc, hf₂, hf₁]) := by
  let _ : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  apply (ΩBT (Tgrp := Tgrp)).map_injective
  rw [(ΩBT (Tgrp := Tgrp)).map_comp, trivialTorsorLift_map, trivialTorsorLift_map, trivialTorsorLift_map]
  exact ((trivialTorsorFunctor Tgrp).map_comp
    (Over.homMk f₁ hf₁ : Over.mk x'' ⟶ Over.mk x')
    (Over.homMk f₂ hf₂ : Over.mk x' ⟶ Over.mk x)).symm

/-- Lift of `trivialTorsorRightTranslation Tgrp g` to `(BT).X.toSchPseudofunctor.CoGrothendieck`. -/
private def trivialTorsorRightTranslationLift {V : Scheme.{u}}
    {x : V ⟶ Spec (CommRingCat.of K)} (g : Over.mk x ⟶ Tgrp.X) :
    trivialTorsorObj (Tgrp := Tgrp) x ⟶ trivialTorsorObj (Tgrp := Tgrp) x := by
  letI : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  exact (ΩBT (Tgrp := Tgrp)).preimage (trivialTorsorRightTranslation Tgrp g)

private lemma trivialTorsorRightTranslationLift_map {V : Scheme.{u}}
    {x : V ⟶ Spec (CommRingCat.of K)} (g : Over.mk x ⟶ Tgrp.X) :
    (ΩBT (Tgrp := Tgrp)).map (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g) =
      trivialTorsorRightTranslation Tgrp g := by
  let _ : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  exact Functor.map_preimage (ΩBT (Tgrp := Tgrp)) _

private lemma trivialTorsorRightTranslationLift_base {V : Scheme.{u}}
    {x : V ⟶ Spec (CommRingCat.of K)} (g : Over.mk x ⟶ Tgrp.X) :
    (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g).base = 𝟙 V := by
  have h := ΩBT_map_base_left (Tgrp := Tgrp)
    (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g)
  rw [trivialTorsorRightTranslationLift_map, trivialTorsorRightTranslation_base] at h
  refine h.symm.trans ?_
  change eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))).symm ≫
    𝟙 _ ≫ eqToHom (congrArg Over.left (ttfBaseEq Tgrp (Over.mk x))) = 𝟙 V
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  rfl

private lemma trivialTorsorRightTranslationLift_naturality
    {V' V : Scheme.{u}} {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') (g : Over.mk x ⟶ Tgrp.X)
    (g' : Over.mk x' ⟶ Tgrp.X) (hg' : g' = (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫ g) :
    trivialTorsorRightTranslationLift (Tgrp := Tgrp) g' ≫
        trivialTorsorLift (Tgrp := Tgrp) f hf =
      trivialTorsorLift (Tgrp := Tgrp) f hf ≫
        trivialTorsorRightTranslationLift (Tgrp := Tgrp) g := by
  subst hg'
  let _ : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  apply (ΩBT (Tgrp := Tgrp)).map_injective
  have h1 : (ΩBT (Tgrp := Tgrp)).map (trivialTorsorRightTranslationLift (Tgrp := Tgrp)
      ((Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫ g) ≫
      trivialTorsorLift (Tgrp := Tgrp) f hf) =
      trivialTorsorRightTranslation Tgrp ((Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫ g) ≫
        (trivialTorsorFunctor Tgrp).map (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) := by
    refine ((ΩBT (Tgrp := Tgrp)).map_comp _ _).trans ?_
    rw [trivialTorsorRightTranslationLift_map, trivialTorsorLift_map]
    rfl
  have h2 : (ΩBT (Tgrp := Tgrp)).map (trivialTorsorLift (Tgrp := Tgrp) f hf ≫
      trivialTorsorRightTranslationLift (Tgrp := Tgrp) g) =
      (trivialTorsorFunctor Tgrp).map (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫
        trivialTorsorRightTranslation Tgrp g := by
    refine ((ΩBT (Tgrp := Tgrp)).map_comp _ _).trans ?_
    rw [trivialTorsorLift_map, trivialTorsorRightTranslationLift_map]
    rfl
  exact h1.trans ((trivialTorsorRightTranslation_naturality Tgrp
    (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) g).trans h2.symm)

omit [IsAffineHom Tgrp.X.hom] in
/-- Naturality of the unit section of the trivial torsor composed with an equivariant map. -/
private lemma sec_map_comp_hom {V' V : Scheme.{u}}
    {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') {E : Mod (Over (Spec (CommRingCat.of K))) T}
    (φ : (torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj (Over.mk x)) ⟶ E) :
    eqToHom (ttfBaseEq Tgrp (Over.mk x')).symm ≫
        (trivialTorsorPointedFamily Tgrp).sec (Over.mk x') ≫
        ((torsorTotalSpace Tgrp).map ((trivialTorsorFunctor Tgrp).map
          (Over.homMk f hf : Over.mk x' ⟶ Over.mk x))).hom ≫ φ.hom =
      (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫
        (eqToHom (ttfBaseEq Tgrp (Over.mk x)).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk x) ≫ φ.hom) := by
  rw [← Category.assoc ((trivialTorsorPointedFamily Tgrp).sec _),
    (trivialTorsorPointedFamily Tgrp).sec_map (Over.homMk f hf : Over.mk x' ⟶ Over.mk x),
    ttfMapBase]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- An arrow in `BT` whose `ΩBT`-image lies over `eqToHom h` has underlying scheme map `eqToHom`. -/
private lemma ΩBT_base_eq_id {y' y : (BT).X.toSchPseudofunctor.CoGrothendieck}
    (hbase : y'.base = y.base) (f : y' ⟶ y)
    (h : ((ΩBT (Tgrp := Tgrp)).obj y').base.left = ((ΩBT (Tgrp := Tgrp)).obj y).base.left)
    (hf : ((ΩBT (Tgrp := Tgrp)).map f).base.left = eqToHom h) :
    f.base = eqToHom hbase := by
  have h1 := ΩBT_map_base_left (Tgrp := Tgrp) f
  rw [hf] at h1
  refine h1.symm.trans ?_
  rw [eqToHom_trans_assoc, eqToHom_trans]

/-- Action of right translation on the unit section composed with an equivariant map. -/
private lemma sec_rightTranslation_comp_hom {V : Scheme.{u}}
    {x : V ⟶ Spec (CommRingCat.of K)} (g : Over.mk x ⟶ Tgrp.X)
    {E : Mod (Over (Spec (CommRingCat.of K))) T}
    (φ : (torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj (Over.mk x)) ⟶ E) :
    eqToHom (ttfBaseEq Tgrp (Over.mk x)).symm ≫
        (trivialTorsorPointedFamily Tgrp).sec (Over.mk x) ≫
        ((torsorTotalSpace Tgrp).map (trivialTorsorRightTranslation Tgrp g)).hom ≫ φ.hom =
      g • (eqToHom (ttfBaseEq Tgrp (Over.mk x)).symm ≫
        (trivialTorsorPointedFamily Tgrp).sec (Over.mk x) ≫ φ.hom) := by
  let _ : ModObj T ((trivialTorsorFunctor Tgrp).obj (Over.mk x)).fiber.E :=
    ((trivialTorsorFunctor Tgrp).obj (Over.mk x)).fiber.act
  let _ : IsModHom T φ.hom := φ.isModHom
  rw [← Category.assoc ((trivialTorsorPointedFamily Tgrp).sec _),
    trivialTorsorRightTranslation_sec, modHom_smul_comp, ModObj.comp_smul,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Coordinate naturality of `AffineSpace.homOverEquiv` along an over-scheme equation. -/
private lemma affineSpace_coord_of_over_eq {V' V : Scheme.{u}}
    [V'.Over (Spec (CommRingCat.of K))] [V.Over (Spec (CommRingCat.of K))]
    (f : V' ⟶ V) (hf : f ≫ (V ↘ Spec (CommRingCat.of K)) = (V' ↘ Spec (CommRingCat.of K)))
    (p' : Over.mk (V' ↘ Spec (CommRingCat.of K)) ⟶ baseA1 K)
    (p : Over.mk (V ↘ Spec (CommRingCat.of K)) ⟶ baseA1 K)
    (hp : p' = (Over.homMk f hf :
      Over.mk (V' ↘ Spec (CommRingCat.of K)) ⟶ Over.mk (V ↘ Spec (CommRingCat.of K))) ≫ p) :
    AffineSpace.homOverEquiv (Spec (CommRingCat.of K)) ⟨p'.left, ⟨p'.w⟩⟩ ⟨0⟩ =
      f.appTop.hom (AffineSpace.homOverEquiv (Spec (CommRingCat.of K)) ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩) := by
  subst hp
  rw [AffineSpace.homOverEquiv_apply, AffineSpace.homOverEquiv_apply]
  change (f ≫ p.left).appTop.hom _ = _
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Conjugating an endomorphism along `preimageIso` of an equivalence functor. -/
private lemma preimageIso_conj {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] {y yx : C} {α : y ⟶ y} {αx : yx ⟶ yx}
    (e : F.obj y ≅ F.obj yx) (hα : F.map α = e.hom ≫ F.map αx ≫ e.inv) :
    α ≫ (F.preimageIso e).hom = (F.preimageIso e).hom ≫ αx := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, hα]
  change (e.hom ≫ F.map αx ≫ e.inv) ≫ F.map (F.preimage e.hom) =
    F.map (F.preimage e.hom) ≫ F.map αx
  rw [F.map_preimage, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- On the trivial torsor over `Spec K`, the character line `torusCharacterLine split χ` is
trivial. -/
private lemma torusCharacterLine_trivial_over_base
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ) :
    Nonempty (𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj) := by
  let S := Spec (CommRingCat.of K)
  let yS := trivialTorsorObj (Tgrp := Tgrp) (𝟙 S)
  obtain ⟨D, ⟨eD⟩⟩ := torusCharacterLine_cocycleLine split χ yS
  let P := ((Ω).obj yS).fiber
  let b := (sliceExtensionTotalComparisonProjection BG).app yS
  let sec := (trivialTorsorPointedFamily Tgrp).sec (Over.mk (𝟙 S))
  have hsec_π : sec.left ≫ P.π.left =
      𝟙 ((trivialTorsorFunctor Tgrp).obj (Over.mk (𝟙 S))).base.left :=
    congrArg CommaMorphism.left ((trivialTorsorPointedFamily Tgrp).sec_π (Over.mk (𝟙 S)))
  have hsec : (b.inv ≫ sec.left) ≫ (P.π.left ≫ b.hom) = 𝟙 S := by
    rw [Category.assoc, ← Category.assoc sec.left P.π.left b.hom, hsec_π, Category.id_comp,
      Iso.inv_hom_id]
    rfl
  let trivS : (Scheme.Modules.pullback (𝟙 S)).obj D.line.obj ≅ 𝟙_ S.Modules :=
    lineTrivAt D.triv (b.inv ≫ sec.left) hsec
  exact ⟨trivS.symm ≪≫ (Scheme.Modules.pullbackId S).app D.line.obj ≪≫ eD.symm⟩

/-- Section of `L.carrier.val.obj (op y)` attached to a morphism
`s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj`. -/
private def sectionOfUnitHom {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    L.carrier.val.obj (op y) :=
  (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
    (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ s))

private lemma sectionOfUnitHom_injective {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    Function.Injective (sectionOfUnitHom L y) := by
  intro s₁ s₂ h
  have h1 : (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ s₁)) =
    (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ s₂)) := by
    have hL := congrArg ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) h
    have hid : ∀ x, ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))))
        (((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))) x) = x :=
      fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).inv_hom_id
    exact ((hid _).symm.trans hL).trans (hid _)
  have h2 : Scheme.Modules.unitHomEquivTop _ s₁ = Scheme.Modules.unitHomEquivTop _ s₂ := by
    have hL := congrArg (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤)) h1
    have hid : ∀ x, (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤))
        ((((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)) x) = x :=
      fun x => congrArg (fun α => α.val.app (op ⊤) x)
        ((Scheme.Modules.pullbackId y.base).inv_hom_id_app (L.pullback y).obj)
    exact ((hid _).symm.trans hL).trans (hid _)
  exact (Scheme.Modules.unitHomEquivTop _).injective h2

private lemma globalSectionsSmul_unit_appTop {X : Scheme.{u}} (r : Γ(X, ⊤)) :
    ((Scheme.Modules.globalSectionsSmul (𝟙_ X.Modules) r).val.app (op ⊤)) (1 : Γ(X, ⊤)) = r := by
  have h := ConcreteCategory.congr_hom
    (Scheme.Modules.globalSectionsSmul_app (𝟙_ X.Modules) r ⊤) (1 : Γ(X, ⊤))
  refine h.trans ?_
  have hle : (⊤ : X.Opens).leTop = 𝟙 (⊤ : X.Opens) := rfl
  have hmap : X.presheaf.map (⊤ : X.Opens).leTop.op r = r := by
    rw [hle, op_id, X.presheaf.map_id]
    rfl
  rw [hmap]
  exact mul_one r

set_option backward.isDefEq.respectTransparency false in
/-- Scaling `sectionOfUnitHom L y s` by `r ∈ Γ(y.base, ⊤)` corresponds to precomposing `s`
with `Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r`. -/
private lemma sectionOfUnitHom_smul {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck)
    (r : Γ(y.base, ⊤)) (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    gammaSmul L r (sectionOfUnitHom L y s) =
    sectionOfUnitHom L y (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s) := by
  have hunit : Scheme.Modules.unitHomEquivTop (L.pullback y).obj
        (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s) =
      r • Scheme.Modules.unitHomEquivTop (L.pullback y).obj s := by
    rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    change (s.val.app (op ⊤)) ((Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r).val.app (op ⊤)
      (1 : Γ(y.base, ⊤))) = r • (s.val.app (op ⊤)) (1 : Γ(y.base, ⊤))
    rw [globalSectionsSmul_unit_appTop r]
    have hm := (s.val.app (op ⊤)).hom.map_smul r (1 : Γ(y.base, ⊤))
    rw [smul_eq_mul, mul_one] at hm
    exact hm
  have h1 := (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)).hom.map_smul
    r (Scheme.Modules.unitHomEquivTop (L.pullback y).obj s)
  have h2 := ((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))).hom.map_smul r
    (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop (L.pullback y).obj s))
  exact h2.symm.trans (congrArg ((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))
    (h1.symm.trans (congrArg (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤))
      hunit.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- When `e : 𝟙_ y.base.Modules ≅ (L.pullback y).obj` is an isomorphism, scaling the associated
section `sectionOfUnitHom L y e.hom` gives a bijection `Γ(y.base, ⊤) ≃ L.carrier.val.obj (op y)`. -/
private lemma sectionOfUnitHom_smul_bijective {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck)
    (e : 𝟙_ y.base.Modules ≅ (L.pullback y).obj) :
    Function.Bijective (fun r : Γ(y.base, ⊤) =>
      gammaSmul L r (sectionOfUnitHom L y e.hom)) := by
  have heq : (fun r : Γ(y.base, ⊤) => gammaSmul L r (sectionOfUnitHom L y e.hom)) =
      (fun x => (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) x) ∘
        (fun x => ((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤) x) ∘
        (fun x => e.hom.val.app (op ⊤) x) := by
    funext r
    rw [sectionOfUnitHom_smul]
    dsimp only [Function.comp_apply, sectionOfUnitHom]
    congr 2
    rw [Scheme.Modules.unitHomEquivTop_apply]
    change (e.hom.val.app (op ⊤)) ((Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r).val.app (op ⊤)
      (1 : Γ(y.base, ⊤))) = e.hom.val.app (op ⊤) r
    rw [globalSectionsSmul_unit_appTop r]
  rw [heq]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))),
        fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).inv_hom_id,
        fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).hom_inv_id⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤),
        fun x => congrArg (fun α => α.val.app (op ⊤) x)
          ((Scheme.Modules.pullbackId y.base).inv_hom_id_app (L.pullback y).obj),
        fun x => congrArg (fun α => α.val.app (op ⊤) x)
          ((Scheme.Modules.pullbackId y.base).hom_inv_id_app (L.pullback y).obj)⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨e.inv.val.app (op ⊤),
        fun x => congrArg (fun α => α.val.app (op ⊤) x) e.hom_inv_id,
        fun x => congrArg (fun α => α.val.app (op ⊤) x) e.inv_hom_id⟩

omit [IsAffineHom Tgrp.X.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a `T`-equivariant map from the trivial torsor over `Over.mk x` to `baseA1 K`
at the unit section is a bijection onto `((trivialTorsorFunctor Tgrp).obj (Over.mk x)).base ⟶ baseA1 K`. -/
private lemma evalAtSec_bijective (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ)
    (χ : σ →₀ ℤ) {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) :
    letI := characterAct split χ
    Function.Bijective
      (fun φ : (torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj (Over.mk x)) ⟶
          ({ X := baseA1 K, mod := inferInstance } : Mod (Over (Spec (CommRingCat.of K))) T) =>
        (trivialTorsorPointedFamily Tgrp).sec (Over.mk x) ≫ φ.hom) := by
  let _ := characterAct split χ
  let U := Over.mk x
  let B := ((trivialTorsorFunctor Tgrp).obj U).base
  let E := ((trivialTorsorFunctor Tgrp).obj U).fiber.E
  let _ : ModObj T E := ((trivialTorsorFunctor Tgrp).obj U).fiber.act
  let _ : ModObj T (T ⊗ B) := TauCeti.freeModObj T B
  let π : E ⟶ B := ((trivialTorsorFunctor Tgrp).obj U).fiber.π
  let _ : IsFppfGTorsor (G := T) π := ((trivialTorsorFunctor Tgrp).obj U).fiber.isTorsor
  let sec : B ⟶ E := (trivialTorsorPointedFamily Tgrp).sec U
  have hsecπ : sec ≫ π = 𝟙 B := (trivialTorsorPointedFamily Tgrp).sec_π U
  let triv : T ⊗ B ≅ E := fppfTorsorSectionTrivializationIso π sec hsecπ
  have htriv_mod : γ[T, T ⊗ B] ≫ triv.hom = (T ◁ triv.hom) ≫ γ[T, E] :=
    (fppfTorsorSectionTrivializationIso_isModHom π sec hsecπ).smul_hom
  have htriv_inv_mod : γ[T, E] ≫ triv.inv = (T ◁ triv.inv) ≫ γ[T, T ⊗ B] := by
    rw [← cancel_mono triv.hom, Category.assoc, Category.assoc, triv.inv_hom_id, Category.comp_id,
      htriv_mod, ← whiskerLeft_comp_assoc, triv.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hsec_triv : lift (toUnit B ≫ η[T]) (𝟙 B) ≫ triv.hom = sec := by
    rw [fppfTorsorSectionTrivializationIso_hom π sec hsecπ, ← Category.assoc,
      lift_whiskerLeft, Category.id_comp]
    change (1 : B ⟶ T) • sec = sec
    exact one_smul _ _
  have htriv_sec : sec ≫ triv.inv = lift (toUnit B ≫ η[T]) (𝟙 B) := by
    rw [← hsec_triv, Category.assoc, triv.hom_inv_id, Category.comp_id]
  refine ⟨fun φ₁ φ₂ h => ?_, fun v => ?_⟩
  · change sec ≫ φ₁.hom = sec ≫ φ₂.hom at h
    apply Mod.Hom.ext
    rw [← cancel_epi triv.hom]
    have h1 : triv.hom ≫ φ₁.hom = (T ◁ (sec ≫ φ₁.hom)) ≫ γ[T, baseA1 K] := by
      have hm : γ[T, E] ≫ φ₁.hom = (T ◁ φ₁.hom) ≫ γ[T, baseA1 K] := φ₁.isModHom.smul_hom
      rw [fppfTorsorSectionTrivializationIso_hom π sec hsecπ, Category.assoc, hm,
        ← whiskerLeft_comp_assoc]
    have h2 : triv.hom ≫ φ₂.hom = (T ◁ (sec ≫ φ₂.hom)) ≫ γ[T, baseA1 K] := by
      have hm : γ[T, E] ≫ φ₂.hom = (T ◁ φ₂.hom) ≫ γ[T, baseA1 K] := φ₂.isModHom.smul_hom
      rw [fppfTorsorSectionTrivializationIso_hom π sec hsecπ, Category.assoc, hm,
        ← whiskerLeft_comp_assoc]
    rw [h1, h2, h]
  · let M : Mod (Over (Spec (CommRingCat.of K))) T :=
      { X := baseA1 K, mod := characterAct split χ }
    let d : (TauCeti.freeMod T).obj B ⟶ M := TauCeti.freeModDesc T M v
    let trivInvMod : (torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj U) ⟶
        (TauCeti.freeMod T).obj B :=
      Mod.Hom.mk' (A := T) triv.inv htriv_inv_mod
    refine ⟨trivInvMod ≫ d, ?_⟩
    dsimp only
    rw [Mod.comp_hom', TauCeti.freeModDesc_hom]
    change sec ≫ triv.inv ≫ (T ◁ v) ≫ γ[T, baseA1 K] = v
    rw [← Category.assoc, htriv_sec, lift_whiskerLeft_assoc, Category.id_comp]
    change (1 : B ⟶ T) • v = v
    exact one_smul _ _

/-- Pullback of `eS : 𝟙_ (Spec K).Modules ≅ (L.pullback yS).obj` to `trivialTorsorObj x`. -/
private def trivialTorsorLineIso (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ)
    (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) :
    𝟙_ V.Modules ≅ ((torusCharacterLine split χ).pullback (trivialTorsorObj (Tgrp := Tgrp) x)).obj :=
  let L := torusCharacterLine split χ
  let toS : trivialTorsorObj (Tgrp := Tgrp) x ⟶
      trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))) :=
    trivialTorsorLift (Tgrp := Tgrp) x (Category.comp_id x)
  (Scheme.Modules.pullbackObjUnitIso toS.base).symm ≪≫
    (Scheme.Modules.pullback toS.base).mapIso eS ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj toS.base (L.pullback _)).symm ≪≫
    @CategoryTheory.Functor.mapIso _ _ _ _
      (Scheme.Modules.isFiniteLocallyFree (trivialTorsorObj (Tgrp := Tgrp) x).base).ι _ _
      (stackFiniteLocallyFree_trans L toS)

/-- The canonical pulled-back basis section `b_x` on `trivialTorsorObj x`. -/
private lemma trivialTorsorLineBasis_pullback
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) :
    (torusCharacterLine split χ).carrier.val.map
        (trivialTorsorLift (Tgrp := Tgrp) x (Category.comp_id x)).op
        (sectionOfUnitHom (torusCharacterLine split χ)
          (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K)))) eS.hom) =
      sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
        (trivialTorsorLineIso split χ eS x).hom :=
  stackFiniteLocallyFree_carrier_map_unitHom (torusCharacterLine split χ)
    (trivialTorsorLift (Tgrp := Tgrp) x (Category.comp_id x)) eS.hom

/-- Pulling back the canonical basis section along `trivialTorsorLift f hf` yields the canonical
basis section on the source. -/
private lemma trivialTorsorLineBasis_pull_lift
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V' V : Scheme.{u}} {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') :
    (torusCharacterLine split χ).carrier.val.map (trivialTorsorLift (Tgrp := Tgrp) f hf).op
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
          (trivialTorsorLineIso split χ eS x).hom) =
      sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x')
        (trivialTorsorLineIso split χ eS x').hom := by
  let L := torusCharacterLine split χ
  let toS_x := trivialTorsorLift (Tgrp := Tgrp) x (Category.comp_id x)
  let toS_x' := trivialTorsorLift (Tgrp := Tgrp) x' (Category.comp_id x')
  let lf := trivialTorsorLift (Tgrp := Tgrp) f hf
  have hcomp_lift : lf ≫ toS_x = toS_x' := by
    refine (trivialTorsorLift_comp (Tgrp := Tgrp) f hf x (Category.comp_id x)).trans ?_
    congr 1
  have h1 := congrArg (L.carrier.val.map lf.op) (trivialTorsorLineBasis_pullback split χ eS x)
  have h2 := carrier_map_comp L lf toS_x
    (sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K)))) eS.hom)
  refine h1.symm.trans (h2.trans ?_)
  exact (congrArg (fun m : trivialTorsorObj (Tgrp := Tgrp) x' ⟶
        trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))) =>
      L.carrier.val.map m.op
        (sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K)))) eS.hom))
    hcomp_lift).trans (trivialTorsorLineBasis_pullback split χ eS x')

/-- Helper (Part 1 of affine step): the coordinate comparison map `ψ R : R → R` attached to `ε`
and the basis `b_x` is evaluation of a degree-1 polynomial `P ∈ K[X]` (in particular `P.coeff 1 ≠ 0`). -/
private lemma torusCharacterLine_evalMap_isLinear
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    (ε : ∀ y : (BT).X.toSchPseudofunctor.CoGrothendieck,
      (torusCharacterLine split χ).carrier.val.obj (op y) →
        ((torsorTotalSpace Tgrp).obj ((ΩBT (Tgrp := Tgrp)).obj y) ⟶
          ({ X := baseA1 K, mod := characterAct split χ } : Mod (Over (Spec (CommRingCat.of K))) T)))
    (hε_bij : ∀ y, Function.Bijective (ε y))
    (hε_nat : ∀ {y' y : (BT).X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : (torusCharacterLine split χ).carrier.val.obj (op y)),
      ε y' ((torusCharacterLine split χ).carrier.val.map f.op s) =
        (torsorTotalSpace Tgrp).map ((ΩBT (Tgrp := Tgrp)).map f) ≫ ε y s) :
    let S := Spec (CommRingCat.of K)
    let L := torusCharacterLine split χ
    let xOf (R : Type u) [CommRing R] [Algebra K R] : Spec (CommRingCat.of R) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap K R))
    let bOf (R : Type u) [CommRing R] [Algebra K R] :
        L.carrier.val.obj (op (trivialTorsorObj (Tgrp := Tgrp) (xOf R))) :=
      sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) (xOf R))
        (trivialTorsorLineIso split χ eS (xOf R)).hom
    let ψ (R : Type u) [CommRing R] [Algebra K R] (r : R) : R :=
      let p : Over.mk (xOf R) ⟶ baseA1 K :=
        eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
          (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R))
            (gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) (bOf R))).hom
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩)
    ∃ a b : K, a ≠ 0 ∧
      ∀ (R : Type u) [CommRing R] [Algebra K R] (r : R),
        ψ R r = algebraMap K R b + algebraMap K R a * r := by
  intro S L xOf bOf ψ
  have hψ_bij : ∀ (R : Type u) [CommRing R] [Algebra K R], Function.Bijective (ψ R) := by
    intro R _ _
    have h1 : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.bijective
    have h2 : Function.Bijective (fun s : Γ(Spec (CommRingCat.of R), ⊤) =>
        gammaSmul L s (bOf R)) :=
      sectionOfUnitHom_smul_bijective L (trivialTorsorObj (Tgrp := Tgrp) (xOf R))
        (trivialTorsorLineIso split χ eS (xOf R))
    have h3 : Function.Bijective (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R))) :=
      hε_bij (trivialTorsorObj (Tgrp := Tgrp) (xOf R))
    have h4 : Function.Bijective
        (fun φ : (torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj (Over.mk (xOf R))) ⟶
            ({ X := baseA1 K, mod := characterAct split χ } : Mod (Over S) T) =>
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫ φ.hom) :=
      evalAtSec_bijective split χ (xOf R)
    have h4' : Function.Bijective
        (fun q : ((trivialTorsorFunctor Tgrp).obj (Over.mk (xOf R))).base ⟶ baseA1 K =>
          eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫ q) := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun p => eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))) ≫ p,
          fun q => by dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp],
          fun p => by dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]⟩
    have h5 : Function.Bijective (fun p : Over.mk (xOf R) ⟶ baseA1 K =>
        AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ (⟨0⟩ : ULift.{u} (Fin 1))) := by
      have heq : (fun p : Over.mk (xOf R) ⟶ baseA1 K =>
            AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ (⟨0⟩ : ULift.{u} (Fin 1))) =
          (Equiv.funUnique (ULift.{u} (Fin 1)) _) ∘
            (AffineSpace.homAsOverEquiv (S := S) (Over.mk (xOf R))) := by
        funext p
        change AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩ =
          AffineSpace.homAsOverEquiv (S := S) (Over.mk (xOf R)) p default
        exact (AffineSpace.homOverEquiv_apply S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩).trans
          (AffineSpace.homAsOverEquiv_apply (S := S) (Over.mk (xOf R)) p default).symm
      rw [heq]
      exact (Equiv.funUnique _ _).bijective.comp (AffineSpace.homAsOverEquiv (S := S) _).bijective
    have h6 : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom) :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.bijective
    exact h6.comp (h5.comp (h4'.comp (h4.comp (h3.comp (h2.comp h1)))))
  have hψ_nat : ∀ {R R' : Type u} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
      (φ : R →ₐ[K] R') (r : R), ψ R' (φ r) = φ (ψ R r) := by
    intro R R' _ _ _ _ φ r
    let f : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom φ.toRingHom)
    have hf : f ≫ xOf R = xOf R' := by
      dsimp only [f, xOf]
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a
    let lf : trivialTorsorObj (Tgrp := Tgrp) (xOf R') ⟶ trivialTorsorObj (Tgrp := Tgrp) (xOf R) :=
      trivialTorsorLift (Tgrp := Tgrp) f hf
    have hb_pull : L.carrier.val.map lf.op (bOf R) = bOf R' :=
      trivialTorsorLineBasis_pull_lift split χ eS f hf
    let sR : L.carrier.val.obj (op (trivialTorsorObj (Tgrp := Tgrp) (xOf R))) :=
      gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) (bOf R)
    have hsmul_pull : L.carrier.val.map lf.op sR =
        gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (φ r)) (bOf R') :=
      carrier_map_smul_gamma_of_eq L lf (trivialTorsorLift_base (Tgrp := Tgrp) f hf)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (φ r))
        (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) r).symm
        hb_pull
    have hε := hε_nat lf sR
    dsimp only [ψ]
    change (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom
        (AffineSpace.homOverEquiv S
          ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R'))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R')) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R'))
              (gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (φ r)) (bOf R'))).hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R'))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R')) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R'))
              (gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (φ r)) (bOf R'))).hom).w⟩⟩ ⟨0⟩) =
      φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (AffineSpace.homOverEquiv S
          ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom).w⟩⟩ ⟨0⟩))
    rw [← hsmul_pull]
    have hε_hom : (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R')) (L.carrier.val.map lf.op sR)).hom =
        ((torsorTotalSpace Tgrp).map ((trivialTorsorFunctor Tgrp).map
          (Over.homMk f hf : Over.mk (xOf R') ⟶ Over.mk (xOf R)))).hom ≫
          (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom := by
      rw [← trivialTorsorLift_map (Tgrp := Tgrp) f hf]
      exact congrArg Mod.Hom.hom hε
    have hsec_eq : eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R'))).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R')) ≫
          (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R')) (L.carrier.val.map lf.op sR)).hom =
        (Over.homMk f hf : Over.mk (xOf R') ⟶ Over.mk (xOf R)) ≫
          (eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom) :=
      (congrArg (fun m => eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R'))).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R')) ≫ m) hε_hom).trans
        (sec_map_comp_hom (Tgrp := Tgrp) f hf (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR))
    have hcoord := affineSpace_coord_of_over_eq f hf _ _ hsec_eq
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom hcoord).trans
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))
        (AffineSpace.homOverEquiv S
          ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk (xOf R))).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk (xOf R)) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) (xOf R)) sR).hom).w⟩⟩ ⟨0⟩))
  let P : K[X] := ψ K[X] Polynomial.X
  have hψ_eq_aeval : ∀ (R : Type u) [CommRing R] [Algebra K R] (r : R),
      ψ R r = Polynomial.aeval r P := by
    intro R _ _ r
    have h := hψ_nat (Polynomial.aeval r : K[X] →ₐ[K] R) Polynomial.X
    simpa [P] using h
  obtain ⟨Q, hPQ⟩ := (hψ_bij K[X]).2 Polynomial.X
  have hcomp_PQ : P.comp Q = Polynomial.X := by
    have h1 : ψ K[X] Q = Polynomial.aeval Q P := hψ_eq_aeval K[X] Q
    rw [hPQ, Polynomial.aeval_def] at h1
    exact h1.symm
  have hdegP : P.natDegree = 1 := by
    have hmul : P.natDegree * Q.natDegree = 1 := by
      rw [← Polynomial.natDegree_comp, hcomp_PQ, Polynomial.natDegree_X]
    exact Nat.eq_one_of_mul_eq_one_right hmul
  have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
    have hdeg_le : P.degree ≤ 1 :=
      Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdegP.le)
    exact (Polynomial.eq_X_add_C_of_degree_le_one hdeg_le).trans (add_comm _ _)
  have hP1_ne : P.coeff 1 ≠ 0 := by
    intro h0
    have hPconst : P = Polynomial.C (P.coeff 0) := by
      refine hP_eq.trans ?_
      rw [h0, Polynomial.C_0, zero_mul, add_zero]
    have hdeg0 : P.natDegree = 0 := by
      rw [hPconst, Polynomial.natDegree_C]
    omega
  refine ⟨P.coeff 1, P.coeff 0, hP1_ne, fun R _ _ r => ?_⟩
  refine (hψ_eq_aeval R r).trans ?_
  conv_lhs => rw [hP_eq]
  rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]

/-- Base-change compatibility of the scalar by which right translation acts on the canonical
basis section `b_x`. -/
private lemma torusCharacterLine_trivial_rightTranslation_pull_scalar
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V' V : Scheme.{u}} {x' : V' ⟶ Spec (CommRingCat.of K)} {x : V ⟶ Spec (CommRingCat.of K)}
    (f : V' ⟶ V) (hf : f ≫ x = x') (g : Over.mk x ⟶ Tgrp.X)
    (g' : Over.mk x' ⟶ Tgrp.X) (hg' : g' = (Over.homMk f hf : Over.mk x' ⟶ Over.mk x) ≫ g)
    (c : Γ(V, ⊤)) (c' : Γ(V', ⊤)) (hc' : f.appTop.hom c = c')
    (hc : (torusCharacterLine split χ).carrier.val.map
        (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g).op
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
          (trivialTorsorLineIso split χ eS x).hom) =
      gammaSmul (torusCharacterLine split χ) c
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
          (trivialTorsorLineIso split χ eS x).hom)) :
    (torusCharacterLine split χ).carrier.val.map
        (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g').op
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x')
          (trivialTorsorLineIso split χ eS x').hom) =
      gammaSmul (torusCharacterLine split χ) c'
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x')
          (trivialTorsorLineIso split χ eS x').hom) :=
  carrier_map_comm_smul (torusCharacterLine split χ)
    (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g')
    (trivialTorsorLift (Tgrp := Tgrp) f hf)
    (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g)
    (trivialTorsorRightTranslationLift_naturality (Tgrp := Tgrp) f hf g g' hg')
    (trivialTorsorLift_base (Tgrp := Tgrp) f hf)
    c c' hc'
    (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
      (trivialTorsorLineIso split χ eS x).hom)
    (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x')
      (trivialTorsorLineIso split χ eS x').hom)
    (trivialTorsorLineBasis_pull_lift split χ eS f hf)
    hc

/-- Helper (Part 2 of affine step): on any affine `K`-scheme `Spec R` and any point
`g : Spec R ⟶ Tgrp`, right translation by `g` acts on the basis section `b_x` by multiplication
by `charUnit split χ g`. -/
private lemma torusCharacterLine_trivial_rightTranslation_affine
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    (R : Type u) [CommRing R] [Algebra K R]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ Tgrp.X) :
    (torusCharacterLine split χ).carrier.val.map
        (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g).op
        (sectionOfUnitHom (torusCharacterLine split χ)
          (trivialTorsorObj (Tgrp := Tgrp) (Spec.map (CommRingCat.ofHom (algebraMap K R))))
          (trivialTorsorLineIso split χ eS (Spec.map (CommRingCat.ofHom (algebraMap K R)))).hom) =
      gammaSmul (torusCharacterLine split χ) (charUnit split χ g).val
        (sectionOfUnitHom (torusCharacterLine split χ)
          (trivialTorsorObj (Tgrp := Tgrp) (Spec.map (CommRingCat.ofHom (algebraMap K R))))
          (trivialTorsorLineIso split χ eS (Spec.map (CommRingCat.ofHom (algebraMap K R)))).hom) := by
  let S := Spec (CommRingCat.of K)
  let L := torusCharacterLine split χ
  let _ := characterAct split χ
  obtain ⟨ε, hε_bij, hε_nat⟩ := torusCharacterLine_sections_equiv_BT split χ
  obtain ⟨a, b, ha, hψ_lin⟩ := torusCharacterLine_evalMap_isLinear split χ eS ε hε_bij hε_nat
  let xR : Spec (CommRingCat.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap K R))
  let xRX : Spec (CommRingCat.of R[X]) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap K R[X]))
  let bR := sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) xR) (trivialTorsorLineIso split χ eS xR).hom
  let bRX := sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) xRX) (trivialTorsorLineIso split χ eS xRX).hom
  let αg := trivialTorsorRightTranslationLift (Tgrp := Tgrp) g
  obtain ⟨cΓ, hcΓ⟩ := (sectionOfUnitHom_smul_bijective L (trivialTorsorObj (Tgrp := Tgrp) xR)
    (trivialTorsorLineIso split χ eS xR)).2 (L.carrier.val.map αg.op bR)
  let c : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom cΓ
  have hc_eq : L.carrier.val.map αg.op bR =
      gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) bR := by
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c = cΓ :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id cΓ
    exact hcΓ.symm.trans (congrArg (fun r : Γ(Spec (CommRingCat.of R), ⊤) =>
      gammaSmul L r bR) hinv.symm)
  let φC : R →ₐ[K] R[X] := Polynomial.CAlgHom (R := K) (A := R)
  let fC : Spec (CommRingCat.of R[X]) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom φC.toRingHom)
  have hfC : fC ≫ xR = xRX := by
    dsimp only [fC, xR, xRX]
    rw [← Spec.map_comp]
    congr 1
  let g' : Over.mk xRX ⟶ Tgrp.X := (Over.homMk fC hfC : Over.mk xRX ⟶ Over.mk xR) ≫ g
  let αg' := trivialTorsorRightTranslationLift (Tgrp := Tgrp) g'
  have hα_bC : L.carrier.val.map αg'.op bRX =
      gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom (Polynomial.C c)) bRX :=
    torusCharacterLine_trivial_rightTranslation_pull_scalar split χ eS fC hfC g g' rfl
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
      ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom (Polynomial.C c))
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φC.toRingHom)) c).symm
      hc_eq
  have hα_XbC : L.carrier.val.map αg'.op
        (gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom Polynomial.X) bRX) =
      gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom (Polynomial.C c * Polynomial.X)) bRX := by
    have h1 := carrier_map_smul_gamma_of_eq L αg'
      (trivialTorsorRightTranslationLift_base (Tgrp := Tgrp) g')
      ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom Polynomial.X)
      ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom Polynomial.X)
      (ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := Spec (CommRingCat.of R[X]))) _) hα_bC
    have hmul : (Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom Polynomial.X *
        (Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom (Polynomial.C c) =
      (Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom (Polynomial.C c * Polynomial.X) := by
      rw [mul_comm, ← map_mul]
    exact h1.trans (carrier_smul_smul_gamma L _ _ _ hmul bRX)
  let uR : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (charUnit split χ g).val
  have huR' : (Scheme.ΓSpecIso (CommRingCat.of R[X])).hom.hom (charUnit split χ g').val =
      Polynomial.C uR := by
    have hcu := charUnit_comp_val split χ (Over.homMk fC hfC : Over.mk xRX ⟶ Over.mk xR) g
    change (Scheme.ΓSpecIso (CommRingCat.of R[X])).hom.hom
      (charUnit split χ ((Over.homMk fC hfC : Over.mk xRX ⟶ Over.mk xR) ≫ g)).val = _
    rw [hcu]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φC.toRingHom)) (charUnit split χ g).val
  let sX : L.carrier.val.obj (op (trivialTorsorObj (Tgrp := Tgrp) xRX)) :=
    gammaSmul L ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv.hom Polynomial.X) bRX
  have hψ_action :
      algebraMap K R[X] b + algebraMap K R[X] a * (Polynomial.C c * Polynomial.X) =
        Polynomial.C uR * (algebraMap K R[X] b + algebraMap K R[X] a * Polynomial.X) := by
    rw [← hψ_lin R[X] (Polynomial.C c * Polynomial.X), ← hψ_lin R[X] Polynomial.X]
    dsimp only
    rw [← hα_XbC]
    have hε := hε_nat αg' sX
    have hε_hom : (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom =
        ((torsorTotalSpace Tgrp).map (trivialTorsorRightTranslation Tgrp g')).hom ≫
          (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) sX).hom := by
      rw [← trivialTorsorRightTranslationLift_map (Tgrp := Tgrp) g']
      exact congrArg Mod.Hom.hom hε
    let φX := ε (trivialTorsorObj (Tgrp := Tgrp) xRX) sX
    have hsec_smul : eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫
          (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom =
        g' • (eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom) :=
      (congrArg (fun m => eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
          (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ m) hε_hom).trans
        (sec_rightTranslation_comp_hom (Tgrp := Tgrp) g' φX)
    have hcoord_act := characterAct_coord split χ g'
      (eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
        (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom)
    have hcoord_eq : AffineSpace.homOverEquiv S
          ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
              (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫
              (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom).w⟩⟩ ⟨0⟩ =
        (charUnit split χ g').val * AffineSpace.homOverEquiv S
          ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
              (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom).w⟩⟩ ⟨0⟩ := by
      have hsub : (⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫
            (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom).left,
            ⟨(eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
              (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫
              (ε (trivialTorsorObj (Tgrp := Tgrp) xRX) (L.carrier.val.map αg'.op sX)).hom).w⟩⟩ :
            { p : Spec (CommRingCat.of R[X]) ⟶ AffineSpace (ULift.{u} (Fin 1)) S // p.IsOver S }) =
          ⟨(g' • (eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
            (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom)).left,
            ⟨(g' • (eqToHom (ttfBaseEq Tgrp (Over.mk xRX)).symm ≫
              (trivialTorsorPointedFamily Tgrp).sec (Over.mk xRX) ≫ φX.hom)).w⟩⟩ := by
        apply Subtype.ext
        exact congrArg CommaMorphism.left hsec_smul
      rw [hsub]
      exact hcoord_act
    rw [hcoord_eq, map_mul, huR']
  have halg_eq : ∀ k : K, (algebraMap K R[X]) k = Polynomial.C (algebraMap K R k) :=
    fun k => (Polynomial.CAlgHom (R := K) (A := R)).commutes k
  have hc_eq_uR : c = uR := by
    have hcoeff' := congrArg (fun p : R[X] => p.coeff 1) hψ_action
    simp only [halg_eq, mul_add, ← mul_assoc, ← map_mul, Polynomial.coeff_add,
      Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X, zero_add] at hcoeff'
    have hmul : algebraMap K R a * c = algebraMap K R a * uR := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcoeff'
    have hinv := congrArg (algebraMap K R a⁻¹ * ·) hmul
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one,
      one_mul, one_mul] at hinv
    exact hinv
  have hchar_eq : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c = (charUnit split χ g).val := by
    rw [hc_eq_uR]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
      (charUnit split χ g).val
  rw [← hchar_eq]
  exact hc_eq

/-- On any scheme `V` over `Spec K` and any `g : Over.mk x ⟶ Tgrp.X`, right translation by `g`
acts on the basis section `b_x` by multiplication by `charUnit split χ g`. -/
private lemma torusCharacterLine_trivial_rightTranslation_scheme
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) (g : Over.mk x ⟶ Tgrp.X) :
    (torusCharacterLine split χ).carrier.val.map
        (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g).op
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
          (trivialTorsorLineIso split χ eS x).hom) =
      gammaSmul (torusCharacterLine split χ) (charUnit split χ g).val
        (sectionOfUnitHom (torusCharacterLine split χ) (trivialTorsorObj (Tgrp := Tgrp) x)
          (trivialTorsorLineIso split χ eS x).hom) := by
  let S := Spec (CommRingCat.of K)
  let L := torusCharacterLine split χ
  let bV := sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) x)
    (trivialTorsorLineIso split χ eS x).hom
  let αg := trivialTorsorRightTranslationLift (Tgrp := Tgrp) g
  obtain ⟨c, hc⟩ := (sectionOfUnitHom_smul_bijective L (trivialTorsorObj (Tgrp := Tgrp) x)
    (trivialTorsorLineIso split χ eS x)).2 (L.carrier.val.map αg.op bV)
  let cV : Γ(V, ⊤) := c
  suffices hceq : cV = (charUnit split χ g).val by
    exact hc.symm.trans (congrArg (fun r : Γ(V, ⊤) => gammaSmul L r bV) hceq)
  let p₁ : Over.mk x ⟶ baseA1 K :=
    (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).symm (fun _ => cV)
  let p₂ : Over.mk x ⟶ baseA1 K :=
    (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).symm
      (fun _ => (charUnit split χ g).val)
  have hp : p₁ = p₂ := by
    apply Over.OverMorphism.ext
    apply V.affineCover.hom_ext
    intro i
    let Vi := V.affineCover.X i
    let fi : Vi ⟶ V := V.affineCover.f i
    let Ri : Type u := Γ(Vi, ⊤)
    let _ : Algebra K Ri :=
      ((fi ≫ x).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    let hSpec : Spec (CommRingCat.of Ri) ⟶ V := Vi.isoSpec.inv ≫ fi
    have hhSpec : hSpec ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K Ri)) := by
      have h1 : Vi.isoSpec.inv ≫ (fi ≫ x) =
          Spec.map (CommRingCat.ofHom (algebraMap K Ri)) := by
        have hiso := Scheme.isoSpec_inv_naturality (fi ≫ x)
        have hSinv : S.isoSpec.inv = Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
          rw [← cancel_epi (Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom),
            ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
          exact (Scheme.isoSpec_Spec_hom (CommRingCat.of K)).symm ▸ S.isoSpec.hom_inv_id
        calc Vi.isoSpec.inv ≫ (fi ≫ x)
            = Spec.map (fi ≫ x).appTop ≫ S.isoSpec.inv := hiso.symm
          _ = Spec.map (fi ≫ x).appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
                rw [hSinv]
          _ = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (fi ≫ x).appTop) :=
                (Spec.map_comp _ _).symm
          _ = Spec.map (CommRingCat.ofHom (algebraMap K Ri)) := rfl
      simpa [hSpec, Category.assoc] using h1
    let xRi : Spec (CommRingCat.of Ri) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap K Ri))
    let gSpec : Over.mk xRi ⟶ Tgrp.X :=
      (Over.homMk hSpec hhSpec : Over.mk xRi ⟶ Over.mk x) ≫ g
    let αSpec := trivialTorsorRightTranslationLift (Tgrp := Tgrp) gSpec
    let bRi := sectionOfUnitHom L (trivialTorsorObj (Tgrp := Tgrp) xRi)
      (trivialTorsorLineIso split χ eS xRi).hom
    have h1 : L.carrier.val.map αSpec.op bRi = gammaSmul L (hSpec.appTop.hom c) bRi :=
      torusCharacterLine_trivial_rightTranslation_pull_scalar split χ eS hSpec hhSpec g gSpec rfl
        c (hSpec.appTop.hom c) rfl hc.symm
    have h2 : L.carrier.val.map αSpec.op bRi = gammaSmul L (charUnit split χ gSpec).val bRi :=
      torusCharacterLine_trivial_rightTranslation_affine split χ eS Ri gSpec
    have hscalar : hSpec.appTop.hom c = (charUnit split χ gSpec).val :=
      (sectionOfUnitHom_smul_bijective L (trivialTorsorObj (Tgrp := Tgrp) xRi)
        (trivialTorsorLineIso split χ eS xRi)).1 (h1.symm.trans h2)
    rw [charUnit_comp_val split χ (Over.homMk hSpec hhSpec : Over.mk xRi ⟶ Over.mk x) g] at hscalar
    have hfi : fi.appTop.hom c = fi.appTop.hom (charUnit split χ g).val := by
      have hcancel := congrArg Vi.isoSpec.hom.appTop.hom hscalar
      have hcomp_id : ∀ r : Γ(V, ⊤),
          Vi.isoSpec.hom.appTop.hom (hSpec.appTop.hom r) = fi.appTop.hom r := by
        intro r
        have hEq : Vi.isoSpec.hom ≫ hSpec = fi := by
          dsimp only [hSpec]
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        have hApp := congrArg (fun m : Vi ⟶ V => m.appTop.hom r) hEq
        rw [Scheme.Hom.comp_appTop] at hApp
        exact hApp
      exact (hcomp_id c).symm.trans (hcancel.trans (hcomp_id (charUnit split χ g).val))
    have hcomp_p : ∀ r : Γ(V, ⊤),
        fi ≫ ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).symm
          (fun _ => r)).left =
        ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk (fi ≫ x))).symm
          (fun _ => fi.appTop.hom r)).left := by
      intro r
      change ((Over.homMk fi rfl : Over.mk (fi ≫ x) ⟶ Over.mk x) ≫
        (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).symm
          (fun _ => r)).left = _
      apply congrArg CommaMorphism.left
      apply (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk (fi ≫ x))).injective
      funext j
      rw [AffineSpace.homAsOverEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have h1 : fi ≫ p₁.left =
        ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk (fi ≫ x))).symm
          (fun _ => fi.appTop.hom cV)).left := hcomp_p cV
    have h2 : fi ≫ p₂.left =
        ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk (fi ≫ x))).symm
          (fun _ => fi.appTop.hom (charUnit split χ g).val)).left :=
      hcomp_p (charUnit split χ g).val
    change fi ≫ p₁.left = fi ≫ p₂.left
    rw [h1, h2, hfi]
  have hp' := congrArg (fun p =>
    AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x) p ⟨0⟩) hp
  have hL : AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x) p₁ ⟨0⟩ = cV :=
    congrFun ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).apply_symm_apply
      (fun _ => cV)) ⟨0⟩
  have hR : AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x) p₂ ⟨0⟩ =
      (charUnit split χ g).val :=
    congrFun ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) (Over.mk x)).apply_symm_apply
      (fun _ => (charUnit split χ g).val)) ⟨0⟩
  exact hL.symm.trans (hp'.trans hR)

/-- Helper: `pullbackObjUnitIso f` equals `pullbackCongr hf ≪≫ pullbackId` when `f = 𝟙 X`. -/
private lemma pullbackObjUnitIso_inv_eq_of_eq_id {X : Scheme.{u}} {f : X ⟶ X} (hf : f = 𝟙 X) :
    (Scheme.Modules.pullbackObjUnitIso f).inv =
      (Scheme.Modules.pullbackId X).inv.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pullbackCongr hf).inv.app (𝟙_ X.Modules) := by
  subst hf
  have hcongr : Scheme.Modules.pullbackCongr (rfl : 𝟙 X = 𝟙 X) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  rw [hcongr, Iso.refl_inv, NatTrans.id_app, Category.comp_id]
  rw [← cancel_mono (Scheme.Modules.pullbackObjUnitIso (𝟙 X)).hom, Iso.inv_hom_id,
    Scheme.Modules.pullbackObjUnitIso_id]
  exact ((Scheme.Modules.pullbackId X).inv_hom_id_app (𝟙_ X.Modules)).symm

/-- Helper: transport `stackFiniteLocallyFree_trans` along equal CoGrothendieck morphisms. -/
private lemma stackFiniteLocallyFree_trans_eq_of_hom_eq {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {a b : Z.toSchPseudofunctor.CoGrothendieck} {f₁ f₂ : a ⟶ b} (h : f₁ = f₂) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₁.base (L.pullback b)).symm ≫
        (stackFiniteLocallyFree_trans L f₁).hom.hom =
      (Scheme.Modules.pullbackCongr (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)).hom.app
          (L.pullback b).obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₂.base (L.pullback b)).symm ≫
        (stackFiniteLocallyFree_trans L f₂).hom.hom := by
  subst h
  have hcongr : Scheme.Modules.pullbackCongr (rfl : f₁.base = f₁.base) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  simp [hcongr]

/-- Helper: unpack `stackFiniteLocallyFree_trans_comp` on underlying `Scheme.Modules` morphisms. -/
private lemma stackFiniteLocallyFree_trans_comp_hom {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {a b c : Z.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (h : b ⟶ c) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ h).base (L.pullback c)).symm ≫
        (stackFiniteLocallyFree_trans L (f ≫ h)).hom.hom =
      (Scheme.Modules.pullbackComp f.base h.base).inv.app (L.pullback c).obj ≫
        (Scheme.Modules.pullback f.base).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h.base (L.pullback c)).symm ≫
            (stackFiniteLocallyFree_trans L h).hom.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback b)).symm ≫
        (stackFiniteLocallyFree_trans L f).hom.hom := by
  have hc := stackFiniteLocallyFree_trans_comp L f h
  have hobj := congrArg (fun i => i.hom.hom) hc
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullback_map_hom] at hobj
  have hpc : ((FiniteLocallyFreeSheaf.pullbackComp f.base h.base).symm.app (L.pullback c)).hom.hom =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base h.base).inv.app (L.pullback c)).hom := rfl
  rw [hpc, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom] at hobj
  rw [hobj]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Helper: conjugating a vertical `Scheme.Modules` transition morphism along an isomorphism
`φ : M ≅ N` preserves multiplication by a global scalar `r`. -/
private lemma trans_conjugate_globalSectionsSmul {V : Scheme.{u}} {M N : V.Modules}
    (φ : M ≅ N) (r : Γ(V, ⊤))
    (fα fey fαx : V ⟶ V)
    (hfα : fα = 𝟙 V) (hfey : fey = 𝟙 V) (hfαx : fαx = 𝟙 V)
    (hcomp_eq : fα ≫ fey = fey ≫ fαx)
    (tα : (Scheme.Modules.pullback fα).obj N ⟶ N)
    (heq : (Scheme.Modules.pullbackComp fα fey).inv.app M ≫
        (Scheme.Modules.pullback fα).map
          ((Scheme.Modules.pullbackCongr hfey).hom.app M ≫
            (Scheme.Modules.pullbackId V).hom.app M ≫ φ.hom) ≫ tα =
      (Scheme.Modules.pullbackCongr hcomp_eq).hom.app M ≫
        (Scheme.Modules.pullbackComp fey fαx).inv.app M ≫
        (Scheme.Modules.pullback fey).map
          ((Scheme.Modules.pullbackCongr hfαx).hom.app M ≫
            (Scheme.Modules.pullbackId V).hom.app M ≫
            Scheme.Modules.globalSectionsSmul M r) ≫
        (Scheme.Modules.pullbackCongr hfey).hom.app M ≫
        (Scheme.Modules.pullbackId V).hom.app M ≫ φ.hom) :
    tα = (Scheme.Modules.pullbackCongr hfα).hom.app N ≫
      (Scheme.Modules.pullbackId V).hom.app N ≫
      Scheme.Modules.globalSectionsSmul N r := by
  subst hfα
  subst hfey
  subst hfαx
  have hcongr : Scheme.Modules.pullbackCongr (rfl : 𝟙 V = 𝟙 V) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  have hcongr2 : Scheme.Modules.pullbackCongr (rfl : 𝟙 V ≫ 𝟙 V = 𝟙 V ≫ 𝟙 V) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  simp only [hcongr, hcongr2, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Functor.map_comp, Category.assoc] at heq ⊢
  have heq2 : (Scheme.Modules.pullback (𝟙 V)).map φ.hom ≫ tα =
      (Scheme.Modules.pullback (𝟙 V)).map (Scheme.Modules.globalSectionsSmul M r) ≫
        (Scheme.Modules.pullbackId V).hom.app M ≫ φ.hom :=
    (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 V) (𝟙 V)).inv.app M ≫
      (Scheme.Modules.pullback (𝟙 V)).map ((Scheme.Modules.pullbackId V).hom.app M))).mp (by
        simpa only [Category.assoc] using heq)
  have hnat_smul := (Scheme.Modules.pullbackId V).hom.naturality
    (Scheme.Modules.globalSectionsSmul M r)
  have hnat_φ := (Scheme.Modules.pullbackId V).hom.naturality φ.hom
  rw [Functor.id_map] at hnat_smul hnat_φ
  rw [← Category.assoc, hnat_smul, Category.assoc,
    Scheme.Modules.globalSectionsSmul_naturality φ.hom r,
    ← Category.assoc, ← hnat_φ, Category.assoc] at heq2
  exact (cancel_epi ((Scheme.Modules.pullback (𝟙 V)).map φ.hom)).mp heq2

set_option backward.isDefEq.respectTransparency false in
/-- Helper: the transition morphism formula on `trivialTorsorObj x` for
`trivialTorsorRightTranslationLift g`. -/
private lemma torusCharacterLine_trivial_rightTranslation_trans_x
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (eS : 𝟙_ (Spec (CommRingCat.of K)).Modules ≅
      ((torusCharacterLine split χ).pullback
        (trivialTorsorObj (Tgrp := Tgrp) (𝟙 (Spec (CommRingCat.of K))))).obj)
    {V : Scheme.{u}} (x : V ⟶ Spec (CommRingCat.of K)) (g : Over.mk x ⟶ Tgrp.X) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g).base
        ((torusCharacterLine split χ).pullback (trivialTorsorObj (Tgrp := Tgrp) x))).symm ≫
        (stackFiniteLocallyFree_trans (torusCharacterLine split χ)
          (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g)).hom.hom =
      (Scheme.Modules.pullbackCongr (trivialTorsorRightTranslationLift_base (Tgrp := Tgrp) g)).hom.app
          ((torusCharacterLine split χ).pullback (trivialTorsorObj (Tgrp := Tgrp) x)).obj ≫
        (Scheme.Modules.pullbackId (trivialTorsorObj (Tgrp := Tgrp) x).base).hom.app
          ((torusCharacterLine split χ).pullback (trivialTorsorObj (Tgrp := Tgrp) x)).obj ≫
        Scheme.Modules.globalSectionsSmul
          ((torusCharacterLine split χ).pullback (trivialTorsorObj (Tgrp := Tgrp) x)).obj
          (charUnit split χ g).val := by
  let L := torusCharacterLine split χ
  let yx := trivialTorsorObj (Tgrp := Tgrp) x
  let αx := trivialTorsorRightTranslationLift (Tgrp := Tgrp) g
  have hαx_base : αx.base = 𝟙 V := trivialTorsorRightTranslationLift_base (Tgrp := Tgrp) g
  let ex : 𝟙_ V.Modules ≅ (L.pullback yx).obj := trivialTorsorLineIso split χ eS x
  have hsec := torusCharacterLine_trivial_rightTranslation_scheme split χ eS x g
  have hsec' : sectionOfUnitHom L yx
        ((Scheme.Modules.pullbackObjUnitIso αx.base).inv ≫
          (Scheme.Modules.pullback αx.base).map ex.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj αx.base (L.pullback yx)).symm ≫
          (stackFiniteLocallyFree_trans L αx).hom.hom) =
      sectionOfUnitHom L yx
        (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (charUnit split χ g).val ≫ ex.hom) :=
    (stackFiniteLocallyFree_carrier_map_unitHom L αx ex.hom).symm.trans
      (hsec.trans (sectionOfUnitHom_smul L yx (charUnit split χ g).val ex.hom))
  have hhom := sectionOfUnitHom_injective L yx hsec'
  have hunit_id : (Scheme.Modules.pullbackObjUnitIso αx.base).inv ≫
        (Scheme.Modules.pullback αx.base).map ex.hom =
      ex.hom ≫ (Scheme.Modules.pullbackId V).inv.app (L.pullback yx).obj ≫
        (Scheme.Modules.pullbackCongr hαx_base).inv.app (L.pullback yx).obj := by
    have hnat1 := ((Scheme.Modules.pullbackId V).inv.naturality ex.hom).symm
    have hnat2 := ((Scheme.Modules.pullbackCongr hαx_base).inv.naturality ex.hom).symm
    have hpb : (Scheme.Modules.pullbackObjUnitIso αx.base).inv =
        (Scheme.Modules.pullbackId V).inv.app (𝟙_ V.Modules) ≫
          (Scheme.Modules.pullbackCongr hαx_base).inv.app (𝟙_ V.Modules) :=
      pullbackObjUnitIso_inv_eq_of_eq_id hαx_base
    calc (Scheme.Modules.pullbackObjUnitIso αx.base).inv ≫
            (Scheme.Modules.pullback αx.base).map ex.hom
        = (Scheme.Modules.pullbackId V).inv.app (𝟙_ V.Modules) ≫
            ((Scheme.Modules.pullbackCongr hαx_base).inv.app (𝟙_ V.Modules) ≫
              (Scheme.Modules.pullback αx.base).map ex.hom) := by
            rw [hpb, Category.assoc]
      _ = ((Scheme.Modules.pullbackId V).inv.app (𝟙_ V.Modules) ≫
            (Scheme.Modules.pullback (𝟙 V)).map ex.hom) ≫
            (Scheme.Modules.pullbackCongr hαx_base).inv.app (L.pullback yx).obj := by
            rw [hnat2, Category.assoc]
      _ = ex.hom ≫ (Scheme.Modules.pullbackId V).inv.app (L.pullback yx).obj ≫
            (Scheme.Modules.pullbackCongr hαx_base).inv.app (L.pullback yx).obj := by
            rw [hnat1, Category.assoc]
            rfl
  rw [← Category.assoc, hunit_id, Category.assoc, Category.assoc] at hhom
  rw [Scheme.Modules.globalSectionsSmul_naturality ex.hom (charUnit split χ g).val] at hhom
  have hcancel := (cancel_epi ex.hom).mp hhom
  have hstep1 := congrArg ((Scheme.Modules.pullbackId V).hom.app (L.pullback yx).obj ≫ ·) hcancel
  have hid1 : (Scheme.Modules.pullbackId V).hom.app (L.pullback yx).obj ≫
      (Scheme.Modules.pullbackId V).inv.app (L.pullback yx).obj = 𝟙 _ :=
    (Scheme.Modules.pullbackId V).hom_inv_id_app (L.pullback yx).obj
  rw [← Category.assoc, hid1, Category.id_comp] at hstep1
  have hstep2 := congrArg ((Scheme.Modules.pullbackCongr hαx_base).hom.app (L.pullback yx).obj ≫ ·) hstep1
  have hid2 : (Scheme.Modules.pullbackCongr hαx_base).hom.app (L.pullback yx).obj ≫
      (Scheme.Modules.pullbackCongr hαx_base).inv.app (L.pullback yx).obj = 𝟙 _ :=
    (Scheme.Modules.pullbackCongr hαx_base).hom_inv_id_app (L.pullback yx).obj
  rw [← Category.assoc, hid2, Category.id_comp] at hstep2
  exact hstep2

/-- Helper: abstract conjugation of a vertical `StackFiniteLocallyFreeModule` transition
morphism along an arrow over `𝟙`, isolated from `BT` and `torusCharacterLine`. -/
private lemma stackFiniteLocallyFree_trans_conjugate_smul {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    {y yx : Z.toSchPseudofunctor.CoGrothendieck}
    (hbase : yx.base = y.base)
    (α : y ⟶ y) (αx : yx ⟶ yx) (ey : y ⟶ yx)
    (hα : α.base = 𝟙 y.base) (hαx : αx.base = 𝟙 yx.base) (hey : ey.base = eqToHom hbase.symm)
    (hconj : α ≫ ey = ey ≫ αx) (r : Γ(y.base, ⊤)) (rx : Γ(yx.base, ⊤))
    (hr : (eqToHom hbase).appTop.hom r = rx)
    (htrans_x : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj αx.base (L.pullback yx)).symm ≫
        (stackFiniteLocallyFree_trans L αx).hom.hom =
      (Scheme.Modules.pullbackCongr hαx).hom.app (L.pullback yx).obj ≫
        (Scheme.Modules.pullbackId yx.base).hom.app (L.pullback yx).obj ≫
        Scheme.Modules.globalSectionsSmul (L.pullback yx).obj rx) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.base (L.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans L α).hom.hom =
      (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj ≫
        (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
        Scheme.Modules.globalSectionsSmul (L.pullback y).obj r := by
  rcases y with ⟨V, fy⟩
  rcases yx with ⟨Vx, fx⟩
  dsimp only at hbase
  rcases hbase.symm with rfl
  have hey' : ey.base = 𝟙 V := hey.trans (eqToHom_refl V rfl)
  have hr' : r = rx := by simpa using hr
  subst hr'
  let φ : (L.pullback ⟨V, fx⟩).obj ≅ (L.pullback ⟨V, fy⟩).obj :=
    ((Scheme.Modules.pullbackId V).symm.app (L.pullback ⟨V, fx⟩).obj) ≪≫
      ((Scheme.Modules.pullbackCongr hey').symm.app (L.pullback ⟨V, fx⟩).obj) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ey.base (L.pullback ⟨V, fx⟩)).symm ≪≫
      @CategoryTheory.Functor.mapIso _ _ _ _ (Scheme.Modules.isFiniteLocallyFree V).ι _ _
        (stackFiniteLocallyFree_trans L ey)
  let Tα : (Scheme.Modules.pullback α.base).obj (L.pullback ⟨V, fy⟩).obj ⟶ (L.pullback ⟨V, fy⟩).obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.base (L.pullback ⟨V, fy⟩)).symm ≫
      (stackFiniteLocallyFree_trans L α).hom.hom
  let Tey : (Scheme.Modules.pullback ey.base).obj (L.pullback ⟨V, fx⟩).obj ⟶ (L.pullback ⟨V, fy⟩).obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ey.base (L.pullback ⟨V, fx⟩)).symm ≫
      (stackFiniteLocallyFree_trans L ey).hom.hom
  have hφ_def : Tey = (Scheme.Modules.pullbackCongr hey').hom.app (L.pullback ⟨V, fx⟩).obj ≫
      (Scheme.Modules.pullbackId V).hom.app (L.pullback ⟨V, fx⟩).obj ≫ φ.hom := by
    dsimp only [φ, Tey]
    simp
  have hLHS := stackFiniteLocallyFree_trans_comp_hom L α ey
  have hRHS := stackFiniteLocallyFree_trans_comp_hom L ey αx
  have hconj_eq := stackFiniteLocallyFree_trans_eq_of_hom_eq L hconj
  have hstep1 := hLHS.symm.trans (hconj_eq.trans (congrArg (_ ≫ ·) hRHS))
  have hstep2 : (Scheme.Modules.pullback ey.base).map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj αx.base (L.pullback ⟨V, fx⟩)).symm ≫
          (stackFiniteLocallyFree_trans L αx).hom.hom) ≫ Tey =
      (Scheme.Modules.pullback ey.base).map
        ((Scheme.Modules.pullbackCongr hαx).hom.app (L.pullback ⟨V, fx⟩).obj ≫
          (Scheme.Modules.pullbackId V).hom.app (L.pullback ⟨V, fx⟩).obj ≫
          Scheme.Modules.globalSectionsSmul (L.pullback ⟨V, fx⟩).obj r) ≫ Tey :=
    congrArg (fun m => (Scheme.Modules.pullback ey.base).map m ≫ Tey) htrans_x
  have heq_comp : (Scheme.Modules.pullbackComp α.base ey.base).inv.app (L.pullback ⟨V, fx⟩).obj ≫
        (Scheme.Modules.pullback α.base).map Tey ≫ Tα =
      (Scheme.Modules.pullbackCongr (congrArg Pseudofunctor.CoGrothendieck.Hom.base hconj)).hom.app
          (L.pullback ⟨V, fx⟩).obj ≫
        (Scheme.Modules.pullbackComp ey.base αx.base).inv.app (L.pullback ⟨V, fx⟩).obj ≫
        (Scheme.Modules.pullback ey.base).map
          ((Scheme.Modules.pullbackCongr hαx).hom.app (L.pullback ⟨V, fx⟩).obj ≫
            (Scheme.Modules.pullbackId V).hom.app (L.pullback ⟨V, fx⟩).obj ≫
            Scheme.Modules.globalSectionsSmul (L.pullback ⟨V, fx⟩).obj r) ≫
        Tey :=
    hstep1.trans
      (congrArg ((Scheme.Modules.pullbackCongr
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hconj)).hom.app (L.pullback ⟨V, fx⟩).obj ≫
        (Scheme.Modules.pullbackComp ey.base αx.base).inv.app (L.pullback ⟨V, fx⟩).obj ≫ ·) hstep2)
  rw [hφ_def] at heq_comp
  exact trans_conjugate_globalSectionsSmul φ r
    α.base ey.base αx.base hα hey' hαx
    (congrArg Pseudofunctor.CoGrothendieck.Hom.base hconj) Tα heq_comp

/-- Helper: lift the trivialization `e` and vertical automorphism `α` to a conjugation
`α ≫ ey = ey ≫ trivialTorsorRightTranslationLift g` in `(BT).X.toSchPseudofunctor.CoGrothendieck`,
isolated from `torusCharacterLine`. -/
private lemma torusCharacterLine_trivial_rightTranslation_conj_data
    (y : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (x : y.base ⟶ Spec (CommRingCat.of K))
    (e : (Ω).obj y ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (he : ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (g : Over.mk x ⟶ Tgrp.X)
    (α : y ⟶ y)
    (hα : (Ω).map α = e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv) :
    ∃ ey : y ⟶ trivialTorsorObj (Tgrp := Tgrp) x,
      ey.base = eqToHom (rfl : y.base = (trivialTorsorObj (Tgrp := Tgrp) x).base) ∧
      α ≫ ey = ey ≫ trivialTorsorRightTranslationLift (Tgrp := Tgrp) g := by
  let _ : (ΩBT (Tgrp := Tgrp)).IsEquivalence := ΩBT_isEquivalence (Tgrp := Tgrp)
  let eBT : (ΩBT (Tgrp := Tgrp)).obj y ≅ (ΩBT (Tgrp := Tgrp)).obj (trivialTorsorObj (Tgrp := Tgrp) x) := e
  let ey : y ≅ trivialTorsorObj (Tgrp := Tgrp) x := (ΩBT (Tgrp := Tgrp)).preimageIso eBT
  have hmap_ey : (ΩBT (Tgrp := Tgrp)).map ey.hom = eBT.hom := (ΩBT (Tgrp := Tgrp)).map_preimage eBT.hom
  have hey_base : ey.hom.base = eqToHom (rfl : y.base = (trivialTorsorObj (Tgrp := Tgrp) x).base) := by
    obtain ⟨h, hh⟩ := he
    have h2 : ((ΩBT (Tgrp := Tgrp)).map ey.hom).base.left = eqToHom h := by
      rw [hmap_ey]
      exact hh
    exact ΩBT_base_eq_id (Tgrp := Tgrp) (y' := y) (y := trivialTorsorObj (Tgrp := Tgrp) x)
      rfl ey.hom h h2
  have hα' : (ΩBT (Tgrp := Tgrp)).map α =
      eBT.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ eBT.inv := hα
  have hαBT : (ΩBT (Tgrp := Tgrp)).map α =
      eBT.hom ≫ (ΩBT (Tgrp := Tgrp)).map (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g) ≫ eBT.inv :=
    hα'.trans (congrArg (fun m => eBT.hom ≫ m ≫ eBT.inv)
      (trivialTorsorRightTranslationLift_map (Tgrp := Tgrp) g).symm)
  exact ⟨ey.hom, hey_base, preimageIso_conj (ΩBT (Tgrp := Tgrp)) eBT hαBT⟩

/-- On any test object `y` of `BT` whose torsor is trivialized over `x : y.base ⟶ Spec K`,
any vertical automorphism `α : y ⟶ y` corresponding to right translation by `g : Over.mk x ⟶ Tgrp.X`
induces multiplication by `charUnit split χ g` on `(torusCharacterLine split χ).pullback y`. -/
theorem torusCharacterLine_trivial_rightTranslation_action
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (y : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (x : y.base ⟶ Spec (CommRingCat.of K))
    (e : (Ω).obj y ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (he : ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (g : Over.mk x ⟶ Tgrp.X)
    (α : y ⟶ y) (hαbase : α.base = 𝟙 y.base)
    (hα : (Ω).map α = e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.base
        ((torusCharacterLine split χ).pullback y)).symm ≫
      (stackFiniteLocallyFree_trans (torusCharacterLine split χ) α).hom.hom =
    (Scheme.Modules.pullbackCongr hαbase).hom.app ((torusCharacterLine split χ).pullback y).obj ≫
      (Scheme.Modules.pullbackId y.base).hom.app ((torusCharacterLine split χ).pullback y).obj ≫
      Scheme.Modules.globalSectionsSmul ((torusCharacterLine split χ).pullback y).obj
        (charUnit split χ g).val := by
  obtain ⟨eS⟩ := torusCharacterLine_trivial_over_base split χ
  obtain ⟨ey, hey_base, hα_conj⟩ :=
    torusCharacterLine_trivial_rightTranslation_conj_data (Tgrp := Tgrp) y x e he g α hα
  have hr : (eqToHom (rfl : (trivialTorsorObj (Tgrp := Tgrp) x).base = y.base)).appTop.hom
      (charUnit split χ g).val = (charUnit split χ g).val := by
    rw [eqToHom_refl]
    exact ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := y.base)) (charUnit split χ g).val
  exact stackFiniteLocallyFree_trans_conjugate_smul (torusCharacterLine split χ)
    (y := y) (yx := trivialTorsorObj (Tgrp := Tgrp) x) rfl α
    (trivialTorsorRightTranslationLift (Tgrp := Tgrp) g) ey
    hαbase (trivialTorsorRightTranslationLift_base (Tgrp := Tgrp) g) hey_base hα_conj
    (charUnit split χ g).val (charUnit split χ g).val hr
    (torusCharacterLine_trivial_rightTranslation_trans_x split χ eS x g)

end CharacterLineAction

end HodgeAtoms.Stack
