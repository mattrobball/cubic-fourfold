module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.atlas_dim_bounds
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.iso_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperSmoothCurveSpecialization.ConstantCoefficientsSpecialization
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.StructureSheafIsoNearSpecialFibreTransport
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an fppf `G`-torsor `Q` over `T'` equipped with a section `σ : T' ⟶ Q.E`, `G`-equivariant
morphisms `Q.E ⟶ P` into any `G`-scheme `P` correspond bijectively to `S`-morphisms `T' ⟶ P`
via precomposition with `σ`, naturally in `P`. -/
def torsorSectionEquiv {S : Scheme.{u}} (G : Grp (Over S))
    {T' : Over S} (Q : QuotientStackObj G.X (Over.mk (𝟙 S)) T')
    (σ : T' ⟶ Q.E) (hσ : σ ≫ Q.π = 𝟙 T')
    (P : Over S) [ModObj G.X P] :
    ((({ X := Q.E, mod := Q.act } : Mod (Over S) G.X) ⟶
      { X := P, mod := inferInstance })) ≃ (T' ⟶ P) := by
  let _ : ModObj G.X Q.E := Q.act
  have : IsIso (fppfTorsorMap Q.π Q.isTorsor.actOver) := Q.isTorsor.isTorsorIso
  let eTors : (G.X ⊗ Q.E).left ≅ pullback Q.π.left Q.π.left :=
    asIso (fppfTorsorMap Q.π Q.isTorsor.actOver)
  have heTors_fst : eTors.hom ≫ pullback.fst Q.π.left Q.π.left = γ[G.X, Q.E].left :=
    pullback.lift_fst _ _ _
  have heTors_snd : eTors.hom ≫ pullback.snd Q.π.left Q.π.left = (snd G.X Q.E).left :=
    pullback.lift_snd _ _ _
  have heTors_inv_fst : eTors.inv ≫ γ[G.X, Q.E].left = pullback.fst Q.π.left Q.π.left := by
    rw [← heTors_fst, Iso.inv_hom_id_assoc]
  have heTors_inv_snd : eTors.inv ≫ (snd G.X Q.E).left = pullback.snd Q.π.left Q.π.left := by
    rw [← heTors_snd, Iso.inv_hom_id_assoc]
  let pairL : Q.E.left ⟶ pullback Q.π.left Q.π.left :=
    pullback.lift (𝟙 Q.E.left) (Q.π.left ≫ σ.left) (by
      simp only [Category.id_comp, Category.assoc, ← Over.comp_left (f := σ) (g := Q.π), hσ,
        Over.id_left, Category.comp_id])
  have hpairL_snd : pairL ≫ pullback.snd Q.π.left Q.π.left = Q.π.left ≫ σ.left :=
    pullback.lift_snd _ _ _
  let pairInv : Q.E ⟶ G.X ⊗ Q.E :=
    Over.homMk (pairL ≫ eTors.inv) (by
      have hw : (G.X ⊗ Q.E).hom = (snd G.X Q.E).left ≫ Q.E.hom := (Over.w (snd G.X Q.E)).symm
      rw [hw, Category.assoc pairL eTors.inv ((snd G.X Q.E).left ≫ Q.E.hom),
        ← Category.assoc eTors.inv (snd G.X Q.E).left Q.E.hom, heTors_inv_snd,
        ← Category.assoc pairL (pullback.snd Q.π.left Q.π.left) Q.E.hom, hpairL_snd,
        Category.assoc, Over.w σ, Over.w Q.π])
  let γQ : Q.E ⟶ G.X := pairInv ≫ fst G.X Q.E
  have hpair_inv : pairInv = lift γQ (Q.π ≫ σ) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [γQ]
    · have hsnd : pairInv ≫ snd G.X Q.E = Q.π ≫ σ := by
        apply Over.OverMorphism.ext
        show (pairL ≫ eTors.inv) ≫ (snd G.X Q.E).left = (Q.π ≫ σ).left
        rw [Category.assoc, heTors_inv_snd, hpairL_snd]
        rfl
      rw [hsnd, lift_snd]
  have hγQ_act : lift γQ (Q.π ≫ σ) ≫ γ[G.X, Q.E] = 𝟙 Q.E := by
    rw [← hpair_inv]
    apply Over.OverMorphism.ext
    change (pairL ≫ eTors.inv) ≫ γ[G.X, Q.E].left = 𝟙 Q.E.left
    rw [Category.assoc, heTors_inv_fst, pullback.lift_fst]
  have hγQ_σ : σ ≫ γQ = toUnit T' ≫ η[G.X] := by
    have h1 : (lift (toUnit T' ≫ η[G.X]) σ).left ≫ eTors.hom = σ.left ≫ pairL := by
      apply pullback.hom_ext
      · rw [Category.assoc, heTors_fst, ← Over.comp_left, Category.assoc, pullback.lift_fst,
          Category.comp_id]
        exact congrArg CommaMorphism.left (one_smul (M := T' ⟶ G.X) σ)
      · rw [Category.assoc, heTors_snd, ← Over.comp_left, lift_snd, Category.assoc,
          pullback.lift_snd, ← Category.assoc, ← Over.comp_left, hσ]
        exact (Category.id_comp _).symm
    have h2 : (lift (toUnit T' ≫ η[G.X]) σ).left = σ.left ≫ pairL ≫ eTors.inv := by
      rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2' : lift (toUnit T' ≫ η[G.X]) σ = σ ≫ pairInv := by
      apply Over.OverMorphism.ext; exact h2
    calc σ ≫ γQ
        = (σ ≫ pairInv) ≫ fst G.X Q.E := by simp [γQ, Category.assoc]
      _ = lift (toUnit T' ≫ η[G.X]) σ ≫ fst G.X Q.E := by rw [← h2']
      _ = toUnit T' ≫ η[G.X] := lift_fst _ _
  have hγQ_mul : γ[G.X, Q.E] ≫ γQ = lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X] := by
    have h1 : (lift (lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X])
          (snd G.X Q.E ≫ Q.π ≫ σ)).left ≫ eTors.hom =
        γ[G.X, Q.E].left ≫ pairL := by
      apply pullback.hom_ext
      · rw [Category.assoc, heTors_fst, ← Over.comp_left, Category.assoc, pullback.lift_fst,
          Category.comp_id]
        apply congrArg CommaMorphism.left
        change (fst G.X Q.E * (snd G.X Q.E ≫ γQ)) • (snd G.X Q.E ≫ Q.π ≫ σ) = γ[G.X, Q.E]
        rw [mul_smul]
        have hinner : (snd G.X Q.E ≫ γQ) • (snd G.X Q.E ≫ Q.π ≫ σ) = snd G.X Q.E := by
          change lift (snd G.X Q.E ≫ γQ) (snd G.X Q.E ≫ Q.π ≫ σ) ≫ γ[G.X, Q.E] = snd G.X Q.E
          rw [← CartesianMonoidalCategory.comp_lift, Category.assoc, hγQ_act, Category.comp_id]
        rw [hinner]
        change lift (fst G.X Q.E) (snd G.X Q.E) ≫ γ[G.X, Q.E] = γ[G.X, Q.E]
        rw [lift_fst_snd, Category.id_comp]
      · rw [Category.assoc, heTors_snd, ← Over.comp_left, lift_snd, Category.assoc,
          pullback.lift_snd, ← Category.assoc, ← Over.comp_left, ← Over.comp_left,
          ← Category.assoc γ[G.X, Q.E] Q.π σ, Q.isTorsor.actOver]
    have h2 : (lift (lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X])
          (snd G.X Q.E ≫ Q.π ≫ σ)).left = γ[G.X, Q.E].left ≫ pairL ≫ eTors.inv := by
      have hcong := congrArg (· ≫ eTors.inv) h1
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hcong
      exact hcong.trans (Category.assoc γ[G.X, Q.E].left pairL eTors.inv).symm
    have h2' : lift (lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X])
          (snd G.X Q.E ≫ Q.π ≫ σ) = γ[G.X, Q.E] ≫ pairInv := by
      apply Over.OverMorphism.ext; exact h2
    calc γ[G.X, Q.E] ≫ γQ
        = (γ[G.X, Q.E] ≫ pairInv) ≫ fst G.X Q.E := by simp [γQ, Category.assoc]
      _ = lift (lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X])
            (snd G.X Q.E ≫ Q.π ≫ σ) ≫ fst G.X Q.E := by rw [← h2']
      _ = lift (fst G.X Q.E) (snd G.X Q.E ≫ γQ) ≫ μ[G.X] := lift_fst _ _
  refine
    { toFun := fun φ => σ ≫ φ.hom
      invFun := fun v =>
        { hom := lift γQ (Q.π ≫ v) ≫ γ[G.X, P]
          isModHom := ⟨by
            change γ[G.X, Q.E] ≫ lift γQ (Q.π ≫ v) ≫ γ[G.X, P] =
              (G.X ◁ (lift γQ (Q.π ≫ v) ≫ γ[G.X, P])) ≫ γ[G.X, P]
            rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hγQ_mul,
              ← Category.assoc γ[G.X, Q.E], Q.isTorsor.actOver, Category.assoc]
            change (fst G.X Q.E * (snd G.X Q.E ≫ γQ)) • (snd G.X Q.E ≫ Q.π ≫ v) =
              (fst G.X Q.E) • (snd G.X Q.E ≫ lift γQ (Q.π ≫ v) ≫ γ[G.X, P])
            rw [mul_smul]
            congr 1
            change lift (snd G.X Q.E ≫ γQ) (snd G.X Q.E ≫ Q.π ≫ v) ≫ γ[G.X, P] =
              snd G.X Q.E ≫ lift γQ (Q.π ≫ v) ≫ γ[G.X, P]
            rw [← CartesianMonoidalCategory.comp_lift, Category.assoc]⟩ }
      left_inv := fun φ => by
        apply Mod.Hom.ext
        change lift γQ (Q.π ≫ σ ≫ φ.hom) ≫ γ[G.X, P] = φ.hom
        have h1 : lift γQ (Q.π ≫ σ ≫ φ.hom) ≫ γ[G.X, P] =
            lift γQ (Q.π ≫ σ) ≫ (G.X ◁ φ.hom) ≫ γ[G.X, P] := by
          conv_lhs => rw [← Category.assoc Q.π σ φ.hom]
          rw [← lift_whiskerLeft γQ (Q.π ≫ σ) φ.hom, Category.assoc]
        have hsmul : γ[G.X, Q.E] ≫ φ.hom = (G.X ◁ φ.hom) ≫ γ[G.X, P] := φ.isModHom.smul_hom
        rw [h1, ← hsmul, ← Category.assoc, hγQ_act, Category.id_comp]
      right_inv := fun v => by
        change σ ≫ lift γQ (Q.π ≫ v) ≫ γ[G.X, P] = v
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hγQ_σ,
          ← Category.assoc σ, hσ, Category.id_comp]
        change (1 : T' ⟶ G.X) • v = v
        exact one_smul _ v }

/-- `torsorSectionEquiv` is restriction along the section. -/
lemma torsorSectionEquiv_apply {S : Scheme.{u}} (G : Grp (Over S))
    {T' : Over S} (Q : QuotientStackObj G.X (Over.mk (𝟙 S)) T')
    (σ : T' ⟶ Q.E) (hσ : σ ≫ Q.π = 𝟙 T')
    (P : Over S) [ModObj G.X P]
    (φ : ({ X := Q.E, mod := Q.act } : Mod (Over S) G.X) ⟶
      { X := P, mod := inferInstance }) :
    torsorSectionEquiv G Q σ hσ P φ = σ ≫ φ.hom := by
  simp only [torsorSectionEquiv, Equiv.coe_fn_mk]

end HodgeAtoms.Stack
