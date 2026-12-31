module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_rho
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_action
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_pieces
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

/-- Compatibility of `Pseudofunctor.CoGrothendieck.map` with the fibre inclusion `ι`. -/
private theorem coGroth_map_ι {F₁ F₂ : SchPseudofunctor.{0}} (α : F₁ ⟶ F₂) (V₀ : Scheme.{0})
    {u₁ u₂ : F₁.obj ⟨op V₀⟩} (k : u₁ ⟶ u₂) :
    (map α).map ((Pseudofunctor.CoGrothendieck.ι F₁ V₀).map k) =
      (Pseudofunctor.CoGrothendieck.ι F₂ V₀).map ((α.app ⟨op V₀⟩).toFunctor.map k) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · have hmid : (α.app ⟨op V₀⟩).toFunctor.map ((F₁.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂) ≫
        (α.naturality (𝟙 V₀).op.toLoc).hom.toNatTrans.app u₂ =
        (F₂.mapId ⟨op V₀⟩).inv.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂) := by
      have hni : (α.naturality (𝟙 V₀).op.toLoc).hom.toNatTrans.app u₂ ≫
          (F₂.mapId ⟨op V₀⟩).hom.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂) =
          (α.app ⟨op V₀⟩).toFunctor.map ((F₁.mapId ⟨op V₀⟩).hom.toNatTrans.app u₂) := by
        have h := congrArg (fun τ => τ.toNatTrans.app u₂) (α.naturality_id ⟨op V₀⟩)
        change (α.naturality (𝟙 V₀).op.toLoc).hom.toNatTrans.app u₂ ≫
            (F₂.mapId ⟨op V₀⟩).hom.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂) =
            (α.app ⟨op V₀⟩).toFunctor.map ((F₁.mapId ⟨op V₀⟩).hom.toNatTrans.app u₂) ≫ 𝟙 _ ≫ 𝟙 _ at h
        exact h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))
      have hinv2 : ((F₂.mapId ⟨op V₀⟩).inv.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂) ≫
          (F₂.mapId ⟨op V₀⟩).hom.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂)) = 𝟙 _ :=
        congrArg (fun τ => τ.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂))
          (F₂.mapId ⟨op V₀⟩).inv_hom_id
      apply (cancel_mono ((F₂.mapId ⟨op V₀⟩).hom.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂))).mp
      exact (Category.assoc _ _ _).trans
        ((congrArg ((α.app ⟨op V₀⟩).toFunctor.map ((F₁.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂) ≫ ·)
            hni).trans
          ((CategoryTheory.Functor.map_comp (α.app ⟨op V₀⟩).toFunctor _ _).symm.trans
            ((congrArg (α.app ⟨op V₀⟩).toFunctor.map
              (congrArg (fun τ => τ.toNatTrans.app u₂) (F₁.mapId ⟨op V₀⟩).inv_hom_id)).trans
              ((CategoryTheory.Functor.map_id (α.app ⟨op V₀⟩).toFunctor u₂).trans hinv2.symm))))
    change (α.app ⟨op V₀⟩).toFunctor.map (k ≫ (F₁.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂) ≫
        (α.naturality (𝟙 V₀).op.toLoc).hom.toNatTrans.app u₂ =
      ((α.app ⟨op V₀⟩).toFunctor.map k ≫
        (F₂.mapId ⟨op V₀⟩).inv.toNatTrans.app ((α.app ⟨op V₀⟩).toFunctor.obj u₂)) ≫ 𝟙 _
    exact (congrArg (· ≫ (α.naturality (𝟙 V₀).op.toLoc).hom.toNatTrans.app u₂)
        (CategoryTheory.Functor.map_comp (α.app ⟨op V₀⟩).toFunctor k
          ((F₁.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((α.app ⟨op V₀⟩).toFunctor.map k ≫ ·) hmid).trans
          (Category.comp_id _).symm))
  · rfl

/-- Faithfulness of the fibre inclusion `ι` into `F.CoGrothendieck`. -/
private theorem coGroth_ι_faithful {F : SchPseudofunctor.{0}} (V₀ : Scheme.{0})
    {u₁ u₂ : F.obj ⟨op V₀⟩} (k₁ k₂ : u₁ ⟶ u₂)
    (h : (Pseudofunctor.CoGrothendieck.ι F V₀).map k₁ =
      (Pseudofunctor.CoGrothendieck.ι F V₀).map k₂) :
    k₁ = k₂ := by
  have hf : k₁ ≫ (F.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂ =
      k₂ ≫ (F.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂ :=
    eq_of_heq (congr_arg_heq Pseudofunctor.CoGrothendieck.Hom.fiber h)
  exact (cancel_mono ((F.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂)).mp hf

/-- Any morphism in `F.CoGrothendieck` over `𝟙 V₀` lies in the image of the fibre inclusion `ι`. -/
private theorem exists_coGroth_eq_ι_of_base_id {F : SchPseudofunctor.{0}} {V₀ : Scheme.{0}}
    {u₁ u₂ : F.obj ⟨op V₀⟩} (c : (⟨V₀, u₁⟩ : F.CoGrothendieck) ⟶ ⟨V₀, u₂⟩)
    (hc : c.base = 𝟙 V₀) :
    ∃ α : u₁ ⟶ u₂, c = (Pseudofunctor.CoGrothendieck.ι F V₀).map α := by
  have heq : (F.map c.base.op.toLoc).toFunctor.obj u₂ = (F.map (𝟙 ⟨op V₀⟩)).toFunctor.obj u₂ :=
    congrArg (fun g : V₀ ⟶ V₀ => (F.map g.op.toLoc).toFunctor.obj u₂) hc
  let α : u₁ ⟶ u₂ :=
    c.fiber ≫ eqToHom heq ≫ (F.mapId ⟨op V₀⟩).hom.toNatTrans.app u₂
  refine ⟨α, ?_⟩
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · have hinv : ((F.mapId ⟨op V₀⟩).hom.toNatTrans.app u₂ ≫
        (F.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂) = 𝟙 _ :=
      congrArg (fun τ => τ.toNatTrans.app u₂) (F.mapId ⟨op V₀⟩).hom_inv_id
    have h1 : α ≫ (F.mapId ⟨op V₀⟩).inv.toNatTrans.app u₂ = c.fiber ≫ eqToHom heq :=
      (Category.assoc _ _ _).trans
        ((congrArg (c.fiber ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (eqToHom heq ≫ ·) hinv).trans (Category.comp_id _)))))
    exact (Category.comp_id c.fiber).symm.trans
      ((congrArg (c.fiber ≫ ·) (eqToHom_refl _ _).symm).trans
        ((congrArg (c.fiber ≫ ·) (eqToHom_trans heq heq.symm).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom heq.symm) h1.symm))))
  · exact hc

/-- Pure categorical diagram chase used to compare the two paths to the universal torsor. -/
private theorem diagram_compEq_gen {D : Type*} [Category D]
    {a₁ a₂ b₁ b₂ c₁ c₂ d : D}
    (mq : a₁ ⟶ a₂) (e₁₁ : a₁ ⟶ b₁) (e₁₂ : a₂ ⟶ b₂) (ψ : b₁ ⟶ b₂)
    (ρ₁ : b₁ ⟶ d) (ρ₂ : b₂ ⟶ d) (me₂₁ : a₁ ⟶ c₁) (me₂₂ : a₂ ⟶ c₂)
    (toT₁ : c₁ ⟶ d) (toT₂ : c₂ ⟶ d) (meq : c₁ ⟶ c₂)
    (hfac₁ : e₁₁ ≫ ρ₁ = me₂₁ ≫ toT₁)
    (hfac₂ : e₁₂ ≫ ρ₂ = me₂₂ ≫ toT₂)
    (hnat : mq ≫ e₁₂ = e₁₁ ≫ ψ)
    (hψρ : ψ ≫ ρ₂ = ρ₁)
    (htoT : meq ≫ toT₂ = toT₁) :
    (mq ≫ me₂₂) ≫ toT₂ = (me₂₁ ≫ meq) ≫ toT₂ := by
  calc (mq ≫ me₂₂) ≫ toT₂
      = mq ≫ me₂₂ ≫ toT₂ := Category.assoc _ _ _
    _ = mq ≫ e₁₂ ≫ ρ₂ := congrArg (mq ≫ ·) hfac₂.symm
    _ = (mq ≫ e₁₂) ≫ ρ₂ := (Category.assoc _ _ _).symm
    _ = (e₁₁ ≫ ψ) ≫ ρ₂ := congrArg (· ≫ ρ₂) hnat
    _ = e₁₁ ≫ ψ ≫ ρ₂ := Category.assoc _ _ _
    _ = e₁₁ ≫ ρ₁ := congrArg (e₁₁ ≫ ·) hψρ
    _ = me₂₁ ≫ toT₁ := hfac₁
    _ = me₂₁ ≫ meq ≫ toT₂ := congrArg (me₂₁ ≫ ·) htoT.symm
    _ = (me₂₁ ≫ meq) ≫ toT₂ := (Category.assoc _ _ _).symm

/-- Polymorphic comparison of the two paths to the target object `t` in an arbitrary category `D`,
taking the fibre objects `u₁, u₂` and `b₁, b₂` directly without referencing a fibre product stack. -/
private theorem mixedChartYr_full_compEq_gen
    {F_q F_B F_H : SchPseudofunctor.{0}}
    (qL : F_q ⟶ F_H) (cl : F_B ⟶ F_H)
    {D : Type*} [Category D] (Sig : F_H.CoGrothendieck ⥤ D)
    {idB : F_B.CoGrothendieck} {t : D}
    (eClass : Sig.obj ((map cl).obj idB) ⟶ t)
    (V₀ : Scheme.{0})
    {u₁ u₂ : F_q.obj ⟨op V₀⟩} {b₁ b₂ : F_B.obj ⟨op V₀⟩}
    (m₁ : (⟨V₀, b₁⟩ : F_B.CoGrothendieck) ⟶ idB)
    (m₂ : (⟨V₀, b₂⟩ : F_B.CoGrothendieck) ⟶ idB)
    (iso₁ : (qL.app ⟨op V₀⟩).toFunctor.obj u₁ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₁)
    (iso₂ : (qL.app ⟨op V₀⟩).toFunctor.obj u₂ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₂)
    (hEq : b₁ ⟶ b₂)
    (αFst : u₁ ⟶ u₂)
    (cMor : (⟨V₀, u₁⟩ : F_q.CoGrothendieck) ⟶ ⟨V₀, u₂⟩)
    (hcMor_ι : cMor = (Pseudofunctor.CoGrothendieck.ι F_q V₀).map αFst)
    {r₁ r₂ : D}
    (e₁₁ : Sig.obj ((map qL).obj ⟨V₀, u₁⟩) ⟶ r₁)
    (e₁₂ : Sig.obj ((map qL).obj ⟨V₀, u₂⟩) ⟶ r₂)
    (ψ : r₁ ⟶ r₂) (ρ₁ : r₁ ⟶ t) (ρ₂ : r₂ ⟶ t)
    (hfac₁ : e₁₁ ≫ ρ₁ = Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₁) ≫
      (Sig.map ((map cl).map m₁) ≫ eClass))
    (hfac₂ : e₁₂ ≫ ρ₂ = Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₂) ≫
      (Sig.map ((map cl).map m₂) ≫ eClass))
    (hnat : Sig.map ((map qL).map cMor) ≫ e₁₂ = e₁₁ ≫ ψ)
    (hψρ : ψ ≫ ρ₂ = ρ₁)
    (htoId : (Pseudofunctor.CoGrothendieck.ι F_B V₀).map hEq ≫ m₂ = m₁) :
    let ιH := Pseudofunctor.CoGrothendieck.ι F_H V₀ ⋙ Sig
    let toT₂ := Sig.map ((map cl).map m₂) ≫ eClass
    ιH.map (((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂) ≫ toT₂ =
      ιH.map (iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq)) ≫ toT₂ := by
  intro ιH toT₂
  let toT₁ := Sig.map ((map cl).map m₁) ≫ eClass
  have hq_map : ιH.map ((qL.app ⟨op V₀⟩).toFunctor.map αFst) =
      Sig.map ((map qL).map cMor) :=
    congrArg Sig.map ((coGroth_map_ι qL V₀ αFst).symm.trans
      (congrArg (map qL).map hcMor_ι.symm))
  have hm : Sig.map ((map cl).map ((Pseudofunctor.CoGrothendieck.ι F_B V₀).map hEq)) ≫
      Sig.map ((map cl).map m₂) =
      Sig.map ((map cl).map m₁) :=
    (Functor.map_comp _ _ _).symm.trans
      (congrArg Sig.map ((Functor.map_comp _ _ _).symm.trans
        (congrArg (map cl).map htoId)))
  have htoT : ιH.map ((cl.app ⟨op V₀⟩).toFunctor.map hEq) ≫ toT₂ = toT₁ :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eClass)
        ((congrArg (· ≫ _) (congrArg Sig.map (coGroth_map_ι cl V₀ hEq).symm)).trans hm))
  have hdiag := diagram_compEq_gen
    (Sig.map ((map qL).map cMor)) e₁₁ e₁₂ ψ ρ₁ ρ₂
    (ιH.map iso₁) (ιH.map iso₂) toT₁ toT₂
    (ιH.map ((cl.app ⟨op V₀⟩).toFunctor.map hEq))
    hfac₁ hfac₂ hnat hψρ htoT
  have hL : ιH.map (((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂) =
      Sig.map ((map qL).map cMor) ≫ ιH.map iso₂ :=
    (Functor.map_comp ιH _ _).trans (congrArg (· ≫ ιH.map iso₂) hq_map)
  have hR : ιH.map (iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq)) =
      ιH.map iso₁ ≫ ιH.map ((cl.app ⟨op V₀⟩).toFunctor.map hEq) :=
    Functor.map_comp ιH _ _
  exact (congrArg (· ≫ toT₂) hL).trans (hdiag.trans (congrArg (· ≫ toT₂) hR.symm))

/-- Abstract faithfulness criterion: two fibre morphisms in `F_mix` with equal images under `R`
(via `χMixed` and `ρChart`) have equal images under `cF` when `R`-equality forces `cF`-equality. -/
private theorem mixedChartYr_faithful_gen {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    [IsAffineHom G.X.hom]
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    {F_mix F_q : SchPseudofunctor.{0}}
    (toQ : F_mix ⟶ F_q)
    (R : F_mix.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χMixed : R ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S₀))) ≅
      Pseudofunctor.CoGrothendieck.forget F_mix)
    (ρChart : R ⟶ (Functor.const F_mix.CoGrothendieck).obj t)
    (hR_inj : ∀ {x₁ x₂ : F_mix.CoGrothendieck} (m₁ m₂ : x₁ ⟶ x₂),
      R.map m₁ = R.map m₂ → (map toQ).map m₁ = (map toQ).map m₂)
    (V₀ : Scheme.{0}) {y₁ y₂ : F_mix.obj ⟨op V₀⟩} (α₁ α₂ : y₁ ⟶ y₂) :
    (toQ.app ⟨op V₀⟩).toFunctor.map α₁ = (toQ.app ⟨op V₀⟩).toFunctor.map α₂ := by
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
  let m₁ := (Pseudofunctor.CoGrothendieck.ι F_mix V₀).map α₁
  let m₂ := (Pseudofunctor.CoGrothendieck.ι F_mix V₀).map α₂
  have hRbase : (R.map m₁).base = (R.map m₂).base := by
    apply Over.OverMorphism.ext
    have h1 : (R.map m₁).base.left ≫ χMixed.hom.app ⟨V₀, y₂⟩ = χMixed.hom.app ⟨V₀, y₁⟩ ≫ 𝟙 V₀ :=
      χMixed.hom.naturality m₁
    have h2 : (R.map m₂).base.left ≫ χMixed.hom.app ⟨V₀, y₂⟩ = χMixed.hom.app ⟨V₀, y₁⟩ ≫ 𝟙 V₀ :=
      χMixed.hom.naturality m₂
    exact (cancel_mono (χMixed.hom.app ⟨V₀, y₂⟩)).mp (h1.trans h2.symm)
  have hRu : E.map (R.map m₁) = E.map (R.map m₂) := by
    have hsq := torsorTotalSpaceCartesianSquare G (ρChart.app ⟨V₀, y₂⟩)
    apply hsq.hom_ext
    · have h1 : E.map (R.map m₁) ≫ E.map (ρChart.app ⟨V₀, y₂⟩) = E.map (ρChart.app ⟨V₀, y₁⟩) :=
        (Functor.map_comp E _ _).symm.trans
          (congrArg E.map ((ρChart.naturality m₁).trans (Category.comp_id _)))
      have h2 : E.map (R.map m₂) ≫ E.map (ρChart.app ⟨V₀, y₂⟩) = E.map (ρChart.app ⟨V₀, y₁⟩) :=
        (Functor.map_comp E _ _).symm.trans
          (congrArg E.map ((ρChart.naturality m₂).trans (Category.comp_id _)))
      exact h1.trans h2.symm
    · exact ((torsorTotalSpaceCartesianSquare G (R.map m₁)).w).trans
        ((congrArg ((R.obj ⟨V₀, y₁⟩).fiber.π ≫ ·) hRbase).trans
          (torsorTotalSpaceCartesianSquare G (R.map m₂)).w.symm)
  have hReq : R.map m₁ = R.map m₂ := torsor_coGrothendieck_hom_ext G hRbase hRu
  have hceq : (map toQ).map m₁ = (map toQ).map m₂ := hR_inj m₁ m₂ hReq
  exact coGroth_ι_faithful V₀ _ _
    ((coGroth_map_ι toQ V₀ α₁).symm.trans (hceq.trans (coGroth_map_ι toQ V₀ α₂)))

/-- Polymorphic lift of a total-category morphism `wMor` over `⟨V₀, u₁⟩` and `⟨V₀, u₂⟩` along an
equivalence `Ftot` to a fibre morphism `αFst : u₁ ⟶ u₂` and `CoGrothendieck` morphism `cMor`
compatible with `e₁`. -/
private theorem lift_cMor_from_wMor_gen
    {F_q : SchPseudofunctor.{0}}
    {W_cat R_cat : Type*} [Category W_cat] [Category R_cat]
    (Ftot : F_q.CoGrothendieck ⥤ W_cat) [Ftot.IsEquivalence]
    (projR : W_cat ⥤ R_cat) (baseR : R_cat ⥤ Scheme.{0})
    (qSig : F_q.CoGrothendieck ⥤ R_cat)
    (mAct_hom : ∀ z : F_q.CoGrothendieck, baseR.obj (projR.obj (Ftot.obj z)) ⟶ z.base)
    (mAct_inv : ∀ z : F_q.CoGrothendieck, z.base ⟶ baseR.obj (projR.obj (Ftot.obj z)))
    (hmAct_inv_hom : ∀ z, mAct_inv z ≫ mAct_hom z = 𝟙 z.base)
    (hmAct_nat : ∀ {z₁ z₂ : F_q.CoGrothendieck} (m : z₁ ⟶ z₂),
      baseR.map (projR.map (Ftot.map m)) ≫ mAct_hom z₂ = mAct_hom z₁ ≫ m.base)
    (e₁_hom : ∀ z : F_q.CoGrothendieck, qSig.obj z ⟶ projR.obj (Ftot.obj z))
    (he₁_nat : ∀ {z₁ z₂ : F_q.CoGrothendieck} (m : z₁ ⟶ z₂),
      qSig.map m ≫ e₁_hom z₂ = e₁_hom z₁ ≫ projR.map (Ftot.map m))
    (V₀ : Scheme.{0}) {u₁ u₂ : F_q.obj ⟨op V₀⟩}
    (wMor : Ftot.obj ⟨V₀, u₁⟩ ⟶ Ftot.obj ⟨V₀, u₂⟩)
    (hbase_left : baseR.map (projR.map wMor) = mAct_hom ⟨V₀, u₁⟩ ≫ mAct_inv ⟨V₀, u₂⟩) :
    ∃ (αFst : u₁ ⟶ u₂)
      (cMor : (⟨V₀, u₁⟩ : F_q.CoGrothendieck) ⟶ ⟨V₀, u₂⟩),
      cMor = (Pseudofunctor.CoGrothendieck.ι F_q V₀).map αFst ∧
      qSig.map cMor ≫ e₁_hom ⟨V₀, u₂⟩ = e₁_hom ⟨V₀, u₁⟩ ≫ projR.map wMor := by
  let cMor : (⟨V₀, u₁⟩ : F_q.CoGrothendieck) ⟶ ⟨V₀, u₂⟩ := Ftot.preimage wMor
  have hcMor_map : Ftot.map cMor = wMor := Ftot.map_preimage wMor
  have hcMor_base : cMor.base = 𝟙 V₀ := by
    have hmnat := hmAct_nat cMor
    have hbase_eq : baseR.map (projR.map (Ftot.map cMor)) =
        mAct_hom ⟨V₀, u₁⟩ ≫ mAct_inv ⟨V₀, u₂⟩ :=
      (congrArg (fun m => baseR.map (projR.map m)) hcMor_map).trans hbase_left
    have h1 : mAct_hom ⟨V₀, u₁⟩ ≫ 𝟙 V₀ = mAct_hom ⟨V₀, u₁⟩ ≫ cMor.base :=
      (congrArg (mAct_hom ⟨V₀, u₁⟩ ≫ ·) (hmAct_inv_hom ⟨V₀, u₂⟩).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ mAct_hom ⟨V₀, u₂⟩) hbase_eq.symm).trans hmnat))
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ cMor.base) (hmAct_inv_hom ⟨V₀, u₁⟩).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (mAct_inv ⟨V₀, u₁⟩ ≫ ·) h1.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ 𝟙 V₀) (hmAct_inv_hom ⟨V₀, u₁⟩)).trans (Category.id_comp _))))))
  obtain ⟨αFst, hαFst_cMor⟩ := exists_coGroth_eq_ι_of_base_id cMor hcMor_base
  have hnatE₁ : qSig.map cMor ≫ e₁_hom ⟨V₀, u₂⟩ = e₁_hom ⟨V₀, u₁⟩ ≫ projR.map wMor :=
    (he₁_nat cMor).trans (congrArg (e₁_hom ⟨V₀, u₁⟩ ≫ ·) (congrArg projR.map hcMor_map))
  exact ⟨αFst, cMor, hαFst_cMor, hnatE₁⟩

/-- Cancellation in `H.CoGrothendieck` from equality after postcomposition and equal base maps. -/
private theorem torsor_eq_of_comp_eq_and_base_eq {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    [IsAffineHom G.X.hom]
    {x₁ x₂ t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck}
    (f₁ f₂ : x₁ ⟶ x₂) (g : x₂ ⟶ t)
    (hbase : f₁.base = f₂.base) (hcomp : f₁ ≫ g = f₂ ≫ g) :
    f₁ = f₂ := by
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
  apply torsor_coGrothendieck_hom_ext G hbase
  have hsq := torsorTotalSpaceCartesianSquare G g
  apply hsq.hom_ext
  · exact (Functor.map_comp E f₁ g).symm.trans
      ((congrArg E.map hcomp).trans (Functor.map_comp E f₂ g))
  · exact (torsorTotalSpaceCartesianSquare G f₁).w.trans
      ((congrArg (x₁.fiber.π ≫ ·) hbase).trans (torsorTotalSpaceCartesianSquare G f₂).w.symm)

/-- Polymorphic cancellation of `eqToHom` on both sides of a composition equality. -/
private theorem eq_of_eqToHom_comp_eqToHom {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f g : X₂ ⟶ Y₁}
    (h : eqToHom hX ≫ f ≫ eqToHom hY = eqToHom hX ≫ g ≫ eqToHom hY) : f = g := by
  subst hX; subst hY
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- Polymorphic fullness compatibility square in `F_H`, combining
`mixedChartYr_full_compEq_gen` with abstract faithfulness, base-map invariance, and cancellation. -/
private theorem mixedChartYr_full_hαW_gen {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {F_q F_B F_H : SchPseudofunctor.{0}}
    (qL : F_q ⟶ F_H) (cl : F_B ⟶ F_H)
    (Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck)
    (hSig_inj : ∀ {x y : F_H.CoGrothendieck} {f g : x ⟶ y}, Sig.map f = Sig.map g → f = g)
    (hSig_base : ∀ (V₀ : Scheme.{0}) {v₁ v₂ : F_H.obj ⟨op V₀⟩} (k₁ k₂ : v₁ ⟶ v₂),
      (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₁)).base =
        (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₂)).base)
    {idB : F_B.CoGrothendieck} {t : H.CoGrothendieck}
    (eClass : Sig.obj ((map cl).obj idB) ⟶ t)
    (V₀ : Scheme.{0})
    {u₁ u₂ : F_q.obj ⟨op V₀⟩} {b₁ b₂ : F_B.obj ⟨op V₀⟩}
    (m₁ : (⟨V₀, b₁⟩ : F_B.CoGrothendieck) ⟶ idB)
    (m₂ : (⟨V₀, b₂⟩ : F_B.CoGrothendieck) ⟶ idB)
    (iso₁ : (qL.app ⟨op V₀⟩).toFunctor.obj u₁ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₁)
    (iso₂ : (qL.app ⟨op V₀⟩).toFunctor.obj u₂ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₂)
    (hEq : b₁ ⟶ b₂)
    (αFst : u₁ ⟶ u₂)
    (cMor : (⟨V₀, u₁⟩ : F_q.CoGrothendieck) ⟶ ⟨V₀, u₂⟩)
    (hcMor_ι : cMor = (Pseudofunctor.CoGrothendieck.ι F_q V₀).map αFst)
    {r₁ r₂ : H.CoGrothendieck}
    (e₁₁ : Sig.obj ((map qL).obj ⟨V₀, u₁⟩) ⟶ r₁)
    (e₁₂ : Sig.obj ((map qL).obj ⟨V₀, u₂⟩) ⟶ r₂)
    (ψ : r₁ ⟶ r₂) (ρ₁ : r₁ ⟶ t) (ρ₂ : r₂ ⟶ t)
    (hfac₁ : e₁₁ ≫ ρ₁ =
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₁) ≫
      (Sig.map ((map cl).map m₁) ≫ eClass))
    (hfac₂ : e₁₂ ≫ ρ₂ =
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₂) ≫
      (Sig.map ((map cl).map m₂) ≫ eClass))
    (hnat : Sig.map ((map qL).map cMor) ≫ e₁₂ = e₁₁ ≫ ψ)
    (hψρ : ψ ≫ ρ₂ = ρ₁)
    (htoId : (Pseudofunctor.CoGrothendieck.ι F_B V₀).map hEq ≫ m₂ = m₁)
    (hcancel : ∀ {x₁ x₂ : H.CoGrothendieck} (f₁ f₂ : x₁ ⟶ x₂) (g : x₂ ⟶ t),
      f₁.base = f₂.base → f₁ ≫ g = f₂ ≫ g → f₁ = f₂) :
    ((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂ =
      iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq) := by
  let ιH := Pseudofunctor.CoGrothendieck.ι F_H V₀ ⋙ Sig
  have hFaith : ∀ {v₁ v₂ : F_H.obj ⟨op V₀⟩} (k₁ k₂ : v₁ ⟶ v₂),
      ιH.map k₁ = ιH.map k₂ → k₁ = k₂ := fun k₁ k₂ hk =>
    coGroth_ι_faithful V₀ k₁ k₂ (hSig_inj hk)
  apply hFaith
  have hcompEq := mixedChartYr_full_compEq_gen qL cl Sig eClass V₀ m₁ m₂ iso₁ iso₂ hEq αFst cMor
    hcMor_ι e₁₁ e₁₂ ψ ρ₁ ρ₂ hfac₁ hfac₂ hnat hψρ htoId
  let toT₂ := Sig.map ((map cl).map m₂) ≫ eClass
  have hbaseEq : (ιH.map (((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂)).base =
      (ιH.map (iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq))).base :=
    hSig_base V₀ (((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂)
      (iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq))
  exact hcancel _ _ toT₂ hbaseEq hcompEq

/-- Faithfulness and fibrewise base-map invariance of `sliceExtensionTotalComparison H` for any
slice pseudofunctor `H`. -/
private theorem sliceExtensionTotalComparison_props {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    let F_H := sliceExtension H
    let Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
    (∀ {x y : F_H.CoGrothendieck} {f g : x ⟶ y}, Sig.map f = Sig.map g → f = g) ∧
    (∀ (V₀ : Scheme.{0}) {v₁ v₂ : F_H.obj ⟨op V₀⟩} (k₁ k₂ : v₁ ⟶ v₂),
      (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₁)).base =
        (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₂)).base) := by
  intro F_H Sig
  have : (sliceExtensionTotalComparison H).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence H
  refine ⟨fun h => (sliceExtensionTotalComparison H).map_injective h, fun V₀ v₁ v₂ k₁ k₂ => ?_⟩
  apply Over.OverMorphism.ext
  have hbl1 := sliceExtensionTotalComparison_map_base_left H
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) V₀).map k₁)
  have hbl2 := sliceExtensionTotalComparison_map_base_left H
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) V₀).map k₂)
  exact eq_of_eqToHom_comp_eqToHom _ _ (hbl1.trans hbl2.symm)

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  schemeActionEquivariantChowStack

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)
local notation "hB" q => StackOver.ofAlgSpace
  (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q))

/-- Object-level formula for `map (a.toQuotient q).left` over abstract `Q` and `q`. -/
private theorem mixed_toQuotient_obj_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩) :
    (map (a.toQuotient q).left).obj ⟨V₀, y⟩ = ⟨V₀, y.fst⟩ := rfl

/-- Object-level formula for `map (twoFibreProductSnd q a.classifying).left` over abstract `Q` and `q`. -/
private theorem mixed_snd_obj_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩) :
    (map (StackOver.twoFibreProductSnd q a.classifying).left).obj ⟨V₀, y⟩ = ⟨V₀, y.snd⟩ := rfl

/-- Wrap a morphism equality with identity `eqToHom` transports on both sides. -/
private theorem eq_eqToHom_comp_comp_eqToHom {C : Type*} [Category C]
    {X Y : C} {f g : X ⟶ Y} (h : f = g) (h₁ : X = X) (h₂ : Y = Y) :
    f = eqToHom h₁ ≫ g ≫ eqToHom h₂ := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

/-- Heterogeneous version of `eq_eqToHom_comp_comp_eqToHom`, avoiding definitional comparison
between the transported endpoints. -/
private theorem eq_eqToHom_comp_comp_eqToHom_het {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₂ = Y₁)
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HEq f g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY := by
  subst hX; subst hY
  cases eq_of_heq h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Precompose a composition equality with identity `eqToHom` transports. -/
private theorem eqToHom_comp_comp_eqToHom_comp {C : Type*} [Category C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    (h₁ : X = X) (h₂ : Y = Y) :
    eqToHom h₁ ≫ f ≫ eqToHom h₂ ≫ g = k := by
  simp only [eqToHom_refl, Category.id_comp]
  exact h

/-- Precomposing `mixedChartToId` with a fibre equality morphism `homOfEq` over `V₀`, expressed
with explicit `eqToHom` transports from `mixed_snd_obj_eq` so instantiations need no unfolding. -/
private theorem mixedChartToId_comp_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (y₁ y₂ : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (hsnd : y₁.snd.down.as = y₂.snd.down.as) :
    let F_B := (hB a.pair.quotient.hom).X.toSchPseudofunctor
    eqToHom (mixed_snd_obj_eq a q V₀ y₁) ≫
      (Pseudofunctor.CoGrothendieck.ι F_B V₀).map
        (homOfEq (yoneda.obj a.pair.quotient.left) hsnd) ≫
      eqToHom (mixed_snd_obj_eq a q V₀ y₂).symm ≫
      (mixedChartToId a q).app ⟨V₀, y₂⟩ = (mixedChartToId a q).app ⟨V₀, y₁⟩ := by
  refine eqToHom_comp_comp_eqToHom_comp ?_ _ _
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · have hb₂ : ((mixedChartToId a q).app ⟨V₀, y₂⟩).base = y₂.snd.down.as :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (mixedChartToId_app a q ⟨V₀, y₂⟩)
    have hb₁ : ((mixedChartToId a q).app ⟨V₀, y₁⟩).base = y₁.snd.down.as :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (mixedChartToId_app a q ⟨V₀, y₁⟩)
    change 𝟙 V₀ ≫ ((mixedChartToId a q).app ⟨V₀, y₂⟩).base =
      ((mixedChartToId a q).app ⟨V₀, y₁⟩).base
    exact (Category.id_comp _).trans (hb₂.trans (hsnd.symm.trans hb₁.symm))
  · exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _

/-- Combined polymorphic fullness lift and 2-fibre-product square over arbitrary `H`, `F_q`, `F_B`,
`F_H`, `qL`, `cl`, `Sig`, parameterized by `z₁, z₂, wb₁, wb₂, e2₁, e2₂` with explicit equalities
so concrete instantiations need no definitional unfolding of `CoGrothendieck.map` or `sliceExtension`. -/
private theorem mixedChartYr_full_lift_and_square_gen {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {F_q F_B F_H : SchPseudofunctor.{0}}
    (qL : F_q ⟶ F_H) (cl : F_B ⟶ F_H)
    (Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck)
    (hSig_inj : ∀ {x y : F_H.CoGrothendieck} {f g : x ⟶ y}, Sig.map f = Sig.map g → f = g)
    (hSig_base : ∀ (V₀ : Scheme.{0}) {v₁ v₂ : F_H.obj ⟨op V₀⟩} (k₁ k₂ : v₁ ⟶ v₂),
      (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₁)).base =
        (Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map k₂)).base)
    {W_cat : Type*} [Category W_cat]
    (Ftot : F_q.CoGrothendieck ⥤ W_cat)
    (hFtot : Ftot.IsEquivalence)
    (projR : W_cat ⥤ H.CoGrothendieck)
    (mAct_hom : ∀ z : F_q.CoGrothendieck,
      (totalProj H).obj (projR.obj (Ftot.obj z)) ⟶ z.base)
    (mAct_inv : ∀ z : F_q.CoGrothendieck,
      z.base ⟶ (totalProj H).obj (projR.obj (Ftot.obj z)))
    (hmAct_inv_hom : ∀ z, mAct_inv z ≫ mAct_hom z = 𝟙 z.base)
    (hmAct_nat : ∀ {z₁ z₂ : F_q.CoGrothendieck} (m : z₁ ⟶ z₂),
      (totalProj H).map (projR.map (Ftot.map m)) ≫ mAct_hom z₂ = mAct_hom z₁ ≫ m.base)
    (e₁_hom : ∀ z : F_q.CoGrothendieck,
      Sig.obj ((map qL).obj z) ⟶ projR.obj (Ftot.obj z))
    (he₁_nat : ∀ {z₁ z₂ : F_q.CoGrothendieck} (m : z₁ ⟶ z₂),
      (map qL ⋙ Sig).map m ≫ e₁_hom z₂ = e₁_hom z₁ ≫ projR.map (Ftot.map m))
    {idB : F_B.CoGrothendieck} {t : H.CoGrothendieck}
    (eClass : Sig.obj ((map cl).obj idB) ⟶ t)
    (V₀ : Scheme.{0})
    {u₁ u₂ : F_q.obj ⟨op V₀⟩} {b₁ b₂ : F_B.obj ⟨op V₀⟩}
    {z₁ z₂ : F_q.CoGrothendieck} (hz₁ : z₁ = ⟨V₀, u₁⟩) (hz₂ : z₂ = ⟨V₀, u₂⟩)
    {wb₁ wb₂ : F_B.CoGrothendieck} (hwb₁ : wb₁ = ⟨V₀, b₁⟩) (hwb₂ : wb₂ = ⟨V₀, b₂⟩)
    (m₁ : wb₁ ⟶ idB) (m₂ : wb₂ ⟶ idB)
    (iso₁ : (qL.app ⟨op V₀⟩).toFunctor.obj u₁ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₁)
    (iso₂ : (qL.app ⟨op V₀⟩).toFunctor.obj u₂ ⟶ (cl.app ⟨op V₀⟩).toFunctor.obj b₂)
    (e2₁ : (map qL).obj z₁ ⟶ (map cl).obj wb₁)
    (e2₂ : (map qL).obj z₂ ⟶ (map cl).obj wb₂)
    (he2₁ : e2₁ = eqToHom (congrArg (map qL).obj hz₁) ≫
      (Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₁ ≫
      eqToHom (congrArg (map cl).obj hwb₁.symm))
    (he2₂ : e2₂ = eqToHom (congrArg (map qL).obj hz₂) ≫
      (Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₂ ≫
      eqToHom (congrArg (map cl).obj hwb₂.symm))
    (hEq : b₁ ⟶ b₂)
    (wMor : Ftot.obj z₁ ⟶ Ftot.obj z₂)
    (hb₁ : z₁.base = V₀) (hb₂ : z₂.base = V₀)
    (hbase_left : (totalProj H).map (projR.map wMor) =
      mAct_hom z₁ ≫ eqToHom (hb₁.trans hb₂.symm) ≫ mAct_inv z₂)
    (ρ₁ : projR.obj (Ftot.obj z₁) ⟶ t)
    (ρ₂ : projR.obj (Ftot.obj z₂) ⟶ t)
    (hfac₁ : e₁_hom z₁ ≫ ρ₁ =
      Sig.map e2₁ ≫ (Sig.map ((map cl).map m₁) ≫ eClass))
    (hfac₂ : e₁_hom z₂ ≫ ρ₂ =
      Sig.map e2₂ ≫ (Sig.map ((map cl).map m₂) ≫ eClass))
    (hψρ : projR.map wMor ≫ ρ₂ = ρ₁)
    (htoId : eqToHom hwb₁ ≫ (Pseudofunctor.CoGrothendieck.ι F_B V₀).map hEq ≫
        eqToHom hwb₂.symm ≫ m₂ = m₁)
    (hcancel : ∀ {x₁ x₂ : H.CoGrothendieck} (f₁ f₂ : x₁ ⟶ x₂) (g : x₂ ⟶ t),
      f₁.base = f₂.base → f₁ ≫ g = f₂ ≫ g → f₁ = f₂) :
    ∃ αFst : u₁ ⟶ u₂,
      ((qL.app ⟨op V₀⟩).toFunctor.map αFst) ≫ iso₂ =
        iso₁ ≫ ((cl.app ⟨op V₀⟩).toFunctor.map hEq) := by
  subst hz₁; subst hz₂; subst hwb₁; subst hwb₂
  have he2₁' : e2₁ = (Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₁ :=
    he2₁.trans (eq_eqToHom_comp_comp_eqToHom rfl _ _).symm
  have he2₂' : e2₂ = (Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₂ :=
    he2₂.trans (eq_eqToHom_comp_comp_eqToHom rfl _ _).symm
  have hfac₁' : e₁_hom ⟨V₀, u₁⟩ ≫ ρ₁ =
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₁) ≫
      (Sig.map ((map cl).map m₁) ≫ eClass) :=
    hfac₁.trans (congrArg (· ≫ _) (congrArg Sig.map he2₁'))
  have hfac₂' : e₁_hom ⟨V₀, u₂⟩ ≫ ρ₂ =
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map iso₂) ≫
      (Sig.map ((map cl).map m₂) ≫ eClass) :=
    hfac₂.trans (congrArg (· ≫ _) (congrArg Sig.map he2₂'))
  have htoId' : (Pseudofunctor.CoGrothendieck.ι F_B V₀).map hEq ≫ m₂ = m₁ :=
    (eqToHom_comp_comp_eqToHom_comp rfl _ _).symm.trans htoId
  simp only [eqToHom_refl, Category.id_comp] at hbase_left
  have := hFtot
  obtain ⟨αFst, cMor, hαFst_cMor, hnatE₁⟩ :=
    lift_cMor_from_wMor_gen Ftot projR (totalProj H)
      (map qL ⋙ Sig)
      mAct_hom mAct_inv hmAct_inv_hom hmAct_nat e₁_hom he₁_nat
      V₀ wMor hbase_left
  exact ⟨αFst, mixedChartYr_full_hαW_gen H qL cl Sig hSig_inj hSig_base eClass V₀ m₁ m₂
    iso₁ iso₂ hEq αFst cMor hαFst_cMor (e₁_hom ⟨V₀, u₁⟩) (e₁_hom ⟨V₀, u₂⟩) (projR.map wMor)
    ρ₁ ρ₂ hfac₁' hfac₂' hnatE₁ hψρ htoId' hcancel⟩

section IrredSlice

attribute [local irreducible] quotientSlice sliceExtension

/-- Componentwise formula for `mixedChartE₂` with explicit `eqToHom` transports from
`mixed_toQuotient_obj_eq` and `mixed_snd_obj_eq`, over abstract `Q` and `q` with `quotientSlice`
and `sliceExtension` held irreducible. -/
private theorem mixedChartE₂_hom_app_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩) :
    let F_H := (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))).X.toSchPseudofunctor
    (mixedChartE₂ a q).hom.app ⟨V₀, y⟩ =
      eqToHom (congrArg (map q.left).obj (mixed_toQuotient_obj_eq a q V₀ y)) ≫
        (Pseudofunctor.CoGrothendieck.ι F_H V₀).map y.iso.hom ≫
        eqToHom (congrArg (map a.classifying.left).obj (mixed_snd_obj_eq a q V₀ y).symm) :=
  eq_eqToHom_comp_comp_eqToHom_het
    (congrArg (map q.left).obj (mixed_toQuotient_obj_eq a q V₀ y))
    (congrArg (map a.classifying.left).obj (mixed_snd_obj_eq a q V₀ y).symm)
    (heq_of_eq (mixedChartE₂_hom_app a q ⟨V₀, y⟩))

end IrredSlice

section Irred

attribute [local irreducible] quotientSlice

/-- Naturality of `actionQuotientUnderlyingTestMarking` stated with left-associated `Ftot`. -/
private theorem mixedChartYr_mAct_nat {r : ℕ}
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    {z₁ z₂ : (sliceExtension (stackActionQuotientSlicePresentation (GTor(r)) F A).1).CoGrothendieck}
    (m : z₁ ⟶ z₂) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let mAct := (actionQuotientUnderlyingTestMarking G F A).val
    let Ftot := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    (totalProj H).map ((Pseudofunctor.CoGrothendieck.forget _).map (Ftot.map m)) ≫
      mAct.hom.app z₂ = mAct.hom.app z₁ ≫ m.base :=
  (actionQuotientUnderlyingTestMarking (GTor(r)) F A).val.hom.naturality m

/-- Naturality of `stackActionQuotientForgetTorsorMarking` stated with left-associated `Ftot`. -/
private theorem mixedChartYr_e1_nat {r : ℕ}
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    {z₁ z₂ : (sliceExtension (stackActionQuotientSlicePresentation (GTor(r)) F A).1).CoGrothendieck}
    (m : z₁ ⟶ z₂) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let Ftot := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    (map q.left ⋙ sliceExtensionTotalComparison H).map m ≫ e₁.hom.app z₂ =
      e₁.hom.app z₁ ≫ (Pseudofunctor.CoGrothendieck.forget _).map (Ftot.map m) :=
  (Classical.choose (stackActionQuotientForgetTorsorMarking (GTor(r)) F A)).hom.naturality m

/-- Factorization of `e₁.hom.app (cF.obj x) ≫ (mixedChartRho a F A).app x` in terms of
`mixedChartE₂`. -/
private theorem mixedChartRho_e1_hom_comp {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let Sig := sliceExtensionTotalComparison H
    let cl := map a.classifying.left
    e₁.hom.app (cF.obj x) ≫ (mixedChartRho a F A).app x =
      Sig.map ((mixedChartE₂ a q).hom.app x) ≫
        (Sig.map (cl.map ((mixedChartToId a q).app x)) ≫ (mixedChartEClass a).hom) := by
  intro G H q cF e₁ Sig cl
  exact (congrArg (e₁.hom.app (cF.obj x) ≫ ·) (mixedChartRho_app_eq a F A x)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (congrArg (fun τ => τ.app (cF.obj x)) e₁.hom_inv_id)).trans
        (Category.id_comp _)))

end Irred

section IrredInst

attribute [local irreducible] quotientSlice sliceExtensionTotalComparison sliceExtension

/-- Instantiation of `mixedChartYr_full_lift_and_square_gen` on `stackActionQuotient G F A` with
`quotientSlice`, `sliceExtensionTotalComparison`, and `sliceExtension` held irreducible. -/
private theorem mixedChartYr_full_inst {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (V₀ : Scheme.{0})
    (y₁ y₂ : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (hsnd_as : y₁.snd.down.as = y₂.snd.down.as)
    (wMor :
      let G := GTor(r)
      let P := stackActionQuotientSlicePresentation G F A
      let q := stackActionQuotientForget G F A
      let W := map (a.toQuotient q).left ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
      W.obj ⟨V₀, y₁⟩ ⟶ W.obj ⟨V₀, y₂⟩)
    (hbase_left :
      let G := GTor(r)
      let q := stackActionQuotientForget G F A
      let χMixed := Functor.isoWhiskerLeft (map (a.toQuotient q).left)
        (actionQuotientUnderlyingTestMarking G F A).val
      wMor.base.base.left = χMixed.hom.app ⟨V₀, y₁⟩ ≫ χMixed.inv.app ⟨V₀, y₂⟩)
    (hψ_ρ : wMor.base ≫ (mixedChartRho a F A).app ⟨V₀, y₂⟩ = (mixedChartRho a F A).app ⟨V₀, y₁⟩) :
    let q := stackActionQuotientForget (GTor(r)) F A
    ∃ αFst : y₁.fst ⟶ y₂.fst,
      ((q.left.app ⟨op V₀⟩).toFunctor.map αFst) ≫ y₂.iso.hom =
        y₁.iso.hom ≫ ((a.classifying.left.app ⟨op V₀⟩).toFunctor.map
          (homOfEq (yoneda.obj a.pair.quotient.left) hsnd_as)) := by
  intro q
  let G := GTor(r)
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let P := stackActionQuotientSlicePresentation G F A
  let F_q : SchPseudofunctor.{0} := (stackActionQuotient G F A).X.toSchPseudofunctor
  let F_B : SchPseudofunctor.{0} := (hB a.pair.quotient.hom).X.toSchPseudofunctor
  let F_H : SchPseudofunctor.{0} := (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor
  let qL : F_q ⟶ F_H := q.left
  let cl : F_B ⟶ F_H := a.classifying.left
  let Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
  let Ftot : F_q.CoGrothendieck ⥤ StackActionQuotientTotal G A :=
    sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  have : (sliceExtensionTotalComparison P.1).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence P.1
  let hFtot : Ftot.IsEquivalence :=
    ((sliceExtensionTotalComparison P.1).asEquivalence.trans P.2.val).isEquivalence_functor
  let projR : StackActionQuotientTotal G A ⥤ H.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget _
  let mAct := (actionQuotientUnderlyingTestMarking G F A).val
  let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
  let cF := map (a.toQuotient q).left
  let z₁ : F_q.CoGrothendieck := cF.obj ⟨V₀, y₁⟩
  let z₂ : F_q.CoGrothendieck := cF.obj ⟨V₀, y₂⟩
  let wb₁ : F_B.CoGrothendieck :=
    (map (StackOver.twoFibreProductSnd q a.classifying).left).obj ⟨V₀, y₁⟩
  let wb₂ : F_B.CoGrothendieck :=
    (map (StackOver.twoFibreProductSnd q a.classifying).left).obj ⟨V₀, y₂⟩
  let idB : F_B.CoGrothendieck := ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
  let m₁ : wb₁ ⟶ idB := (mixedChartToId a q).app ⟨V₀, y₁⟩
  let m₂ : wb₂ ⟶ idB := (mixedChartToId a q).app ⟨V₀, y₂⟩
  let e2₁ : (map qL).obj z₁ ⟶ (map cl).obj wb₁ := (mixedChartE₂ a q).hom.app ⟨V₀, y₁⟩
  let e2₂ : (map qL).obj z₂ ⟶ (map cl).obj wb₂ := (mixedChartE₂ a q).hom.app ⟨V₀, y₂⟩
  let hEq : y₁.snd ⟶ y₂.snd := homOfEq (yoneda.obj a.pair.quotient.left) hsnd_as
  let wMor' : Ftot.obj z₁ ⟶ Ftot.obj z₂ := wMor
  have hbase' : (totalProj H).map (projR.map wMor') =
      mAct.hom.app z₁ ≫ eqToHom ((rfl : z₁.base = V₀).trans (rfl : z₂.base = V₀).symm) ≫
        mAct.inv.app z₂ :=
    hbase_left.trans (congrArg (mAct.hom.app z₁ ≫ ·)
      ((congrArg (· ≫ mAct.inv.app z₂) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm)
  let eClass := (mixedChartEClass a).hom
  let ρ₁ : projR.obj (Ftot.obj z₁) ⟶ _ := (mixedChartRho a F A).app ⟨V₀, y₁⟩
  let ρ₂ : projR.obj (Ftot.obj z₂) ⟶ _ := (mixedChartRho a F A).app ⟨V₀, y₂⟩
  have hfac₁ : e₁.hom.app z₁ ≫ ρ₁ = Sig.map e2₁ ≫ (Sig.map ((map cl).map m₁) ≫ eClass) :=
    mixedChartRho_e1_hom_comp a F A ⟨V₀, y₁⟩
  have hfac₂ : e₁.hom.app z₂ ≫ ρ₂ = Sig.map e2₂ ≫ (Sig.map ((map cl).map m₂) ≫ eClass) :=
    mixedChartRho_e1_hom_comp a F A ⟨V₀, y₂⟩
  have hψρ' : projR.map wMor' ≫ ρ₂ = ρ₁ := hψ_ρ
  obtain ⟨hSig_inj, hSig_base⟩ := sliceExtensionTotalComparison_props H
  exact mixedChartYr_full_lift_and_square_gen H qL cl Sig hSig_inj hSig_base Ftot hFtot projR
    (fun z => mAct.hom.app z) (fun z => mAct.inv.app z)
    (fun z => congrArg (fun τ => τ.app z) mAct.inv_hom_id)
    (fun m => mixedChartYr_mAct_nat F A m)
    (fun z => e₁.hom.app z) (fun m => mixedChartYr_e1_nat F A m)
    eClass V₀ (mixed_toQuotient_obj_eq a q V₀ y₁) (mixed_toQuotient_obj_eq a q V₀ y₂)
    (mixed_snd_obj_eq a q V₀ y₁) (mixed_snd_obj_eq a q V₀ y₂) m₁ m₂ y₁.iso.hom y₂.iso.hom e2₁ e2₂
    (mixedChartE₂_hom_app_eq a q V₀ y₁) (mixedChartE₂_hom_app_eq a q V₀ y₂)
    hEq wMor' rfl rfl hbase' ρ₁ ρ₂
    hfac₁ hfac₂ hψρ' (mixedChartToId_comp_eq a q V₀ y₁ y₂ hsnd_as)
    (fun f₁ f₂ g hb hc => torsor_eq_of_comp_eq_and_base_eq G f₁ f₂ g hb hc)

end IrredInst

/-- Faithfulness and fullness of `(yr.left.app V).toFunctor` for the chart constructed in
`exists_mixedChartYr_core`. -/
theorem mixedChartYr_faithful_full
    (X : Over S) (T : Grp (Over S))
    [ModObj T.X X] [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hAss :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X) ≫ ModObj.smul (M := T.X) (X := X))
        a.pair.torsorObject.π Y cover)
    (ev :
      let G := GTor(r)
      letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
      let Z := schemeActionEquivariantChowStack T X ρ
      let Pmod : Mod (Over S) G.X := { X := X, mod := inferInstance }
      ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G Z.action Q → (Q ⟶ Pmod))
    (hev_inj : ∀ {Q} {f₁ f₂ : CoherentEquivariantMaps (GTor(r))
        (schemeActionEquivariantChowStack T X ρ).action Q}, ev f₁ = ev f₂ → f₁ = f₂)
    (hSubEq : ∀ {Q} {f₁ f₂ : CoherentEquivariantMaps (GTor(r))
        (schemeActionEquivariantChowStack T X ρ).action Q}, Subsingleton (f₁ ⟶ f₂))
    (hev_precomp : ∀ {Q₁ Q₂} (m : Q₁ ⟶ Q₂)
        (f : CoherentEquivariantMaps (GTor(r))
          (schemeActionEquivariantChowStack T X ρ).action Q₂),
        ev ((coherentEquivariantMapsPrecomp (GTor(r))
          (schemeActionEquivariantChowStack T X ρ).action m).obj f) = m ≫ ev f)
    (yr : StackOver.Hom
      (a.mixed (stackActionQuotientForget (GTor(r))
        (schemeActionEquivariantChowStack T X ρ).stack
        (schemeActionEquivariantChowStack T X ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hyr_base : ∀ (V : Scheme.{0})
      (y : (a.mixed (stackActionQuotientForget (GTor(r))
        (schemeActionEquivariantChowStack T X ρ).stack
        (schemeActionEquivariantChowStack T X ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((yr.left.app ⟨op V⟩).toFunctor.obj y).down.as ≫ Y.hom = y.snd.down.as)
    (hDesc :
      let G := GTor(r)
      let Z := schemeActionEquivariantChowStack T X ρ
      let P := stackActionQuotientSlicePresentation G Z.stack Z.action
      let q := stackActionQuotientForget G Z.stack Z.action
      let cF := map (a.toQuotient q).left
      let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
      let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
      let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
      let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
      ∀ x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
        ∃ φ : (R.obj x).base ⟶ (Over.map a.pair.quotient.hom).obj Y,
          (R.obj x).fiber.π ≫ φ = lift (E.map ((mixedChartRho a Z.stack Z.action).app x))
            (ev (W.obj x).fiber).hom ≫ cover ∧
          ((yr.left.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as = χMixed.inv.app x ≫ φ.left)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ((yr.left.app V).toFunctor).Faithful ∧ ((yr.left.app V).toFunctor).Full := by
  let G := GTor(r)
  let : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
  let Z := schemeActionEquivariantChowStack T X ρ
  let P := stackActionQuotientSlicePresentation G Z.stack Z.action
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let q := stackActionQuotientForget G Z.stack Z.action
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let cF := map (a.toQuotient q).left
  let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
  let ρChart := mixedChartRho a Z.stack Z.action
  let V₀ : Scheme.{0} := V.as.unop
  obtain ⟨hAssPb, _⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have hρ_base_left := (mixedChartRho_isHomLift a Z.stack Z.action).2
  have : (sliceExtensionTotalComparison P.1).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence P.1
  let Ftot := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  have : Ftot.IsEquivalence :=
    ((sliceExtensionTotalComparison P.1).asEquivalence.trans P.2.val).isEquivalence_functor
  constructor
  · -- Faithful
    refine ⟨fun {y₁ y₂} α₁ α₂ _ => ?_⟩
    apply CategoricalPullback.Hom.ext
    · exact mixedChartYr_faithful_gen G (⟨B, a.pair.torsorObject⟩ : H.CoGrothendieck)
        (a.toQuotient q).left R χMixed ρChart
        (fun m₁ m₂ hReq => by
          apply Ftot.map_injective
          apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hReq
          exact @Subsingleton.elim _ hSubEq _ _)
        V₀ α₁ α₂
    · exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
  · -- Full
    refine ⟨fun {y₁ y₂} gHom => ?_⟩
    have hobjEq : ((yr.left.app ⟨op V₀⟩).toFunctor.obj y₁).down.as =
        ((yr.left.app ⟨op V₀⟩).toFunctor.obj y₂).down.as := hom_eq (yoneda.obj Y.left) gHom
    have hsndEq : y₁.snd = y₂.snd := by
      rcases y₁ with ⟨y₁f, ⟨⟨b₁⟩⟩, y₁i⟩
      rcases y₂ with ⟨y₂f, ⟨⟨b₂⟩⟩, y₂i⟩
      dsimp only
      congr 2
      exact (hyr_base V₀ _).symm.trans ((congrArg (· ≫ Y.hom) hobjEq).trans (hyr_base V₀ _))
    have hsnd_as : y₁.snd.down.as = y₂.snd.down.as :=
      congrArg (fun z : ULift (Discrete (V₀ ⟶ B.left)) => z.down.as) hsndEq
    let x₁ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨V₀, y₁⟩
    let x₂ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨V₀, y₂⟩
    obtain ⟨φ₁, hφ₁, hobj₁⟩ := hDesc x₁
    obtain ⟨φ₂, hφ₂, hobj₂⟩ := hDesc x₂
    let bIsoLeft : (R.obj x₁).base.left ≅ (R.obj x₂).base.left :=
      (χMixed.app x₁) ≪≫ (χMixed.app x₂).symm
    have hinv₂ : χMixed.inv.app x₂ ≫ χMixed.hom.app x₂ = 𝟙 V₀ :=
      congrArg (fun τ => τ.app x₂) χMixed.inv_hom_id
    have hinv₁ : χMixed.hom.app x₁ ≫ χMixed.inv.app x₁ = 𝟙 (R.obj x₁).base.left :=
      congrArg (fun τ => τ.app x₁) χMixed.hom_inv_id
    have hbCompat_left : bIsoLeft.hom ≫ (ρChart.app x₂).base.left = (ρChart.app x₁).base.left :=
      (congrArg (bIsoLeft.hom ≫ ·) (hρ_base_left x₂)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (χMixed.hom.app x₁ ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ y₂.snd.down.as) hinv₂).trans (Category.id_comp _)))).trans
            ((congrArg (χMixed.hom.app x₁ ≫ ·) hsnd_as.symm).trans (hρ_base_left x₁).symm)))
    have hbIso_w : bIsoLeft.hom ≫ (R.obj x₂).base.hom = (R.obj x₁).base.hom :=
      (congrArg (bIsoLeft.hom ≫ ·) (ρChart.app x₂).base.w.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ B.hom) hbCompat_left).trans (ρChart.app x₁).base.w))
    let bIso : (R.obj x₁).base ≅ (R.obj x₂).base := Over.isoMk bIsoLeft hbIso_w
    have hbCompat : bIso.hom ≫ (ρChart.app x₂).base = (ρChart.app x₁).base :=
      Over.OverMorphism.ext ((Over.comp_left _ _).trans hbCompat_left)
    obtain ⟨ψ, hψ_base, hψ_ρ⟩ := torsor_hom_of_common_target G (ρChart.app x₁) (ρChart.app x₂)
      bIso hbCompat
    have hψ_φ : bIso.hom ≫ φ₂ = φ₁ := by
      apply Over.OverMorphism.ext
      exact (Over.comp_left _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (χMixed.hom.app x₁ ≫ ·) (hobj₂.symm.trans (hobjEq.symm.trans hobj₁))).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ φ₁.left) hinv₁).trans (Category.id_comp _)))))
    have hψ_f : E.map ψ ≫ (ev (W.obj x₂).fiber).hom = (ev (W.obj x₁).fiber).hom := by
      have hlift : lift (E.map (ρChart.app x₁)) (E.map ψ ≫ (ev (W.obj x₂).fiber).hom) =
          lift (E.map (ρChart.app x₁)) (ev (W.obj x₁).fiber).hom := by
        apply hAssPb.hom_ext
        · have hu : E.map ψ ≫ E.map (ρChart.app x₂) = E.map (ρChart.app x₁) :=
            (Functor.map_comp E ψ (ρChart.app x₂)).symm.trans (congrArg E.map hψ_ρ)
          have h1 : lift (E.map (ρChart.app x₁)) (E.map ψ ≫ (ev (W.obj x₂).fiber).hom) ≫ cover =
              E.map ψ ≫ lift (E.map (ρChart.app x₂)) (ev (W.obj x₂).fiber).hom ≫ cover :=
            (congrArg (· ≫ cover)
              ((congrArg (lift · _) hu.symm).trans (comp_lift _ _ _).symm)).trans
              (Category.assoc _ _ _)
          have h2 : E.map ψ ≫ lift (E.map (ρChart.app x₂)) (ev (W.obj x₂).fiber).hom ≫ cover =
              (R.obj x₁).fiber.π ≫ φ₁ :=
            (congrArg (E.map ψ ≫ ·) hφ₂.symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ φ₂) (torsorTotalSpaceCartesianSquare G ψ).w).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg ((R.obj x₁).fiber.π ≫ ·)
                      ((congrArg (· ≫ φ₂) hψ_base).trans hψ_φ)))))
          exact h1.trans (h2.trans hφ₁)
        · exact (lift_fst _ _).trans (lift_fst _ _).symm
      exact (lift_snd _ _).symm.trans ((congrArg (· ≫ snd U X) hlift).trans (lift_snd _ _))
    have hfibEq : (W.obj x₁).fiber =
        (coherentEquivariantMapsPrecomp G Z.action ((torsorTotalSpace G).map ψ)).obj
          (W.obj x₂).fiber := by
      apply hev_inj
      exact (Mod.Hom.ext hψ_f.symm).trans (hev_precomp ((torsorTotalSpace G).map ψ) (W.obj x₂).fiber).symm
    let wMor : W.obj x₁ ⟶ W.obj x₂ := ⟨ψ, eqToHom hfibEq⟩
    have hbase_wMor : wMor.base.base.left = χMixed.hom.app x₁ ≫ χMixed.inv.app x₂ :=
      congrArg CommaMorphism.left hψ_base
    obtain ⟨αFst, hαW⟩ :=
      mixedChartYr_full_inst a Z.stack Z.action V₀ y₁ y₂ hsnd_as wMor hbase_wMor hψ_ρ
    refine ⟨{ fst := αFst
              snd := homOfEq (yoneda.obj B.left) hsnd_as
              w := hαW }, ?_⟩
    exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _

end HodgeAtoms
