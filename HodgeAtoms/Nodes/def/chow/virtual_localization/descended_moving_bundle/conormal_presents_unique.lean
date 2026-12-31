module
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cell_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.affine_etale_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_conormal_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_class_detects
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.terminal_etale_presentation.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

/-!
# The conormal surjection presenting a map is unique
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

private theorem cell_family_transport {F Q P : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {p₁ p₂ : StackInGroupoids.Hom P F}
    (N : StackFiniteLocallyFreeModule Q)
    (m : (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier ⟶
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier) : ∀ (W : (AlgebraicSpaceEtaleObject P.toSchPseudofunctor)ᵒᵖ)
      (s₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
        (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N))).carrier
        W.unop)),
      ∃ s₁ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
          (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))).carrier
          W.unop),
        (∀ j, (show (stackFiniteLocallyFree_dual N).carrier.val.obj
            (op ((Pseudofunctor.CoGrothendieck.map t).obj
              ((Pseudofunctor.CoGrothendieck.map p₁).obj (etaleElemToCoGroth W.unop j))))
          from s₁.1 j) =
          (show (stackFiniteLocallyFree_dual N).carrier.val.obj
            (op ((Pseudofunctor.CoGrothendieck.map t).obj
              ((Pseudofunctor.CoGrothendieck.map p₁).obj (etaleElemToCoGroth W.unop j))))
          from (m.val.app (op (etaleElemToCoGroth W.unop j))).hom
            (show (stackFiniteLocallyFree_dual N).carrier.val.obj
              (op ((Pseudofunctor.CoGrothendieck.map t).obj
                ((Pseudofunctor.CoGrothendieck.map p₂).obj (etaleElemToCoGroth W.unop j))))
            from s₂.1 j))) ∧
        ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
            (stackFiniteLocallyFree_toEtaleMap m) ≫
          (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).hom).val.app W
          (stackFiniteLocallyFree_toEtaleSection _ W s₂) =
        stackFiniteLocallyFree_toEtaleSection _ W s₁ := by
    intro W s₂
    have compat₂ : ∀ {j₁ j₂} (f : j₁ ⟶ j₂),
        (etaleSectionsFunctor (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N))).carrier
          W.unop).map f (s₂.1 j₁) = s₂.1 j₂ := s₂.2
    -- The carrier maps of `pullback p (dual M)` and `dual (pullback p M)` agree on
    -- sections, since `dualPullbackIso` is the identity on sections.
    have hcarrier : ∀ {p : StackInGroupoids.Hom P F}
        {y₁ y : P.toSchPseudofunctor.CoGrothendieck} (φ : y₁ ⟶ y)
        (x : (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
          (op y)),
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier.val.map φ.op x =
          (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t N))).carrier.val.map
            φ.op x := by
      intro p y₁ y φ x
      have hnat := congrFun
        (congrArg (fun u => u.hom) ((dualPullbackIso p (stackFiniteLocallyFree_pullback t N)).hom.val.naturality φ.op)) x
      simp only [CategoryTheory.comp_apply, ModuleCat.restrictScalars.map_apply,
        dualPullbackIso_hom_app] at hnat
      exact hnat
    -- Maps in the two etale section functors agree: both are defeq to the carrier
    -- maps, which agree by `hcarrier`.
    have hmap : ∀ {p : StackInGroupoids.Hom P F} {j₁ j₂} (f : j₁ ⟶ j₂)
        (x : (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
          (op (etaleElemToCoGroth W.unop j₁))),
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier W.unop).map f
            (show (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
              (op (etaleElemToCoGroth W.unop j₁)) from x) =
          (show (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
              (op (etaleElemToCoGroth W.unop j₂)) from
            (etaleSectionsFunctor (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t N))).carrier
              W.unop).map f x) := by
      intro p j₁ j₂ f x
      show (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier.val.map
            (etaleElemHomToCoGroth W.unop f).op x =
          (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t N))).carrier.val.map
            (etaleElemHomToCoGroth W.unop f).op x
      exact hcarrier _ _
    -- `m` commutes with the etale section functor maps (naturality of `m`).
    have hmapm : ∀ {j₁ j₂} (f : j₁ ⟶ j₂)
        (x : (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
          (op (etaleElemToCoGroth W.unop j₁))),
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier W.unop).map f
            ((m.val.app (op (etaleElemToCoGroth W.unop j₁))).hom x) =
          (m.val.app (op (etaleElemToCoGroth W.unop j₂))).hom
            ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback t N))).carrier W.unop).map f x) := by
      intro j₁ j₂ f x
      have hnat := congrFun
        (congrArg (fun u => u.hom) (m.val.naturality (etaleElemHomToCoGroth W.unop f).op)) x
      simp only [CategoryTheory.comp_apply] at hnat
      show (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier.val.map
            (etaleElemHomToCoGroth W.unop f).op
            ((m.val.app (op (etaleElemToCoGroth W.unop j₁))).hom x) =
          (m.val.app (op (etaleElemToCoGroth W.unop j₂))).hom
            ((stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback t N))).carrier.val.map
              (etaleElemHomToCoGroth W.unop f).op x)
      exact hnat.symm
    -- `t₂`: the family `s₂` read in the pullback-of-dual carrier.
    let t₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
        (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback t N))).carrier W.unop) :=
      ⟨fun j => (show (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
          (op (etaleElemToCoGroth W.unop j)) from s₂.1 j), by
        intro j₁ j₂ f
        exact (hmap f (s₂.1 j₁)).trans (s₂.2 f)⟩
    -- `s₁'`: apply `m` pointwise.
    let s₁' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
        (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback t N))).carrier W.unop) :=
      ⟨fun j => (m.val.app (op (etaleElemToCoGroth W.unop j))).hom
          (show (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
            (op (etaleElemToCoGroth W.unop j)) from t₂.1 j), by
        intro j₁ j₂ f
        exact (hmapm f (show (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
              (op (etaleElemToCoGroth W.unop j₁)) from s₂.1 j₁)).trans
          ((congrArg (fun z => (m.val.app (op (etaleElemToCoGroth W.unop j₂))).hom z)
              (hmap f (s₂.1 j₁))).trans
            (congrArg (fun z => (m.val.app (op (etaleElemToCoGroth W.unop j₂))).hom z)
              (s₂.2 f)))⟩
    -- `s₁`: read `s₁'` in the dual-of-pullback carrier.
    let s₁ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor
        (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))).carrier
        W.unop) :=
      ⟨fun j => (show (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
          (op (etaleElemToCoGroth W.unop j)) from s₁'.1 j), by
        intro j₁ j₂ f
        exact (hmap f (show (stackFiniteLocallyFree_dual
              (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))).carrier.val.obj
              (op (etaleElemToCoGroth W.unop j₁)) from s₁'.1 j₁)).symm.trans (s₁'.2 f)⟩
    refine ⟨s₁, fun j => rfl, ?_⟩
    have hinv : ∀ j, ((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app
        (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j) = t₂.1 j := by
      intro j
      have h2 := dualPullbackIso_hom_app p₂ (stackFiniteLocallyFree_pullback t N)
        (etaleElemToCoGroth W.unop j)
        (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app
          (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j))
      have h4 : (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).hom.val.app
          (op (etaleElemToCoGroth W.unop j))).hom
          (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app
            (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j))) = s₂.1 j := by
        have h5 := congrArg (fun u => (u.val.app (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j))
          (dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv_hom_id
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          CategoryTheory.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
          CategoryTheory.id_apply] at h5
        exact h5
      calc (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app
            (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j))
          = (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).hom.val.app
              (op (etaleElemToCoGroth W.unop j))).hom
              (((dualPullbackIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app
                (op (etaleElemToCoGroth W.unop j))).hom (s₂.1 j))) := h2.symm
        _ = s₂.1 j := h4
        _ = t₂.1 j := rfl
    have stepA : (dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app W
        (stackFiniteLocallyFree_toEtaleSection _ W s₂) =
        stackFiniteLocallyFree_toEtaleSection _ W t₂ := by
      rw [dualPullbackEtaleIso_inv]
      exact stackFiniteLocallyFree_toEtaleMap_section _ W s₂ t₂ hinv
    have stepB : (stackFiniteLocallyFree_toEtaleMap m).val.app W
        (stackFiniteLocallyFree_toEtaleSection _ W t₂) =
        stackFiniteLocallyFree_toEtaleSection _ W s₁' :=
      stackFiniteLocallyFree_toEtaleMap_section _ W t₂ s₁' (fun j => rfl)
    have stepC : (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).hom.val.app W
        (stackFiniteLocallyFree_toEtaleSection _ W s₁') =
        stackFiniteLocallyFree_toEtaleSection _ W s₁ := by
      rw [dualPullbackEtaleIso_hom]
      exact stackFiniteLocallyFree_toEtaleMap_section _ W s₁' s₁
        (fun j => dualPullbackIso_hom_app p₁ (stackFiniteLocallyFree_pullback t N)
          (etaleElemToCoGroth W.unop j) (s₁'.1 j))
    show (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).hom.val.app W
        ((stackFiniteLocallyFree_toEtaleMap m).val.app W
          ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv.val.app W
            (stackFiniteLocallyFree_toEtaleSection _ W s₂))) =
      stackFiniteLocallyFree_toEtaleSection _ W s₁
    rw [stepA, stepB, stepC]

private theorem presented_class_eq {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    (p : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶
        dmConormalModule i hX hF) (hp : ConormalSurjectionPresents Q p) :
      ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
        (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
        ∀ (R : Γ(c.schemeMap.conormal.obj, ⊤) → (dmConormalModule i hX hF).val.obj (op c.source.object)),
          (∀ z, ∃ (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
            (w : (cotangentKernelInSourceRing.{u + 1}
              (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op c.source.object)),
            z = Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
              (Scheme.Hom.pullbackSections c.schemeMap c.schemeMap.ker.sheaf ⊤ σ) ∧
            dmConormalKernelInclusion i hX hF c.source.object w =
              dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
                (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) ∧
            dmConormalClass i hX hF c.source.object w = R z) →
        let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
          HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
        let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
        let j : c.source.object.V.obj.Elements := Functor.elementsMk _ (op c.source.U)
          (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))
        let y₂ : Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)
        let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
        ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ y₂) (_ : e.base = c.schemeMap)
          (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : x ⟶ A.u)
          (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (y₂) ⟶ schemePointObject A.t)
          (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
            squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
              (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
          (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
            (show c.target.U ⟶ A.T from b.base) A.immersion),
          let D := stackFiniteLocallyFree_dual N
          let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
          let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
            (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
              (stackFiniteLocallyFree_trans N a)).inv ≫
              (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
              @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
                a.base b.base A.closed hc sq
          let _I := c.schemeMap.ker.sheaf
          ∀ (q : E.dual.obj ⟶ c.schemeMap.conormal.obj) (_ : q = qc)
            (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
            (z : Γ(E.dual.obj, ⊤)),
            ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
                (show D.carrier.val.obj (op x) from
                  (show D.carrier.val.obj (op (etaleElemToCoGroth c.source.object
                    j)) from s.1 j)) =
              Scheme.Hom.pullbackSections (𝟙 c.source.U) E.dual.obj ⊤ z →
            p.val.app (op c.source.object)
                (stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s) =
              R (q.app ⊤ z) := by
  intro c hcart hc R rep φ y j y₂ x e he A hA a b hab sq D E qc _I q eq s z hz
  subst q
  obtain ⟨σ, w, hσ, hw, hr⟩ := rep (qc.app ⊤ z)
  have pp := (conormalSurjectionPresents_iff Q p).mp hp c hcart hc e he A hA a b hab sq
  exact (pp s z σ w hz hσ hw).trans hr

private theorem affine_chart_sections {F Q P Z : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hj : Stack.IsClosedImmersion j)
    (cell : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {Q₁ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))}
    {Q₂ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N))}
    {q₁ : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        dmConormalModule j hZ hP}
    {q₂ : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        dmConormalModule j hZ hP}
    (h₁ : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₁
      ((dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₁))
    (h₂ : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₂
      ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₂))
    (m : (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier ⟶
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier)
    (hm : ∀ (y : P.toSchPseudofunctor.CoGrothendieck)
      (s : (stackFiniteLocallyFree_dual N).carrier.val.obj
        (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj y)))),
      (show (stackFiniteLocallyFree_dual N).carrier.val.obj
          (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj y))) from (m.val.app (op y)).hom s) =
        ((stackFiniteLocallyFree_dual N).carrier.val.map
          (squareCellComponent p₁ t p₂ t cell y).op).hom s)
    (h : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap m) ≫ q₁ = q₂)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (ha : IsAffine c.target.U)
      (hc : IsDmCartesianChart c) (hc2 : AlgebraicGeometry.IsClosedImmersion c.schemeMap)
      (e : (Pseudofunctor.CoGrothendieck.map
            (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom)).obj
          ((schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) :
            Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor) ⟶
          ((schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)) :
            Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor))
      (he : e.base = c.schemeMap)
      (a : (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj
          ((schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) :
            Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor) ⟶ D.u)
      (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj
          ((schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)) :
            Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor) ⟶
        schemePointObject D.t)
      (hab : (Pseudofunctor.CoGrothendieck.map j).map a ≫ D.arrow =
        @squareCellComponent (ofAlgSpace c.source.object.V) P (ofAlgSpace c.target.object.V) Z
            c.source.object.v j
            ((HodgeAtoms.Stack.ofPresheafHom c.square.1.hom) :
              (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶
                (ofAlgSpace c.target.object.V).toSchPseudofunctor)
            c.target.object.v c.square.2.symm
            ((schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) :
              Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor) ≫
          (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
      (sq : IsPullback c.schemeMap (show c.source.U ⟶ D.u.base from a.base)
        (show c.target.U ⟶ D.T from b.base) D.immersion)
      (sqθ : IsPullback c.schemeMap
        (show c.source.U ⟶ c.source.U from
          (squareCellComponent p₁ t p₂ t cell
            ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj
              (schemePointObject (T := c.source.U)
                (ofPresheafHom c.source.chart.inv.hom)))).base)
        (𝟙 c.target.U) c.schemeMap) :
  let x := (CoGrothendieck.map c.source.object.v).obj
    (schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))
  let M₁ := stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N)
  let M₂ := stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N)
  let qc₁ := (dualPullbackIsoOfIso a.base (M₁.pullback D.u) (M₁.pullback x)
      (stackFiniteLocallyFree_trans M₁ a)).inv ≫
    (Scheme.Modules.pullback a.base).map (Q₁.map D hD) ≫ conormalCartesianMap sq
  let qc₂ := (dualPullbackIsoOfIso a.base (M₂.pullback D.u) (M₂.pullback x)
      (stackFiniteLocallyFree_trans M₂ a)).inv ≫
    (Scheme.Modules.pullback a.base).map (Q₂.map D hD) ≫ conormalCartesianMap sq
  let θ := squareCellComponent p₁ t p₂ t cell x
  qc₁ = (dualPullbackIsoOfIso θ.base _ _ (stackFiniteLocallyFree_trans N θ)).inv ≫
    (Scheme.Modules.pullback θ.base).map qc₂ ≫ conormalCartesianMap sqθ := by
  intro x M₁ M₂ qc₁ qc₂ θ
  -- Step 1a: the presented maps are transported by `m`, by category algebra from `h`.
  have hμmap : (dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₂ =
      ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap m) ≫
        (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).hom) ≫
      ((dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₁) := by
    rw [← h]
    simp only [Category.assoc]
    rw [← Category.assoc (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).hom
        (dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).inv q₁,
      Iso.hom_inv_id, Category.id_comp]

  have hc' : AlgebraicGeometry.IsClosedImmersion c.schemeMap := hc2
  let E₂ : FiniteLocallyFreeSheaf c.source.U := M₂.pullback x
  let E₁ : FiniteLocallyFreeSheaf c.source.U := M₁.pullback x
  let g : c.source.U ⟶ c.source.U := θ.base
  let eθ : (Scheme.Modules.pullback g).obj E₂.dual.obj ≅ E₁.dual.obj :=
    dualPullbackIsoOfIso θ.base _ _ (stackFiniteLocallyFree_trans N θ)
  have ext1 := dual_conormal_ext (U := c.source.U) (T := c.target.U)
    (i := c.schemeMap) (g := g) (E := E₂) (E' := E₁)
    (squareCellComponent_base p₁ t p₂ t cell x) sqθ ha eθ
  let f₁ : E₁.dual.obj ⟶ c.schemeMap.conormal.obj := qc₁
  have ext2 := ext1 f₁
  let f₂ : E₂.dual.obj ⟶ c.schemeMap.conormal.obj := qc₂
  have ext3 := ext2 f₂
  refine ext3 ?_
  intro z
  let J := Functor.elementsMk c.source.object.V.obj (op c.source.U)
    (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))
  obtain ⟨s₂, hs₂⟩ := dual_chart_family (stackFiniteLocallyFree_dual M₂) c.source z
  obtain ⟨s₁, hs₁, hsec⟩ := cell_family_transport N m (op c.source.object) s₂
  let z₁ : Γ((M₁.pullback x).dual.obj, ⊤) := s₁.1 J
  have hz : z₁ = eθ.hom.app ⊤
      (Scheme.Hom.pullbackSections g E₂.dual.obj ⊤ z) :=
    (hs₁ J).trans ((hm x (s₂.1 J)).trans ((congrArg
      (fun z' => ((stackFiniteLocallyFree_dual N).carrier.val.map θ.op).hom z') hs₂).trans
        (dual_restrict_app N θ z)))
  have hz' := congrArg (fun t => f₁.app ⊤ t) hz.symm
  with_reducible refine hz'.trans ?_
  obtain ⟨R, hR, rep⟩ := conormal_class_detects hj c hc ha
  have hpr₁ := presented_class_eq Q₁ ((dualPullbackEtaleIso p₁
    (stackFiniteLocallyFree_pullback t N)).inv ≫ q₁) h₁ c hc hc2 R rep e he D hD a b hab sq f₁ rfl s₁ z₁
    (dual_chart_eval M₁ x z₁)
  have hval₂ : (((stackFiniteLocallyFree_dual M₂).pullbackIso x).hom.app
      (op (Over.mk (𝟙 x)))).hom (s₂.1 J) =
      Scheme.Hom.pullbackSections (𝟙 x.base) (M₂.pullback x).dual.obj ⊤ z :=
    (congrArg (fun z' => (((stackFiniteLocallyFree_dual M₂).pullbackIso x).hom.app
      (op (Over.mk (𝟙 x)))).hom z') hs₂).trans (dual_chart_eval M₂ x z)
  have hpr₂ := presented_class_eq Q₂ ((dualPullbackEtaleIso p₂
    (stackFiniteLocallyFree_pullback t N)).inv ≫ q₂) h₂ c hc hc2 R rep e he D hD a b hab sq f₂ rfl s₂ z hval₂

  have hvv := congrArg (fun l => l.val.app (op c.source.object)
    (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual M₂)
      (op c.source.object) s₂)) hμmap
  have mid := (congrArg (fun w => ((dualPullbackEtaleIso p₁
    (stackFiniteLocallyFree_pullback t N)).inv ≫ q₁).val.app (op c.source.object) w)
    hsec.symm).trans hvv.symm
  have result := hR (hpr₁.symm.trans (mid.trans hpr₂))
  with_reducible exact result

/-- Let `N` be a finite locally free module on `Q` and let `cell` be an invertible modification of the two
morphisms `t ∘ p₁` and `t ∘ p₂` from `P` to `Q`. If conormal surjections `Q₁` and `Q₂` of a closed
immersion `j` with source `P`, from the duals of the two pullbacks of `N`, present maps which agree under
the isomorphism of the two pullbacks given by `cell`, then `Q₁` and `Q₂` agree on all smooth charts under
the same isomorphism. -/
theorem ConormalSurjectionPresents.map_eq_of_cell {F Q P Z : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hj : Stack.IsClosedImmersion j)
    (cell : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {Q₁ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))}
    {Q₂ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N))}
    {q₁ : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        dmConormalModule j hZ hP}
    {q₂ : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        dmConormalModule j hZ hP}
    (h₁ : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₁
      ((dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₁))
    (h₂ : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₂
      ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫ q₂))
    (m : (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier ⟶
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback t N))).carrier)
    (hm : ∀ (y : P.toSchPseudofunctor.CoGrothendieck)
      (s : (stackFiniteLocallyFree_dual N).carrier.val.obj
        (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj y)))),
      (show (stackFiniteLocallyFree_dual N).carrier.val.obj
          (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj y))) from (m.val.app (op y)).hom s) =
        ((stackFiniteLocallyFree_dual N).carrier.val.map
          (squareCellComponent p₁ t p₂ t cell y).op).hom s)
    (h : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap m) ≫ q₁ = q₂)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (sq : IsPullback D.immersion
      (show D.u.base ⟶ D.u.base from (squareCellComponent p₁ t p₂ t cell D.u).base) (𝟙 D.T)
      D.immersion) :
    Q₁.map D hD =
      (dualPullbackIsoOfIso (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj D.u)))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
          (stackFiniteLocallyFree_trans N (squareCellComponent p₁ t p₂ t cell D.u))).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)).map (Q₂.map D hD) ≫
          conormalCartesianMap sq := by
  refine affine_etale_cell hZ hj cell N (Q₁ := Q₁) (Q₂ := Q₂) ?_ D hD sq
  intro A ha ht hA sA
  obtain ⟨v, hv, p, k, H⟩ := exists_terminal_etale_presentation hP hZ hj A ht
  let c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ) :=
    ⟨⟨⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A.u.base, v, hv⟩, A.u.base, Iso.refl _⟩,
     ⟨⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A.T, A.t, ht⟩, A.T, Iso.refl _⟩, p⟩
  let x := (CoGrothendieck.map c.source.object.v).obj
    (schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))
  let δ : (CoGrothendieck.map j).obj x ⟶ schemePointObject A.t :=
    (CoGrothendieck.ι Z.toSchPseudofunctor A.u.base).map
      ((p.2.inv.as.app ⟨op A.u.base⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 A.u.base)))) ≫
      (CoGrothendieck.map A.t).map k
  have hc : IsDmCartesianChart c := H.1
  have hd : c.schemeMap = A.immersion := H.2.1
  have hb : (show A.u.base ⟶ A.T from δ.base) = c.schemeMap := H.2.2.1
  have hδ : Nonempty (IsTerminal (CostructuredArrow.mk δ)) := H.2.2.2
  have hc2 : AlgebraicGeometry.IsClosedImmersion c.schemeMap := by
    rw [hd]
    exact A.closed
  obtain ⟨a, hₐ, -⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian x δ
  have sa : IsPullback c.schemeMap a.base (𝟙 A.T) A.immersion := by
    rw [← hb]
    exact (isPullback_of_terminal_arrows A.arrow A.cartesian δ hδ (𝟙 _) a
      ((Category.comp_id _).trans hₐ.symm)).flip
  have : IsIso a.base := by
    have aid : a.base = 𝟙 A.u.base := by
      apply (cancel_mono A.immersion).mp
      exact sa.w.symm.trans ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm))
    rw [aid]
    exact (inferInstance : IsIso (𝟙 A.u.base))
  have sx : IsPullback c.schemeMap (squareCellComponent p₁ t p₂ t cell x).base (𝟙 A.T) c.schemeMap := by
    rw [squareCellComponent_base]
    exact IsPullback.id_vert _
  refine conormal_pullback_injective (stackFiniteLocallyFree_pullback p₁
    (stackFiniteLocallyFree_pullback t N)) a sa ?_
  refine Eq.trans ?_ (cell_pullback_comm cell N a sa sA sx (Q₂.map A hA)).symm
  have he : k.base = c.schemeMap := (Category.id_comp k.base).symm.trans hb
  have test0 := affine_chart_sections (F := F) (Q := Q) (P := P) (Z := Z)
    (t := t) (p₁ := p₁) (p₂ := p₂) (j := j) (hP := hP) (hZ := hZ)
    (Q₁ := Q₁) (Q₂ := Q₂) (q₁ := q₁) (q₂ := q₂) hj cell N h₁ h₂ m hm h A hA c ha hc hc2
  have test1 := test0 k he
  have test2 := test1 a
  have test3 := test2 (𝟙 (schemePointObject A.t))
  have hcomm := hₐ.trans (congrArg (fun w => (CoGrothendieck.ι Z.toSchPseudofunctor A.u.base).map
    ((p.2.inv.as.app ⟨op A.u.base⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 A.u.base)))) ≫ w)
      (Category.comp_id ((CoGrothendieck.map A.t).map k)).symm)
  let y : (ofAlgSpace c.source.object.V).toSchPseudofunctor.CoGrothendieck :=
    schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
  let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
    ofPresheafHom c.square.1.hom
  have hcell : squareCellComponent c.source.object.v j φ c.target.object.v c.square.2.symm y =
      (CoGrothendieck.ι Z.toSchPseudofunctor A.u.base).map
        ((p.2.inv.as.app ⟨op A.u.base⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 A.u.base)))) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans
      (totalModificationComponent_hom c.square.2.symm y))
  have hcomm' := hcomm.trans (congrArg (fun w => w ≫
    (CoGrothendieck.map A.t).map k ≫ 𝟙 (schemePointObject A.t)) hcell.symm)
  have test4 := test3 hcomm' sa sx
  with_reducible exact test4

end HodgeAtoms
