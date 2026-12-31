module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.local_retraction_family
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleGlobalSectionsFork

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma bigSectionsRestrictLE_id_eq {U W : Scheme.{u}} (b : W ⟶ U) (P : U.Modules)
    (t : Γ((Scheme.Modules.pullback (𝟙 U)).obj P, ⊤)) :
    Scheme.Modules.bigSectionsRestrictLE P b (Category.comp_id b) ⊤ ⊤ b.preimage_top.ge t =
      b.pullbackSectionsLE P ⊤ ⊤ b.preimage_top.ge
        (((Scheme.Modules.pullbackId U).hom.app P).app ⊤ t) := by
  let s : Γ(P, ⊤) := ((Scheme.Modules.pullbackId U).hom.app P).app ⊤ t
  have ht : t = ((Scheme.Modules.pullbackId U).inv.app P).app ⊤ s := by
    have hcomp' : (Scheme.Modules.pullbackId U).hom.app P ≫
        (Scheme.Modules.pullbackId U).inv.app P = 𝟙 _ :=
      Iso.hom_inv_id ((Scheme.Modules.pullbackId U).app P)
    exact (ConcreteCategory.congr_hom
      (congrArg (fun φ : (Scheme.Modules.pullback (𝟙 U)).obj P ⟶
          (Scheme.Modules.pullback (𝟙 U)).obj P => φ.app ⊤) hcomp') t).symm
  have h1 : Scheme.Modules.bigSectionsRestrictLE P b (Category.comp_id b) ⊤ ⊤ b.preimage_top.ge t =
      Scheme.Modules.bigSectionsRestrictLE P b (Category.comp_id b) ⊤ ⊤ b.preimage_top.ge
        (((Scheme.Modules.pullbackId U).inv.app P).app ⊤ s) :=
    congrArg (Scheme.Modules.bigSectionsRestrictLE P b (Category.comp_id b) ⊤ ⊤ b.preimage_top.ge) ht
  refine h1.trans ?_
  rw [Scheme.Modules.bigSectionsRestrictLE_apply]
  rw [← Scheme.Hom.pullbackSectionsLE_naturality b P ⊤ ⊤ b.preimage_top.ge
    ((Scheme.Modules.pullbackId U).inv.app P) s]
  have key := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality b) P
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at key
  have hI : (Scheme.Modules.pullbackComp b (𝟙 U)).symm.app P ≪≫
      (Scheme.Modules.pullback b).mapIso ((Scheme.Modules.pullbackId U).app P) =
        eqToIso (by simp) := Iso.ext (by simpa using key)
  have h2 : (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackId U).inv.app P) ≫
      (Scheme.Modules.pullbackComp b (𝟙 U)).hom.app P = eqToHom (by simp) :=
    congrArg Iso.inv hI
  have hid : (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackId U).inv.app P) ≫
      (Scheme.Modules.pullbackComp b (𝟙 U)).hom.app P ≫
      (Scheme.Modules.pullbackCongr (Category.comp_id b)).hom.app P = 𝟙 _ := by
    rw [reassoc_of% h2]
    simp [Scheme.Modules.pullbackCongr]
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) hid)
    (b.pullbackSectionsLE P ⊤ ⊤ b.preimage_top.ge s)

/-- The test-scheme point of `Z` over `U` obtained by evaluating a strong transformation
`u : h_U ⟶ Z` at `𝟙 U`. -/
abbrev chartTestPoint {Z : StackInGroupoids.{u}} (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      Z.toSchPseudofunctor) :
    Z.toSchPseudofunctor.CoGrothendieck :=
  ⟨U, (u.app (LocallyDiscrete.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))⟩

private lemma mapId_inv_comp_mapComp_inv
    {B₀ : Type*} [Category B₀] (P : CategoryTheory.Pseudofunctor (LocallyDiscrete B₀) Cat)
    {X Y : LocallyDiscrete B₀} (f : X ⟶ Y) (y : P.obj X) :
    (P.mapId Y).inv.toNatTrans.app ((P.map f).toFunctor.obj y) ≫
      (P.mapComp f (𝟙 Y)).inv.toNatTrans.app y =
    eqToHom (by
      change (P.map f).toFunctor.obj y = (P.map (f ≫ 𝟙 Y)).toFunctor.obj y
      rw [Category.comp_id]) := by
  have hmc_ih :
      (P.mapComp f (𝟙 Y)).inv.toNatTrans.app y ≫
        (P.mapComp f (𝟙 Y)).hom.toNatTrans.app y = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app (P.mapComp f (𝟙 Y)) y
  have hmi_ih :
      (P.mapId Y).inv.toNatTrans.app ((P.map f).toFunctor.obj y) ≫
        (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y) = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId Y) _
  have hR := P.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 Y) rfl f (Category.comp_id f) y
  have hmc_eq :
      eqToHom (by
        change (P.map f).toFunctor.obj y = (P.map (f ≫ 𝟙 Y)).toFunctor.obj y
        rw [Category.comp_id]) ≫
      (P.mapComp f (𝟙 Y)).hom.toNatTrans.app y =
      (P.mapComp' f (𝟙 Y) f (Category.comp_id f)).hom.toNatTrans.app y := by
    have hmap2 : ∀ {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂),
        (P.map₂ (eqToHom h)).toNatTrans.app y =
          eqToHom (by rw [h]) := by
      rintro g₁ _ rfl
      simp
    simp only [CategoryTheory.Pseudofunctor.mapComp', Iso.trans_hom]
    exact congrArg (· ≫ (P.mapComp f (𝟙 Y)).hom.toNatTrans.app y)
      (hmap2 (Category.comp_id f).symm).symm
  have hmi_eq :
      (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y) =
      (P.mapId' (𝟙 Y) rfl).hom.toNatTrans.app ((P.map f).toFunctor.obj y) := by
    simp [CategoryTheory.Pseudofunctor.mapId'_eq_mapId]
  have hR' :
      eqToHom (by
        change (P.map f).toFunctor.obj y = (P.map (f ≫ 𝟙 Y)).toFunctor.obj y
        rw [Category.comp_id]) ≫
      (P.mapComp f (𝟙 Y)).hom.toNatTrans.app y ≫
      (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y) = 𝟙 _ := by
    rw [← Category.assoc, hmc_eq, hmi_eq]
    exact hR
  have hL :
      (P.mapId Y).inv.toNatTrans.app ((P.map f).toFunctor.obj y) ≫
        (P.mapComp f (𝟙 Y)).inv.toNatTrans.app y ≫
        (P.mapComp f (𝟙 Y)).hom.toNatTrans.app y ≫
        (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y) = 𝟙 _ := by
    rw [← Category.assoc ((P.mapComp f (𝟙 Y)).inv.toNatTrans.app y),
      hmc_ih, Category.id_comp, hmi_ih]
  have hL' :
      ((P.mapId Y).inv.toNatTrans.app ((P.map f).toFunctor.obj y) ≫
        (P.mapComp f (𝟙 Y)).inv.toNatTrans.app y) ≫
      ((P.mapComp f (𝟙 Y)).hom.toNatTrans.app y ≫
        (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y)) = 𝟙 _ := by
    simpa only [Category.assoc] using hL
  have : IsIso ((P.mapComp f (𝟙 Y)).hom.toNatTrans.app y ≫
      (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y)) :=
    ⟨(P.mapId Y).inv.toNatTrans.app _ ≫ (P.mapComp f (𝟙 Y)).inv.toNatTrans.app _,
      by
        have hmc_hi := Cat.Hom.hom_inv_id_toNatTrans_app (P.mapComp f (𝟙 Y)) y
        have hmi_hi := Cat.Hom.hom_inv_id_toNatTrans_app (P.mapId Y) ((P.map f).toFunctor.obj y)
        rw [Category.assoc, ← Category.assoc ((P.mapId Y).hom.toNatTrans.app _),
          hmi_hi, Category.id_comp, hmc_hi],
      hL'⟩
  exact (cancel_mono ((P.mapComp f (𝟙 Y)).hom.toNatTrans.app y ≫
      (P.mapId Y).hom.toNatTrans.app ((P.map f).toFunctor.obj y))).mp
    (hL'.trans hR'.symm)

private lemma mapId_inv_comp_map_comp_mapComp_inv
    (Z : SchPseudofunctor.{u})
    {T U : Scheme.{u}} (b : T ⟶ U) (y : Z.obj ⟨op U⟩) {x : Z.obj ⟨op T⟩}
    (f : x ⟶ (Z.map b.op.toLoc).toFunctor.obj y) :
    (Z.mapId ⟨op T⟩).inv.toNatTrans.app x ≫
      (Z.map (𝟙 T).op.toLoc).toFunctor.map f ≫
      (Z.mapComp b.op.toLoc (𝟙 T).op.toLoc).inv.toNatTrans.app y =
    f ≫ eqToHom (by
      change (Z.map b.op.toLoc).toFunctor.obj y =
        (Z.map (b.op.toLoc ≫ (𝟙 T).op.toLoc)).toFunctor.obj y
      simp) := by
  have hnat : (Z.mapId ⟨op T⟩).inv.toNatTrans.app x ≫
        (Z.map (𝟙 T).op.toLoc).toFunctor.map f =
      f ≫ (Z.mapId ⟨op T⟩).inv.toNatTrans.app ((Z.map b.op.toLoc).toFunctor.obj y) :=
    ((Z.mapId ⟨op T⟩).inv.toNatTrans.naturality f).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Z.mapComp b.op.toLoc (𝟙 T).op.toLoc).inv.toNatTrans.app y) hnat).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (f ≫ ·) (mapId_inv_comp_mapComp_inv Z b.op.toLoc y)

private lemma strongTrans_naturality_comp_inv
    {B₀ : Type*} [Category B₀]
    {F G : CategoryTheory.Pseudofunctor (LocallyDiscrete B₀) Cat}
    (τ : F.StrongTrans G)
    {X Y Z : LocallyDiscrete B₀} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    (τ.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
      (G.map g).toFunctor.map ((τ.naturality f).hom.toNatTrans.app x) ≫
      (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x) =
    (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
      (τ.naturality (f ≫ g)).hom.toNatTrans.app x := by
  have hnc := congrArg (fun η => η.toNatTrans.app x) (τ.naturality_comp f g)
  have hstep :
      (τ.naturality (f ≫ g)).hom.toNatTrans.app x ≫
        (G.mapComp f g).hom.toNatTrans.app ((τ.app X).toFunctor.obj x) =
      (τ.app Z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (τ.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        (G.map g).toFunctor.map ((τ.naturality f).hom.toNatTrans.app x) := by
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      eqToHom_refl, Category.id_comp, Category.comp_id] using hnc
  have h1 := congrArg (fun k =>
      (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
        k ≫ (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x)) hstep
  have hF :
      (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
        (τ.app Z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) = 𝟙 _ := by
    rw [← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
    exact (τ.app Z).toFunctor.map_id _
  have hG :
      (G.mapComp f g).hom.toNatTrans.app ((τ.app X).toFunctor.obj x) ≫
        (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x) = 𝟙 _ :=
    Cat.Hom.hom_inv_id_toNatTrans_app (G.mapComp f g) _
  have hL :
      (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
        ((τ.naturality (f ≫ g)).hom.toNatTrans.app x ≫
          (G.mapComp f g).hom.toNatTrans.app ((τ.app X).toFunctor.obj x)) ≫
        (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x) =
      (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
        (τ.naturality (f ≫ g)).hom.toNatTrans.app x := by
    rw [Category.assoc ((τ.naturality (f ≫ g)).hom.toNatTrans.app x), hG]
    exact congrArg ((τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫ ·)
      (Category.comp_id _)
  have hR :
      (τ.app Z).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app x) ≫
        ((τ.app Z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (τ.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
          (G.map g).toFunctor.map ((τ.naturality f).hom.toNatTrans.app x)) ≫
        (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x) =
      (τ.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        (G.map g).toFunctor.map ((τ.naturality f).hom.toNatTrans.app x) ≫
        (G.mapComp f g).inv.toNatTrans.app ((τ.app X).toFunctor.obj x) := by
    simp only [Category.assoc]
    rw [← Category.assoc ((τ.app Z).toFunctor.map _), hF, Category.id_comp]
  exact (hR.symm.trans h1.symm).trans hL

private lemma zariskiRestriction_triangle_eq
    {Z : StackInGroupoids.{u}} (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      Z.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    {V₁ V₂ : U.Opens} (ι : V₁ ⟶ V₂) :
    let site := zariskiRestrictionSiteFunctor Z.toSchPseudofunctor U u hu
    let x_U := chartTestPoint U u
    let j₁ : (site.obj V₁).V.obj.Elements :=
      Functor.elementsMk (site.obj V₁).V.obj (op V₁.toScheme) (𝟙 V₁.toScheme)
    let j₂ : (site.obj V₂).V.obj.Elements :=
      Functor.elementsMk (site.obj V₂).V.obj (op V₂.toScheme) (𝟙 V₂.toScheme)
    let j₂' : (site.obj V₂).V.obj.Elements :=
      (NatTrans.mapElements (site.map ι).φ.hom).obj j₁
    let ι_sch : V₁.toScheme ⟶ V₂.toScheme := (U.restrictFunctor ⋙ Over.forget U).map ι
    let g : j₂ ⟶ j₂' :=
      ⟨ι_sch.op, by
        change ι_sch ≫ 𝟙 V₂.toScheme = 𝟙 V₁.toScheme ≫ ι_sch
        rw [Category.comp_id, Category.id_comp]⟩
    let φ : etaleElemToCoGroth (site.obj V₁) j₁ ⟶ etaleElemToCoGroth (site.obj V₂) j₂' :=
      etaleSiteHomToCoGroth (site.map ι) j₁
    let ψ : etaleElemToCoGroth (site.obj V₂) j₂' ⟶ etaleElemToCoGroth (site.obj V₂) j₂ :=
      etaleElemHomToCoGroth (site.obj V₂) g
    let a₁ : etaleElemToCoGroth (site.obj V₁) j₁ ⟶ x_U :=
      ⟨V₁.ι, (u.naturality V₁.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
    let a₂ : etaleElemToCoGroth (site.obj V₂) j₂ ⟶ x_U :=
      ⟨V₂.ι, (u.naturality V₂.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
    (φ ≫ ψ) ≫ a₂ = a₁ := by
  intro site x_U j₁ j₂ j₂' ι_sch g φ ψ a₁ a₂
  have hw : ι_sch ≫ V₂.ι = V₁.ι := Over.w (U.restrictFunctor.map ι)
  rw [Category.assoc]
  have hbase' : (φ ≫ ψ ≫ a₂).base = a₁.base := by
    change 𝟙 V₁.toScheme ≫ (ι_sch ≫ V₂.ι) = V₁.ι
    rw [Category.id_comp, hw]
  apply Pseudofunctor.CoGrothendieck.Hom.ext (φ ≫ ψ ≫ a₂) a₁ hbase'
  have hcomp_op : V₂.ι.op.toLoc ≫ ι_sch.op.toLoc = V₁.ι.op.toLoc := by
    change (ι_sch ≫ V₂.ι).op.toLoc = V₁.ι.op.toLoc
    rw [hw]
  have hψa : (ψ ≫ a₂).fiber =
      (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (by
          change ULift.up.{u + 1} (Discrete.mk ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι)) =
            ULift.up.{u + 1} (Discrete.mk (V₁.ι ≫ 𝟙 U))
          rw [Category.id_comp, hw, Category.comp_id])) ≫
        (u.naturality V₁.ι.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) ≫
        eqToHom (by
          have : (Z.toSchPseudofunctor.map V₁.ι.op.toLoc).toFunctor.obj x_U.fiber =
              (Z.toSchPseudofunctor.map (ψ ≫ a₂).base.op.toLoc).toFunctor.obj x_U.fiber := by
            change (Z.toSchPseudofunctor.map V₁.ι.op.toLoc).toFunctor.obj x_U.fiber =
              (Z.toSchPseudofunctor.map (ι_sch ≫ V₂.ι).op.toLoc).toFunctor.obj x_U.fiber
            rw [hw]
          exact this) := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber ψ a₂]
    have hinv := strongTrans_naturality_comp_inv u V₂.ι.op.toLoc ι_sch.op.toLoc
      (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
    have hnat_congr :
        (u.naturality (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).hom.toNatTrans.app
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (by rw [hcomp_op])) ≫
            (u.naturality V₁.ι.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) ≫
            eqToHom (by
              change (Z.toSchPseudofunctor.map V₁.ι.op.toLoc).toFunctor.obj x_U.fiber =
                (Z.toSchPseudofunctor.map (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj x_U.fiber
              rw [hcomp_op]) := by
      have aux : ∀ {g₁ g₂ : (⟨op U⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨op V₁.toScheme⟩}
          (hg : g₁ = g₂),
          (u.naturality g₁).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
            (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (by rw [hg])) ≫
              (u.naturality g₂).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) ≫
              eqToHom (by
                change (Z.toSchPseudofunctor.map g₂).toFunctor.obj x_U.fiber =
                  (Z.toSchPseudofunctor.map g₁).toFunctor.obj x_U.fiber
                rw [hg]) := by
        rintro _ _ rfl
        simp
      exact aux hcomp_op
    have hψ_fib :
        ψ.fiber =
          (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (by
            change ULift.up.{u + 1} (Discrete.mk ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι)) =
              ULift.up.{u + 1} (Discrete.mk (ι_sch ≫ (V₂.ι ≫ 𝟙 U)))
            rw [Category.id_comp, Category.comp_id])) ≫
          (u.naturality ι_sch.op.toLoc).hom.toNatTrans.app
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
                V₂.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))) := by
      have aux :
          ∀ {T₁ T₂ : Scheme.{u}} (k : T₁ ⟶ T₂) (x₁ : T₁ ⟶ V₂.toScheme) (x₂ : T₂ ⟶ V₂.toScheme)
            (hx : k ≫ x₂ = x₁),
            ((Pseudofunctor.CoGrothendieck.map
                (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map V₂.ι)) u)).map
              (Pseudofunctor.CoGrothendieck.Hom.mk
                (X := (⟨T₁, ULift.up.{u + 1} (Discrete.mk x₁)⟩ :
                  (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                    (yoneda.obj V₂.toScheme)).CoGrothendieck))
                (Y := (⟨T₂, ULift.up.{u + 1} (Discrete.mk x₂)⟩ :
                  (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                    (yoneda.obj V₂.toScheme)).CoGrothendieck))
                k (eqToHom (by
                  change ULift.up.{u + 1} (Discrete.mk x₁) =
                    ULift.up.{u + 1} (Discrete.mk (k ≫ x₂))
                  exact congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z)) hx.symm)))).fiber =
            (u.app ⟨op T₁⟩).toFunctor.map (eqToHom (by
                change ULift.up.{u + 1} (Discrete.mk (x₁ ≫ V₂.ι)) =
                  ULift.up.{u + 1} (Discrete.mk (k ≫ (x₂ ≫ V₂.ι)))
                rw [← Category.assoc, hx])) ≫
              (u.naturality k.op.toLoc).hom.toNatTrans.app
                (ULift.up.{u + 1} (Discrete.mk (x₂ ≫ V₂.ι))) := by
        intro T₁ T₂ k x₁ x₂ hx
        have h : ∀ {a b : ULift.{u + 1} (Discrete (T₁ ⟶ U))} (p q : a ⟶ b), p = q := by
          intro a b p q
          cases p with | mk p' => cases q with | mk q' => congr 1
        have hnat_app : ((Pseudofunctor.StrongTrans.vcomp
              (ofPresheafHom (yoneda.map V₂.ι)) u).naturality
              k.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk x₂)) =
            (u.app ⟨op T₁⟩).toFunctor.map
              (((ofPresheafHom (yoneda.map V₂.ι)).naturality
                k.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk x₂))) ≫
              (u.naturality k.op.toLoc).hom.toNatTrans.app
                (((ofPresheafHom (yoneda.map V₂.ι)).app ⟨op T₂⟩).toFunctor.obj
                  (ULift.up.{u + 1} (Discrete.mk x₂))) := by
          change (𝟙 _ ≫ (u.app ⟨op T₁⟩).toFunctor.map
              (((ofPresheafHom (yoneda.map V₂.ι)).naturality
                k.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk x₂))) ≫
              𝟙 _ ≫ (u.naturality k.op.toLoc).hom.toNatTrans.app
                (((ofPresheafHom (yoneda.map V₂.ι)).app ⟨op T₂⟩).toFunctor.obj
                  (ULift.up.{u + 1} (Discrete.mk x₂))) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        simp only [Pseudofunctor.CoGrothendieck.map_map_fiber]
        rw [hnat_app]
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (u.naturality k.op.toLoc).hom.toNatTrans.app
            (((ofPresheafHom (yoneda.map V₂.ι)).app ⟨op T₂⟩).toFunctor.obj
              (ULift.up.{u + 1} (Discrete.mk x₂))))
            ((Functor.map_comp (u.app ⟨op T₁⟩).toFunctor
              (((ofPresheafHom (yoneda.map V₂.ι)).app ⟨op T₁⟩).toFunctor.map (eqToHom (show ULift.up.{u + 1} (Discrete.mk x₁) =
                ULift.up.{u + 1} (Discrete.mk (k ≫ x₂))
                from congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z)) hx.symm)))
              (((ofPresheafHom (yoneda.map V₂.ι)).naturality
                k.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk x₂)))).symm.trans
              (congrArg _ (h _ (eqToHom (show ULift.up.{u + 1} (Discrete.mk (x₁ ≫ V₂.ι)) =
              ULift.up.{u + 1} (Discrete.mk (k ≫ (x₂ ≫ V₂.ι)))
              from by rw [← Category.assoc, hx]))))))
      exact aux ι_sch (𝟙 V₁.toScheme ≫ ι_sch) (𝟙 V₂.toScheme) (by rw [Category.comp_id, Category.id_comp])
    refine (congrArg (fun f => f ≫
        (Z.toSchPseudofunctor.map ψ.base.op.toLoc).toFunctor.map a₂.fiber ≫
          (Z.toSchPseudofunctor.mapComp a₂.base.op.toLoc ψ.base.op.toLoc).inv.toNatTrans.app
            x_U.fiber) hψ_fib).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hinv).trans ?_
    rw [hnat_congr]
    refine (Category.assoc _ _ _).symm.trans ?_
    have hmc := ((u.app ⟨op V₁.toScheme⟩).toFunctor.map_comp
      (eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id])))
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) ≫
        eqToHom (by rw [hcomp_op]))).symm
    have h : ∀ {a b : ULift.{u + 1} (Discrete (V₁.toScheme ⟶ U))} (p q : a ⟶ b), p = q := by
      intro a b p q
      cases p with | mk p' => cases q with | mk q' => congr 1
    have h1 : (((u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id]))) ≫ (u.app ⟨op V₁.toScheme⟩).toFunctor.map ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))))) ≫ (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
          (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
            V₁.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
          from by rw [hcomp_op]))) =
        (u.app ⟨op V₁.toScheme⟩).toFunctor.map (((eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id]))) ≫ ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))))) ≫ (eqToHom (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
          (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
            V₁.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
          from by rw [hcomp_op]))) :=
      (congrArg (· ≫ (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
          (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
            V₁.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
          from by rw [hcomp_op]))) (Functor.map_comp _ (eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id]))) ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))))).symm).trans
        (Functor.map_comp _ ((eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id]))) ≫ ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))))) (eqToHom (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
          (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
            V₁.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
          from by rw [hcomp_op]))).symm
    have h2 : (u.app ⟨op V₁.toScheme⟩).toFunctor.map (((eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = ι_sch ≫ (V₂.ι ≫ 𝟙 U)
          from by rw [Category.id_comp, Category.comp_id]))) ≫ ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).mapComp
          V₂.ι.op.toLoc ι_sch.op.toLoc).inv.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))))) ≫ (eqToHom (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
          (V₂.ι.op.toLoc ≫ ι_sch.op.toLoc)).toFunctor.obj
            (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map
            V₁.ι.op.toLoc).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (𝟙 U)))
          from by rw [hcomp_op]))) = (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up.{u + 1} (Discrete.mk z))
        (show ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι) = V₁.ι ≫ 𝟙 U
          from by rw [Category.id_comp, hw, Category.comp_id]))) :=
      congrArg _ (h _ _)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (u.naturality V₁.ι.op.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (𝟙 U))) ≫ (eqToHom (congrArg (fun f => (Z.toSchPseudofunctor.map f).toFunctor.obj x_U.fiber)
        hcomp_op.symm))) (h1.trans h2))).trans
      (congrArg _ (congrArg _ (rfl : (eqToHom (congrArg (fun f => (Z.toSchPseudofunctor.map f).toFunctor.obj x_U.fiber)
        hcomp_op.symm)) = (eqToHom (congrArg (fun f => (Z.toSchPseudofunctor.map f).toFunctor.obj x_U.fiber)
        (show V₁.ι.op.toLoc = (ψ ≫ a₂).base.op.toLoc from by
          change V₁.ι.op.toLoc = (ι_sch ≫ V₂.ι).op.toLoc
          rw [hw]))))))
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber φ (ψ ≫ a₂)]
  have hφ_fib : φ.fiber =
      (u.app ⟨op V₁.toScheme⟩).toFunctor.map (eqToHom (by
        change ULift.up.{u + 1} (Discrete.mk (𝟙 V₁.toScheme ≫ V₁.ι)) =
          ULift.up.{u + 1} (Discrete.mk ((𝟙 V₁.toScheme ≫ ι_sch) ≫ V₂.ι))
        rw [Category.id_comp, Category.id_comp, hw])) ≫
      (Z.toSchPseudofunctor.mapId ⟨op V₁.toScheme⟩).inv.toNatTrans.app _ := by
    change ((site.map ι).α (op V₁.toScheme) (𝟙 V₁.toScheme)).hom ≫
      (Z.toSchPseudofunctor.mapId ⟨op V₁.toScheme⟩).inv.toNatTrans.app _ = _
    congr 1
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (site.map ι).iso ⟨op V₁.toScheme⟩)).hom.app
        (ULift.up (Discrete.mk (𝟙 V₁.toScheme))) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  refine (congrArg (fun f => f ≫
      (Z.toSchPseudofunctor.map φ.base.op.toLoc).toFunctor.map (ψ ≫ a₂).fiber ≫
        (Z.toSchPseudofunctor.mapComp (ψ ≫ a₂).base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app
          x_U.fiber) hφ_fib).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have hstep := mapId_inv_comp_map_comp_mapComp_inv Z.toSchPseudofunctor (ψ ≫ a₂).base x_U.fiber
    (ψ ≫ a₂).fiber
  refine (congrArg (_ ≫ ·) hstep).trans ?_
  rw [hψa]
  have hL_eq : ∀ {C : Type _} [Category C] {A B D E F : C}
      (h1 : A = B) (h2 : B = A) (h3 : D = E) (h4 : E = F) (f : A ⟶ D),
      eqToHom h1 ≫ ((eqToHom h2 ≫ f ≫ eqToHom h3) ≫ eqToHom h4) = f ≫ eqToHom (h3.trans h4) := by
    intro C _ A B D E F h1 h2 h3 h4 f
    subst h1; subst h3; subst h4
    simp
  simp only [eqToHom_map]
  exact hL_eq _ _ _ _ a₁.fiber

/-- Evaluate a section of `(zariskiRestriction Z.X U u hu).obj (stackFiniteLocallyFree_toEtale FH)`
over an open `V : U.Opens` as a section of `(FH.pullback (chartTestPoint U u)).obj` over `V`. -/
def zariskiRestriction_eval_to_pullback
    {Z : StackInGroupoids.{u}} (FH : StackFiniteLocallyFreeModule Z)
    (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      Z.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (V : U.Opens)
    (m : ((zariskiRestriction Z.toSchPseudofunctor U u hu).obj
      (stackFiniteLocallyFree_toEtale FH)).val.obj (op V)) :
    ((FH.pullback (chartTestPoint U u)).obj).val.obj (op V) :=
  let x_U := chartTestPoint U u
  let site := zariskiRestrictionSiteFunctor Z.toSchPseudofunctor U u hu
  let secEquiv := Equiv.ofBijective
    (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V)))
    (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V)))
  let A := etaleSectionsFunctor FH.carrier (site.obj V)
  let e := Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
    (A ⋙ CategoryTheory.forget _) (Functor.Elements.isInitialYonedaObj V.toScheme)
  let pbEquiv := Equiv.ofBijective
    (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp))
    (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V ⊤ rfl)
  let j₀ : (site.obj V).V.obj.Elements :=
    Functor.elementsMk (site.obj V).V.obj (op V.toScheme) (𝟙 V.toScheme)
  let a : etaleElemToCoGroth (site.obj V) j₀ ⟶ x_U :=
    ⟨V.ι,
      (u.naturality V.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
  pbEquiv.symm ((FH.pullbackIso x_U).hom.app (op (Over.mk a)) (e (secEquiv.symm m)))

/-- Convert a compatible family of big-site sections `σ` of `FH.carrier` into a nowhere-vanishing
global section of `stackFiniteLocallyFree_toEtale FH`, given a local retraction at every point
of every étale scheme chart `u : h_U ⟶ Z.X`. -/
theorem isNowhereVanishing_of_globalSection_and_pullback_retraction
    {S : Scheme.{u}} (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (FH : StackFiniteLocallyFreeModule Z.X)
    (hlf : (stackFiniteLocallyFree_toEtale FH).IsLocallyFree)
    (σ : ∀ x : Z.X.toSchPseudofunctor.CoGrothendieck, FH.carrier.val.obj (op x))
    (hσ : ∀ {x' x : Z.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
      FH.carrier.val.map f.op (σ x) = σ x')
    (hloc : ∀ (U : Scheme.{u})
      (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
        Z.X.toSchPseudofunctor)
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
      let x_U := chartTestPoint U u
      ∃ (W : TopologicalSpace.OpenNhds p)
        (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj
          (FH.pullback x_U).obj ⟶
          𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules),
        ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE (FH.pullback x_U).obj
          W.val ⊤ (by simp)
          ((FH.pullback x_U).obj.presheaf.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op
            (((Scheme.Modules.pullbackId U).hom.app (FH.pullback x_U).obj).val.app (op ⊤)
              ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))))) =
          (1 : Γ((Scheme.Opens.toScheme (W.val : U.Opens)), ⊤))) :
    ∃ ξ : (stackFiniteLocallyFree_toEtale FH).sections,
      IsNowhereVanishing ⟨Z, hZ⟩ ⟨stackFiniteLocallyFree_toEtale FH, hlf⟩ ξ := by
  let secAt : ∀ W : (AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor)ᵒᵖ,
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor FH.carrier W.unop) := fun W =>
    ⟨fun j => σ (etaleElemToCoGroth W.unop j), fun {j j'} g => by
      exact hσ (etaleElemHomToCoGroth W.unop g)⟩
  let ξ : (stackFiniteLocallyFree_toEtale FH).sections :=
    ⟨fun W => stackFiniteLocallyFree_toEtaleSection FH W (secAt W), by
      intro W W' f
      change (stackFiniteLocallyFree_toEtale FH).val.map f
          (stackFiniteLocallyFree_toEtaleSection FH W (secAt W)) =
        stackFiniteLocallyFree_toEtaleSection FH W' (secAt W')
      rw [← stackFiniteLocallyFree_toEtaleSection_naturality FH f (secAt W)]
      congr 1
      apply Subtype.ext
      funext j
      exact hσ (etaleSiteHomToCoGroth f.unop j)⟩
  refine ⟨ξ, @IsNowhereVanishing.of_local_retraction _
    ⟨Z, hZ⟩ ⟨stackFiniteLocallyFree_toEtale FH, hlf⟩ ξ ?_⟩
  intro U u hu p
  let x_U := chartTestPoint U u
  let s_U : Γ((FH.pullback x_U).obj, ⊤) :=
    ((Scheme.Modules.pullbackId U).hom.app (FH.pullback x_U).obj).val.app (op ⊤)
      ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))
  obtain ⟨W, ρ_W, hρ_W⟩ := hloc U u hu p
  obtain ⟨ρ₀, hρ₀_nat, hρ₀_top⟩ := local_retraction_family_of_pullback W ρ_W s_U hρ_W
  refine ⟨W, fun V hV =>
    { toFun := fun m => ρ₀ V hV (zariskiRestriction_eval_to_pullback FH U u hu V m)
      map_add' := fun m₁ m₂ => by
        rw [← map_add]
        congr 1
        let site := zariskiRestrictionSiteFunctor Z.X.toSchPseudofunctor U u hu
        let secEquiv := Equiv.ofBijective
          (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V)))
          (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V)))
        let A := etaleSectionsFunctor FH.carrier (site.obj V)
        let e := Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
          (A ⋙ CategoryTheory.forget _) (Functor.Elements.isInitialYonedaObj V.toScheme)
        let pbEquiv := Equiv.ofBijective
          (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp))
          (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V ⊤ rfl)
        let j₀ : (site.obj V).V.obj.Elements :=
          Functor.elementsMk (site.obj V).V.obj (op V.toScheme) (𝟙 V.toScheme)
        let a : etaleElemToCoGroth (site.obj V) j₀ ⟶ x_U :=
          ⟨V.ι,
            (u.naturality V.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
        have hsec_add : secEquiv.symm (m₁ + m₂) = secEquiv.symm m₁ + secEquiv.symm m₂ := by
          apply secEquiv.injective
          refine (Equiv.apply_symm_apply secEquiv (m₁ + m₂)).trans ?_
          symm
          exact (stackFiniteLocallyFree_toEtaleSection_add FH (op (site.obj V)) _ _).trans
            (congrArg₂ (· + ·) (secEquiv.apply_symm_apply m₁) (secEquiv.apply_symm_apply m₂))
        apply pbEquiv.injective
        change pbEquiv (pbEquiv.symm _) =
          V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp)
            (pbEquiv.symm _ + pbEquiv.symm _)
        refine (Equiv.apply_symm_apply pbEquiv _).trans ?_
        symm
        refine (map_add (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp)) _ _).trans ?_
        refine (congrArg₂ (· + ·) (Equiv.apply_symm_apply pbEquiv _)
          (Equiv.apply_symm_apply pbEquiv _)).trans ?_
        change (FH.pullbackIso x_U).hom.app (op (Over.mk a)) (e (secEquiv.symm m₁)) +
            (FH.pullbackIso x_U).hom.app (op (Over.mk a)) (e (secEquiv.symm m₂)) =
          (FH.pullbackIso x_U).hom.app (op (Over.mk a)) (e (secEquiv.symm (m₁ + m₂)))
        have hadd := ((FH.pullbackIso x_U).hom.app (op (Over.mk a))).hom.map_add
          (e (secEquiv.symm m₁)) (e (secEquiv.symm m₂))
        rw [hsec_add]
        exact hadd.symm
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        rw [← map_smul]
        congr 1
        let site := zariskiRestrictionSiteFunctor Z.X.toSchPseudofunctor U u hu
        let secEquiv := Equiv.ofBijective
          (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V)))
          (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V)))
        let A := etaleSectionsFunctor FH.carrier (site.obj V)
        let e := Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
          (A ⋙ CategoryTheory.forget _) (Functor.Elements.isInitialYonedaObj V.toScheme)
        let pbEquiv := Equiv.ofBijective
          (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp))
          (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V ⊤ rfl)
        let j₀ : (site.obj V).V.obj.Elements :=
          Functor.elementsMk (site.obj V).V.obj (op V.toScheme) (𝟙 V.toScheme)
        let a : etaleElemToCoGroth (site.obj V) j₀ ⟶ x_U :=
          ⟨V.ι,
            (u.naturality V.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
        let rV : globalFunctions (site.obj V).V.obj :=
          (representedGlobalSectionsEvaluation V.toScheme).symm
            ((U.restrictFunctorΓ.inv.app (op V)) r)
        have hsec_smul : secEquiv.symm (r • m) = rV • secEquiv.symm m := by
          apply secEquiv.injective
          refine (Equiv.apply_symm_apply secEquiv (r • m)).trans ?_
          symm
          have hsmul := stackFiniteLocallyFree_toEtaleSection_smul FH (op (site.obj V)) rV
            (secEquiv.symm m)
          refine hsmul.trans ?_
          have hm : stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V))
              (secEquiv.symm m) = m := Equiv.apply_symm_apply secEquiv m
          rw [hm]
          rfl
        apply pbEquiv.injective
        let r' : Γ(U, V) := r
        change pbEquiv (pbEquiv.symm _) = pbEquiv (r' • pbEquiv.symm _)
        refine (Equiv.apply_symm_apply pbEquiv _).trans ?_
        symm
        have hpb_smul :
            pbEquiv (r' • pbEquiv.symm ((FH.pullbackIso x_U).hom.app (op (Over.mk a))
                (e (secEquiv.symm m)))) =
              (V.ι.appLE V ⊤ (by simp)) r' •
                pbEquiv (pbEquiv.symm ((FH.pullbackIso x_U).hom.app (op (Over.mk a))
                  (e (secEquiv.symm m)))) :=
          map_smulₛₗ (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp)) r' _
        refine hpb_smul.trans ?_
        have hinv : pbEquiv (pbEquiv.symm ((FH.pullbackIso x_U).hom.app (op (Over.mk a))
            (e (secEquiv.symm m)))) =
          (FH.pullbackIso x_U).hom.app (op (Over.mk a)) (e (secEquiv.symm m)) :=
          pbEquiv.apply_symm_apply _
        refine (congrArg (fun x : Γ((Scheme.Modules.pullback V.ι).obj (FH.pullback x_U).obj, ⊤) =>
          (V.ι.appLE V ⊤ (by simp)) r' • x) hinv).trans ?_
        have hsmul_hom := ((FH.pullbackIso x_U).hom.app (op (Over.mk a))).hom.map_smul
          ((V.ι.appLE V ⊤ (by simp)) r') (e (secEquiv.symm m))
        rw [hsec_smul]
        refine hsmul_hom.symm.trans ?_
        have hval : (U.restrictFunctorΓ.inv.app (op V)) r' =
            (V.ι.appLE V ⊤ (by simp)) r' := by
          have heq : U.restrictFunctorΓ.inv.app (op V) = V.ι.appLE V ⊤ (by simp) := by
            simp [Scheme.Hom.appLE, Scheme.restrictFunctorΓ_inv_app, Scheme.Opens.ι_app]
            refine Eq.trans ?_ (U.presheaf.map_comp _ _)
            exact congrArg U.presheaf.map (Subsingleton.elim _ _)
          exact ConcreteCategory.congr_hom heq r'
        have hrV_j₀ : (rV : globalFunctions (site.obj V).V.obj).1 j₀ =
            (U.restrictFunctorΓ.inv.app (op V)) r' := by
          change Scheme.Γ.map (𝟙 (op V.toScheme)) (U.restrictFunctorΓ.inv.app (op V) r') = _
          simp; rfl
        rw [← hval, ← hrV_j₀]
        rfl },
    ?_, ?_⟩
  · intro V₁ V₂ h₁ h₂ ι m
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hρ₀_nat h₁ h₂ ι (zariskiRestriction_eval_to_pullback FH U u hu V₂ m)]
    congr 1
    let site := zariskiRestrictionSiteFunctor Z.X.toSchPseudofunctor U u hu
    let secEquiv₁ := Equiv.ofBijective
      (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V₁)))
      (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V₁)))
    let secEquiv₂ := Equiv.ofBijective
      (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V₂)))
      (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V₂)))
    let pbEquiv₁ := Equiv.ofBijective
      (V₁.ι.pullbackSectionsLE (FH.pullback x_U).obj V₁ ⊤ (by simp))
      (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V₁ ⊤ rfl)
    let j₁ : (site.obj V₁).V.obj.Elements :=
      Functor.elementsMk (site.obj V₁).V.obj (op V₁.toScheme) (𝟙 V₁.toScheme)
    let j₂' : (site.obj V₂).V.obj.Elements :=
      (NatTrans.mapElements (site.map ι).φ.hom).obj j₁
    let φ : etaleElemToCoGroth (site.obj V₁) j₁ ⟶ etaleElemToCoGroth (site.obj V₂) j₂' :=
      etaleSiteHomToCoGroth (site.map ι) j₁
    have hsec_nat :
        secEquiv₁.symm (((zariskiRestriction Z.X.toSchPseudofunctor U u hu).obj
            (stackFiniteLocallyFree_toEtale FH)).val.map ι.op m) =
          etaleGlobalSectionsRestrict FH.carrier (site.map ι)
            (secEquiv₂.symm m) := by
      apply secEquiv₁.injective
      refine (Equiv.apply_symm_apply secEquiv₁ _).trans ?_
      have h := stackFiniteLocallyFree_toEtaleSection_naturality FH (site.map ι).op
        (secEquiv₂.symm m)
      change (stackFiniteLocallyFree_toEtale FH).val.map (site.map ι).op m =
        stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V₁))
          (etaleGlobalSectionsRestrict FH.carrier (site.map ι) (secEquiv₂.symm m))
      have hm : stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V₂)) (secEquiv₂.symm m) = m :=
        Equiv.apply_symm_apply secEquiv₂ m
      exact (congrArg ((stackFiniteLocallyFree_toEtale FH).val.map (site.map ι).op) hm.symm).trans
        h.symm
    let j₂ : (site.obj V₂).V.obj.Elements :=
      Functor.elementsMk (site.obj V₂).V.obj (op V₂.toScheme) (𝟙 V₂.toScheme)
    let ι_sch : V₁.toScheme ⟶ V₂.toScheme := (U.restrictFunctor ⋙ Over.forget U).map ι
    let g : j₂ ⟶ j₂' :=
      ⟨ι_sch.op, by
        change ι_sch ≫ 𝟙 V₂.toScheme = 𝟙 V₁.toScheme ≫ ι_sch
        rw [Category.comp_id, Category.id_comp]⟩
    let ψ : etaleElemToCoGroth (site.obj V₂) j₂' ⟶ etaleElemToCoGroth (site.obj V₂) j₂ :=
      etaleElemHomToCoGroth (site.obj V₂) g
    let θ : etaleElemToCoGroth (site.obj V₁) j₁ ⟶ etaleElemToCoGroth (site.obj V₂) j₂ := φ ≫ ψ
    let a₁ : etaleElemToCoGroth (site.obj V₁) j₁ ⟶ x_U :=
      ⟨V₁.ι, (u.naturality V₁.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
    let a₂ : etaleElemToCoGroth (site.obj V₂) j₂ ⟶ x_U :=
      ⟨V₂.ι, (u.naturality V₂.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
    have hθ : θ ≫ a₂ = a₁ :=
      zariskiRestriction_triangle_eq U u hu ι
    have hsec_eq :
        (Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
          (etaleSectionsFunctor FH.carrier (site.obj V₁) ⋙ CategoryTheory.forget _)
          (Functor.Elements.isInitialYonedaObj V₁.toScheme))
          (secEquiv₁.symm (((zariskiRestriction Z.X.toSchPseudofunctor U u hu).obj
            (stackFiniteLocallyFree_toEtale FH)).val.map ι.op m)) =
        FH.carrier.val.map θ.op
          ((Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
            (etaleSectionsFunctor FH.carrier (site.obj V₂) ⋙ CategoryTheory.forget _)
            (Functor.Elements.isInitialYonedaObj V₂.toScheme))
            (secEquiv₂.symm m)) := by
      refine (congrArg _ hsec_nat).trans ?_
      change FH.carrier.val.map φ.op ((secEquiv₂.symm m).val j₂') =
        FH.carrier.val.map (φ ≫ ψ).op ((secEquiv₂.symm m).val j₂)
      have hcompat : (secEquiv₂.symm m).val j₂' =
          FH.carrier.val.map ψ.op ((secEquiv₂.symm m).val j₂) :=
        ((secEquiv₂.symm m).property g).symm
      rw [hcompat]
      exact (FH.carrier.val.map_comp_apply ψ.op φ.op ((secEquiv₂.symm m).val j₂)).symm
    apply pbEquiv₁.injective
    change pbEquiv₁ (pbEquiv₁.symm _) =
      V₁.ι.pullbackSectionsLE (FH.pullback x_U).obj V₁ ⊤ (by simp)
        ((FH.pullback x_U).obj.presheaf.map ι.op
          (zariskiRestriction_eval_to_pullback FH U u hu V₂ m))
    refine (Equiv.apply_symm_apply pbEquiv₁ _).trans ?_
    refine (congrArg ((FH.pullbackIso x_U).hom.app (op (Over.mk a₁))) hsec_eq).trans ?_
    let s₂ := (Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
      (etaleSectionsFunctor FH.carrier (site.obj V₂) ⋙ CategoryTheory.forget _)
      (Functor.Elements.isInitialYonedaObj V₂.toScheme)) (secEquiv₂.symm m)
    have hnat :
        (FH.pullbackIso x_U).hom.app (op (Over.mk a₁)) (FH.carrier.val.map θ.op s₂) =
        (FH.pullback x_U).obj.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
              (X := x_U)).map
            (Over.homMk θ hθ : Over.mk a₁ ⟶ Over.mk a₂)).op
          ((FH.pullbackIso x_U).hom.app (op (Over.mk a₂)) s₂) :=
      ConcreteCategory.congr_hom
        ((FH.pullbackIso x_U).hom.naturality (Over.homMk θ hθ : Over.mk a₁ ⟶ Over.mk a₂).op) s₂
    have hbig := Scheme.Modules.bigPresheaf_map_apply (FH.pullback x_U).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
          (X := x_U)).map
        (Over.homMk θ hθ : Over.mk a₁ ⟶ Over.mk a₂))
      ((FH.pullbackIso x_U).hom.app (op (Over.mk a₂)) s₂)
    have hsr := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
      (FH.pullback x_U).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
          (X := x_U)).map
        (Over.homMk θ hθ : Over.mk a₁ ⟶ Over.mk a₂))
      ((FH.pullbackIso x_U).hom.app (op (Over.mk a₂)) s₂)
    refine (hnat.trans (hbig.trans hsr)).trans ?_
    have hw : ι_sch ≫ V₂.ι = V₁.ι := Over.w (U.restrictFunctor.map ι)
    let pbEquiv₂ := Equiv.ofBijective
      (V₂.ι.pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ (by simp))
      (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V₂ ⊤ rfl)
    have hs₂_eq : (FH.pullbackIso x_U).hom.app (op (Over.mk a₂)) s₂ =
        V₂.ι.pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ (by simp)
          (zariskiRestriction_eval_to_pullback FH U u hu V₂ m) :=
      (pbEquiv₂.apply_symm_apply _).symm
    rw [hs₂_eq]
    have hbig_apply :
        Scheme.Modules.bigSectionsRestrictLE (FH.pullback x_U).obj ι_sch hw ⊤ ⊤ (by simp)
          (V₂.ι.pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ (by simp)
            (zariskiRestriction_eval_to_pullback FH U u hu V₂ m)) =
        ((Scheme.Modules.pullbackComp ι_sch V₂.ι).hom.app (FH.pullback x_U).obj ≫
            (Scheme.Modules.pullbackCongr hw).hom.app (FH.pullback x_U).obj).app ⊤
          (ι_sch.pullbackSectionsLE ((Scheme.Modules.pullback V₂.ι).obj (FH.pullback x_U).obj)
            ⊤ ⊤ (by simp)
            (V₂.ι.pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ (by simp)
              (zariskiRestriction_eval_to_pullback FH U u hu V₂ m))) :=
      Scheme.Modules.bigSectionsRestrictLE_apply _ _ _ _ _ _ _
    refine hbig_apply.trans ?_
    have hmap_pb :
        V₁.ι.pullbackSectionsLE (FH.pullback x_U).obj V₁ ⊤ (by simp)
          ((FH.pullback x_U).obj.presheaf.map ι.op
            (zariskiRestriction_eval_to_pullback FH U u hu V₂ m)) =
        V₁.ι.pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ (by simp [← hw])
          (zariskiRestriction_eval_to_pullback FH U u hu V₂ m) :=
      Scheme.Hom.pullbackSectionsLE_map V₁.ι (FH.pullback x_U).obj V₂ ⊤
        (by simp [← hw]) ι (by simp) _
    rw [hmap_pb]
    have hcomp_pb := Scheme.Hom.pullbackSectionsLE_comp V₂.ι (FH.pullback x_U).obj V₂
      ι_sch ⊤ (by simp) (W := ⊤) (by simp)
      (zariskiRestriction_eval_to_pullback FH U u hu V₂ m)
    rw [← hcomp_pb]
    have hle_pre : (⊤ : V₁.toScheme.Opens) ≤ (ι_sch ≫ V₂.ι) ⁻¹ᵁ V₂ := by
      rw [hw]
      intro x _
      exact ι.le x.property
    have hinv_comp := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app ⊤)
        ((Scheme.Modules.pullbackComp ι_sch V₂.ι).inv_hom_id_app (FH.pullback x_U).obj))
      ((ι_sch ≫ V₂.ι).pullbackSectionsLE (FH.pullback x_U).obj V₂ ⊤ hle_pre
        (zariskiRestriction_eval_to_pullback FH U u hu V₂ m))
    have hcongr_pb := Scheme.Hom.pullbackSectionsLE_congr (ι_sch ≫ V₂.ι)
      (FH.pullback x_U).obj V₂ ⊤ hle_pre hw
      (zariskiRestriction_eval_to_pullback FH U u hu V₂ m)
    exact (congrArg (((Scheme.Modules.pullbackCongr hw).hom.app (FH.pullback x_U).obj).app ⊤)
      hinv_comp).trans hcongr_pb
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hρ₀_top]
    congr 1
    let site := zariskiRestrictionSiteFunctor Z.X.toSchPseudofunctor U u hu
    let V : U.Opens := W.val
    let secEquiv := Equiv.ofBijective
      (stackFiniteLocallyFree_toEtaleSection FH (op (site.obj V)))
      (stackFiniteLocallyFree_toEtaleSection_bijective FH (op (site.obj V)))
    let pbEquiv := Equiv.ofBijective
      (V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp))
      (Scheme.Modules.bijective_pullbackSectionsLE_ι (FH.pullback x_U).obj V ⊤ rfl)
    let j₀ : (site.obj V).V.obj.Elements :=
      Functor.elementsMk (site.obj V).V.obj (op V.toScheme) (𝟙 V.toScheme)
    let a : etaleElemToCoGroth (site.obj V) j₀ ⟶ x_U :=
      ⟨V.ι,
        (u.naturality V.ι.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))⟩
    apply pbEquiv.injective
    change pbEquiv (pbEquiv.symm _) =
      V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp)
        ((FH.pullback x_U).obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s_U)
    refine (Equiv.apply_symm_apply pbEquiv _).trans ?_
    have hξ_res :
        ((zariskiRestriction Z.X.toSchPseudofunctor U u hu).obj
          (stackFiniteLocallyFree_toEtale FH)).val.map (homOfLE le_top : V ⟶ ⊤).op
            (ξ.val (site.op.obj (op ⊤))) =
          ξ.val (op (site.obj V)) :=
      ξ.property (site.map (homOfLE le_top : V ⟶ ⊤)).op
    have hsec_W :
        (Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
          (etaleSectionsFunctor FH.carrier (site.obj V) ⋙ CategoryTheory.forget _)
          (Functor.Elements.isInitialYonedaObj V.toScheme))
          (secEquiv.symm (ξ.val (op (site.obj V)))) =
        σ (etaleElemToCoGroth (site.obj V) j₀) := by
      have hξ_eq : secEquiv.symm (ξ.val (op (site.obj V))) = secAt (op (site.obj V)) :=
        secEquiv.injective (Equiv.apply_symm_apply secEquiv (ξ.val (op (site.obj V))))
      rw [hξ_eq]
      rfl
    have hmap_pb :
        V.ι.pullbackSectionsLE (FH.pullback x_U).obj V ⊤ (by simp)
          ((FH.pullback x_U).obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s_U) =
        V.ι.pullbackSectionsLE (FH.pullback x_U).obj ⊤ ⊤ V.ι.preimage_top.ge s_U :=
      Scheme.Hom.pullbackSectionsLE_map V.ι (FH.pullback x_U).obj ⊤ ⊤ V.ι.preimage_top.ge
        (homOfLE le_top : V ⟶ ⊤) (by simp) s_U
    refine (congrArg (fun m => (FH.pullbackIso x_U).hom.app (op (Over.mk a))
      ((Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
        (etaleSectionsFunctor FH.carrier (site.obj V) ⋙ CategoryTheory.forget _)
        (Functor.Elements.isInitialYonedaObj V.toScheme)) (secEquiv.symm m))) hξ_res).trans ?_
    rw [hsec_W, ← hσ a, hmap_pb]
    have hnat :
        (FH.pullbackIso x_U).hom.app (op (Over.mk a)) (FH.carrier.val.map a.op (σ x_U)) =
        (FH.pullback x_U).obj.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
              (X := x_U)).map
            (Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 x_U))).op
          ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U)) :=
      ConcreteCategory.congr_hom
        ((FH.pullbackIso x_U).hom.naturality
          (Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 x_U)).op)
        (σ x_U)
    have hbig := Scheme.Modules.bigPresheaf_map_apply (FH.pullback x_U).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
          (X := x_U)).map
        (Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 x_U)))
      ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))
    have hsr := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
      (FH.pullback x_U).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor)
          (X := x_U)).map
        (Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 x_U)))
      ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))
    exact hnat.trans (hbig.trans (hsr.trans
      (bigSectionsRestrictLE_id_eq V.ι (FH.pullback x_U).obj
        ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U)))))

end HodgeAtoms.Stack
