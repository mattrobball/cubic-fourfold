module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_core
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_pieces
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_rho
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

/-- A cartesian lift along an isomorphism of base schemes is an isomorphism in `F.CoGrothendieck`. -/
private theorem isIso_cartesianLift_of_iso {F : SchPseudofunctor.{0}}
    {U V : Scheme.{0}} (e : U ≅ V) (x : F.obj ⟨op U⟩) :
    IsIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := F) x e.inv) := by
  let y : F.obj ⟨op V⟩ := (F.map e.inv.op.toLoc).toFunctor.obj x
  let m : (⟨V, y⟩ : F.CoGrothendieck) ⟶ ⟨U, x⟩ :=
    Pseudofunctor.CoGrothendieck.cartesianLift (F := F) x e.inv
  have hSC := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift (F := F) x e.inv
  have hLiftId : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (e.hom ≫ e.inv)
      (𝟙 (⟨U, x⟩ : F.CoGrothendieck)) := by
    rw [e.hom_inv_id]
    exact CategoryTheory.IsHomLift.id rfl
  obtain ⟨mInv, ⟨hLiftInv, hInvComp⟩, _⟩ :=
    @CategoryTheory.Functor.IsStronglyCartesian.universal_property' _ _ _ _
      (Pseudofunctor.CoGrothendieck.forget F) V U ⟨V, y⟩ ⟨U, x⟩ e.inv m hSC ⟨U, x⟩ e.hom
      (𝟙 (⟨U, x⟩ : F.CoGrothendieck)) hLiftId
  have hCompInv : m ≫ mInv = 𝟙 (⟨V, y⟩ : F.CoGrothendieck) := by
    have hLiftM : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 V ≫ e.inv) m := by
      rw [Category.id_comp]; exact inferInstance
    have huniq := (@CategoryTheory.Functor.IsStronglyCartesian.universal_property' _ _ _ _
        (Pseudofunctor.CoGrothendieck.forget F) V U ⟨V, y⟩ ⟨U, x⟩ e.inv m hSC ⟨V, y⟩ (𝟙 V)
        m hLiftM).choose_spec.2
    have h1 : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 V) (m ≫ mInv) := by
      have : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift e.hom mInv := hLiftInv
      have hc := CategoryTheory.IsHomLift.comp
        (p := Pseudofunctor.CoGrothendieck.forget F) e.inv e.hom m mInv
      rwa [e.inv_hom_id] at hc
    have h1w : (m ≫ mInv) ≫ m = m := by
      rw [Category.assoc, hInvComp, Category.comp_id]
    have h2 : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 V) (𝟙 (⟨V, y⟩ : F.CoGrothendieck)) :=
      CategoryTheory.IsHomLift.id rfl
    exact (huniq (m ≫ mInv) ⟨h1, h1w⟩).trans
      (huniq (𝟙 (⟨V, y⟩ : F.CoGrothendieck)) ⟨h2, Category.id_comp _⟩).symm
  exact ⟨mInv, hCompInv, hInvComp⟩

/-- An isomorphism in `F.CoGrothendieck` whose forward base map is `𝟙 V₀` comes from a unique
isomorphism in the fibre `F.obj ⟨op V₀⟩` via `ι F V₀`. -/
private theorem exists_fiberIso_of_coGrothIso {F : SchPseudofunctor.{0}} {V₀ : Scheme.{0}}
    {u₁ u₂ : F.obj ⟨op V₀⟩} (iQ : (⟨V₀, u₁⟩ : F.CoGrothendieck) ≅ ⟨V₀, u₂⟩)
    (hiQ_base : iQ.hom.base = 𝟙 V₀) :
    ∃ e : u₁ ≅ u₂, (Pseudofunctor.CoGrothendieck.ι F V₀).map e.hom = iQ.hom := by
  have hiQ_inv_base : iQ.inv.base = 𝟙 V₀ := by
    have h1 : iQ.inv.base ≫ iQ.hom.base = 𝟙 V₀ :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base iQ.inv_hom_id
    rw [hiQ_base, Category.comp_id] at h1
    exact h1
  have hmap : ∀ {v₁ v₂ : F.obj ⟨op V₀⟩} (c : (⟨V₀, v₁⟩ : F.CoGrothendieck) ⟶ ⟨V₀, v₂⟩)
      (hc : c.base = 𝟙 V₀),
      ∃ α : v₁ ⟶ v₂, (Pseudofunctor.CoGrothendieck.ι F V₀).map α = c := by
    intro v₁ v₂ c hc
    have heq : (F.map c.base.op.toLoc).toFunctor.obj v₂ = (F.map (𝟙 ⟨op V₀⟩)).toFunctor.obj v₂ :=
      congrArg (fun g : V₀ ⟶ V₀ => (F.map g.op.toLoc).toFunctor.obj v₂) hc
    let α : v₁ ⟶ v₂ := c.fiber ≫ eqToHom heq ≫ (F.mapId ⟨op V₀⟩).hom.toNatTrans.app v₂
    refine ⟨α, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext
    · have hinv : ((F.mapId ⟨op V₀⟩).hom.toNatTrans.app v₂ ≫
          (F.mapId ⟨op V₀⟩).inv.toNatTrans.app v₂) = 𝟙 _ :=
        congrArg (fun τ => τ.toNatTrans.app v₂) (F.mapId ⟨op V₀⟩).hom_inv_id
      exact (Category.assoc _ _ _).trans
        ((congrArg (c.fiber ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (eqToHom heq ≫ ·) hinv).trans (Category.comp_id _)))))
    · exact hc.symm
  have hιFaith : ∀ {v₁ v₂ : F.obj ⟨op V₀⟩} (k₁ k₂ : v₁ ⟶ v₂),
      (Pseudofunctor.CoGrothendieck.ι F V₀).map k₁ =
        (Pseudofunctor.CoGrothendieck.ι F V₀).map k₂ → k₁ = k₂ := by
    intro v₁ v₂ k₁ k₂ hk
    have hf : k₁ ≫ (F.mapId ⟨op V₀⟩).inv.toNatTrans.app v₂ =
        k₂ ≫ (F.mapId ⟨op V₀⟩).inv.toNatTrans.app v₂ :=
      eq_of_heq (congr_arg_heq Pseudofunctor.CoGrothendieck.Hom.fiber hk)
    exact (cancel_mono ((F.mapId ⟨op V₀⟩).inv.toNatTrans.app v₂)).mp hf
  obtain ⟨hom, hhom⟩ := hmap iQ.hom hiQ_base
  obtain ⟨inv, hinv⟩ := hmap iQ.inv hiQ_inv_base
  refine ⟨{
    hom := hom
    inv := inv
    hom_inv_id := hιFaith _ _
      ((CategoryTheory.Functor.map_comp (Pseudofunctor.CoGrothendieck.ι F V₀) hom inv).trans
        ((congrArg₂ (· ≫ ·) hhom hinv).trans
          (iQ.hom_inv_id.trans
            (CategoryTheory.Functor.map_id (Pseudofunctor.CoGrothendieck.ι F V₀) u₁).symm)))
    inv_hom_id := hιFaith _ _
      ((CategoryTheory.Functor.map_comp (Pseudofunctor.CoGrothendieck.ι F V₀) inv hom).trans
        ((congrArg₂ (· ≫ ·) hinv hhom).trans
          (iQ.inv_hom_id.trans
            (CategoryTheory.Functor.map_id (Pseudofunctor.CoGrothendieck.ι F V₀) u₂).symm)))
  }, hhom⟩

/-- Base scheme map of `(sliceExtensionTotalComparison H).obj z` equals `z.base`. -/
private theorem sliceExtensionTotalComparison_obj_base_left {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (z : (sliceExtension H).CoGrothendieck) :
    ((sliceExtensionTotalComparison H).obj z).base.left = z.base :=
  z.fiber.2

/-- Base scheme map of `(sliceExtensionTotalComparison H).map ((map cl).map toId) ≫ eClass`
when `eClass` lifts `𝟙 t.base.left` along `totalProj H`. -/
private theorem comp_eClass_base_left {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {F : SchPseudofunctor.{0}} (cl : F ⟶ sliceExtension H)
    {V₀ : Scheme.{0}} {u : F.obj ⟨op V₀⟩}
    {t : H.CoGrothendieck} {v : F.obj ⟨op t.base.left⟩}
    (toId : (⟨V₀, u⟩ : F.CoGrothendieck) ⟶ ⟨t.base.left, v⟩)
    (eClass : (sliceExtensionTotalComparison H).obj ((map cl).obj ⟨t.base.left, v⟩) ⟶ t)
    (heClass : (totalProj H).IsHomLift (𝟙 t.base.left) eClass) :
    ((sliceExtensionTotalComparison H).map ((map cl).map toId) ≫ eClass).base.left =
      eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨V₀, u⟩)) ≫ toId.base := by
  let Sig := sliceExtensionTotalComparison H
  let f₁ := (map cl).map toId
  have hbl1 := sliceExtensionTotalComparison_map_base_left H f₁
  have hmid : ∀ {A B C D : Scheme.{0}} (h1 : A = B) (h2 : C = D) {g : B ⟶ C} {f : A ⟶ D},
      eqToHom h1 ≫ g ≫ eqToHom h2 = f → g = eqToHom h1.symm ≫ f ≫ eqToHom h2.symm := by
    rintro _ _ _ _ rfl rfl g f h
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
  have hA : (Sig.map f₁).base.left =
      eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨V₀, u⟩)) ≫ toId.base ≫
        eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨t.base.left, v⟩)).symm :=
    hmid _ _ hbl1
  have : (totalProj H).IsHomLift (𝟙 t.base.left) eClass := heClass
  have hfac : 𝟙 t.base.left =
      eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨t.base.left, v⟩)).symm ≫
        eClass.base.left ≫ eqToHom (rfl : t.base.left = t.base.left) :=
    CategoryTheory.IsHomLift.fac (p := totalProj H) (𝟙 t.base.left) eClass
  have hB : eClass.base.left =
      eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨t.base.left, v⟩)) := by
    have h2 := hmid _ _ hfac.symm
    exact h2.trans
      ((congrArg (eqToHom _ ≫ ·)
        ((Category.id_comp _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))
  have hcomp : ((Sig.map f₁) ≫ eClass).base.left = (Sig.map f₁).base.left ≫ eClass.base.left := rfl
  exact hcomp.trans
    ((congrArg₂ (· ≫ ·) hA hB).trans
      ((Category.assoc _ _ _).trans
        (congrArg (eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map cl).obj ⟨V₀, u⟩)) ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (toId.base ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
              (Category.comp_id _))))))

/-- Lift a base morphism `gOver : B_P ⟶ YOver` and equivariant torsor morphism `ub : P ⟶ U`
through an associated-bundle pullback square `hAssPb` to a `G`-equivariant morphism `fb : P ⟶ X`. -/
private theorem exists_associated_lift_modHom {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    {U X B YOver P B_P : Over S₀}
    [ModObj G.X U] [ModObj G.X X] [ModObj G.X P]
    (π_U : U ⟶ B) (π_P : P ⟶ B_P) [hTors : IsFppfGTorsor (G := G.X) π_P]
    (YtoB : YOver ⟶ B) (cover : U ⊗ X ⟶ YOver)
    (hAssPb : IsPullback cover (fst U X) YtoB π_U)
    (hAssInv :
      lift (G.X ◁ fst U X ≫ γ[G.X, U]) (G.X ◁ snd U X ≫ γ[G.X, X]) ≫ cover =
        snd G.X (U ⊗ X) ≫ cover)
    (ub : P ⟶ U) [IsModHom G.X ub]
    (gOver : B_P ⟶ YOver)
    (hcomm : (π_P ≫ gOver) ≫ YtoB = ub ≫ π_U) :
    ∃ (fb : P ⟶ X), IsModHom G.X fb ∧ lift ub fb ≫ cover = π_P ≫ gOver := by
  let hb : P ⟶ U ⊗ X := hAssPb.lift (π_P ≫ gOver) ub hcomm
  have hhb_cov : hb ≫ cover = π_P ≫ gOver := hAssPb.lift_fst _ _ _
  have hhb_fst : hb ≫ fst U X = ub := hAssPb.lift_snd _ _ _
  let fb : P ⟶ X := hb ≫ snd U X
  have hhb_eq : lift ub fb = hb := by
    apply hom_ext
    · rw [lift_fst, hhb_fst]
    · rw [lift_snd]
  have hhb_diag : γ[G.X, P] ≫ hb =
      lift (fst G.X P) (snd G.X P ≫ hb) ≫
        lift (G.X ◁ fst U X ≫ γ[G.X, U]) (G.X ◁ snd U X ≫ γ[G.X, X]) := by
    apply hAssPb.hom_ext
    · rw [Category.assoc, hhb_cov, ← Category.assoc, hTors.actOver,
        Category.assoc, Category.assoc, hAssInv, lift_snd_assoc, Category.assoc, hhb_cov]
    · have hwU : lift (fst G.X P) ((snd G.X P ≫ hb) ≫ fst U X) = G.X ◁ ub := by
        rw [Category.assoc, hhb_fst]
        apply hom_ext <;> simp
      rw [Category.assoc, hhb_fst, IsModHom.smul_hom (A := G.X) (f := ub),
        Category.assoc, lift_fst, ← Category.assoc, lift_whiskerLeft, hwU]
      rfl
  have hfb_mod : IsModHom G.X fb := by
    refine ⟨?_⟩
    dsimp only [fb]
    have hw : lift (fst G.X P) ((snd G.X P ≫ hb) ≫ snd U X) = G.X ◁ (hb ≫ snd U X) := by
      rw [Category.assoc]
      apply hom_ext <;> simp
    rw [← Category.assoc, hhb_diag, Category.assoc, lift_snd, ← Category.assoc,
      lift_whiskerLeft, hw]
    rfl
  exact ⟨fb, hfb_mod, by rw [hhb_eq, hhb_cov]⟩

/-- Equality of morphisms out of `B_P` after pulling back along a flat surjective morphism
`π_P : P ⟶ B_P` when both lift to the same composite through `cover`. -/
private theorem descend_eq_of_lift_eq {S₀ : Scheme.{0}}
    {U X YOver P P' B_P B_P' : Over S₀}
    (π_P : P ⟶ B_P) (hFlat : Flat π_P.left) (hSurj : Surjective π_P.left)
    (π_P' : P' ⟶ B_P')
    (cover : U ⊗ X ⟶ YOver)
    (iP : P ⟶ P') (iB : B_P ⟶ B_P') (hiw : iP ≫ π_P' = π_P ≫ iB)
    (ub : P' ⟶ U) (fb : P' ⟶ X) (gOver : B_P' ⟶ YOver)
    (hlift' : lift ub fb ≫ cover = π_P' ≫ gOver)
    (φ : B_P ⟶ YOver)
    (hφ : π_P ≫ φ = lift (iP ≫ ub) (iP ≫ fb) ≫ cover) :
    φ = iB ≫ gOver := by
  have : Flat π_P.left := hFlat
  have : Surjective π_P.left := hSurj
  have : Epi π_P.left := Flat.epi_of_flat_of_surjective π_P.left
  apply Over.OverMorphism.ext
  apply (cancel_epi π_P.left).mp
  change (π_P ≫ φ).left = (π_P ≫ iB ≫ gOver).left
  congr 1
  rw [hφ, ← comp_lift, Category.assoc, hlift', ← Category.assoc, hiw, Category.assoc]

/-- Abstract descent step for essential surjectivity: given an arbitrary torsor object `t` with a
morphism `m : t ⟶ rObj` intertwining `ρx` with `ρb` and `fx` with `fb`, any morphism `φ` satisfying
the associated-bundle descent equation recovers `g` after composing with `χInv`. -/
private theorem essSurj_hy_eq_gen {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    {X YOver : Over S₀}
    (rObj t tB : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (cover : tB.fiber.E ⊗ X ⟶ YOver)
    (m : t ⟶ rObj) (ρb : rObj ⟶ tB) (ρx : t ⟶ tB) (hρ : ρx = m ≫ ρb)
    (fb : rObj.fiber.E ⟶ X) (gOver : rObj.base ⟶ YOver)
    (hlift_fb : lift ((torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X).map ρb) fb ≫ cover =
      rObj.fiber.π ≫ gOver)
    (fx : t.fiber.E ⟶ X)
    (hfx : fx = (torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X).map m ≫ fb)
    (φ : t.base ⟶ YOver)
    (hφ : t.fiber.π ≫ φ =
      lift ((torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X).map ρx) fx ≫ cover)
    (V₀ : Scheme.{0}) (haObj_base : rObj.base.left = V₀)
    (χInv : V₀ ⟶ t.base.left) (χHom : t.base.left ⟶ V₀)
    (hinvχ : χInv ≫ χHom = 𝟙 V₀)
    (hm_base : m.base.left = χHom ≫ eqToHom haObj_base.symm)
    (g g_yr : V₀ ⟶ YOver.left)
    (hgOver : gOver.left = eqToHom haObj_base ≫ g)
    (hobj : g_yr = χInv ≫ φ.left) :
    g_yr = g := by
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
  have hEρ : E.map ρx = E.map m ≫ E.map ρb :=
    (congrArg E.map hρ).trans (CategoryTheory.Functor.map_comp E m ρb)
  have hφ' : t.fiber.π ≫ φ = lift (E.map m ≫ E.map ρb) (E.map m ≫ fb) ≫ cover :=
    hφ.trans (congrArg (· ≫ cover) (congrArg₂ lift hEρ hfx))
  have hφ_eq : φ = m.base ≫ gOver :=
    descend_eq_of_lift_eq t.fiber.π t.fiber.isTorsor.isFlat t.fiber.isTorsor.isSurjective
      rObj.fiber.π cover (E.map m) m.base (torsorTotalSpaceCartesianSquare G m).w
      (E.map ρb) fb gOver hlift_fb φ hφ'
  have heq_cancel : eqToHom haObj_base.symm ≫ eqToHom haObj_base ≫ g = g :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
        (Category.id_comp _))
  exact hobj.trans
    ((congrArg (χInv ≫ ·)
      ((congrArg Over.Hom.left hφ_eq).trans
        ((Over.comp_left _ _).trans
          (congrArg₂ (· ≫ ·) hm_base hgOver)))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom haObj_base.symm ≫ eqToHom haObj_base ≫ g) hinvχ).trans
          ((Category.id_comp _).trans heq_cancel))))

/-- Cancel an `eqToHom` on the left and right of `f` to recover `𝟙 V₀`. -/
private theorem base_eq_id_of_eqToHom_sandwich {V₀ A B : Scheme.{0}}
    (hA : A = V₀) (hB : B = V₀) {f : V₀ ⟶ V₀} {g : A ⟶ B}
    (h1 : eqToHom hA.symm ≫ g ≫ eqToHom hB = f)
    (h2 : g = eqToHom hA ≫ eqToHom hB.symm) :
    f = 𝟙 V₀ := by
  subst hA; subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h1.symm.trans h2

/-- Polymorphic construction of a preimage `(yFst, yIso, iTot)` in the fibre over `V₀` from an
object `wTot` over `rObj = Sig.obj ⟨V₀, aObj⟩`, with variable `F_H` and `Sig` so no concrete stack
definitions or `sliceExtension` are unfolded. -/
private theorem essSurj_construct_preimage_gen {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {F_q F_H : SchPseudofunctor.{0}}
    (qL : F_q ⟶ F_H)
    (Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck) (hSig : Sig.IsEquivalence)
    (hSig_base_eq : ∀ z : F_H.CoGrothendieck, (Sig.obj z).base.left = z.base)
    (hSig_map_base : ∀ {x y : F_H.CoGrothendieck} (f : x ⟶ y),
      eqToHom (hSig_base_eq x).symm ≫ (Sig.map f).base.left ≫ eqToHom (hSig_base_eq y) = f.base)
    {W_cat : Type*} [Category W_cat]
    (Ftot : F_q.CoGrothendieck ⥤ W_cat) (hFtot : Ftot.IsEquivalence)
    (projR : W_cat ⥤ H.CoGrothendieck)
    (mAct : (Ftot ⋙ projR ⋙ totalProj H) ≅ Pseudofunctor.CoGrothendieck.forget F_q)
    (e₁ : (map qL ⋙ Sig) ≅ (Ftot ⋙ projR))
    (he₁_base_left : ∀ z : F_q.CoGrothendieck,
      (e₁.hom.app z).base.left = eqToHom (hSig_base_eq ((map qL).obj z)) ≫ mAct.inv.app z)
    (V₀ : Scheme.{0})
    (aObj : F_H.obj ⟨op V₀⟩)
    (wTot : W_cat)
    (hwTot : projR.obj wTot = Sig.obj ⟨V₀, aObj⟩) :
    ∃ (yFst : F_q.obj ⟨op V₀⟩)
      (yIso : (qL.app ⟨op V₀⟩).toFunctor.obj yFst ≅ aObj)
      (iTot : Ftot.obj ⟨V₀, yFst⟩ ≅ wTot),
      e₁.inv.app ⟨V₀, yFst⟩ ≫
        Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom) =
        projR.map iTot.hom ≫ eqToHom hwTot ∧
      (totalProj H).map (projR.map iTot.hom ≫ eqToHom hwTot) =
        mAct.hom.app ⟨V₀, yFst⟩ ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm := by
  have := hSig
  have := hFtot
  let rObj : H.CoGrothendieck := Sig.obj ⟨V₀, aObj⟩
  let cPre : F_q.CoGrothendieck := Ftot.objPreimage wTot
  let iPre : Ftot.obj cPre ≅ wTot := Ftot.objObjPreimageIso wTot
  let hBaseIso : cPre.base ≅ V₀ :=
    (mAct.app cPre).symm ≪≫
    (totalProj H).mapIso (projR.mapIso iPre ≪≫ eqToIso hwTot) ≪≫
    eqToIso (hSig_base_eq ⟨V₀, aObj⟩)
  let yFst : F_q.obj ⟨op V₀⟩ := (F_q.map hBaseIso.inv.op.toLoc).toFunctor.obj cPre.fiber
  let mPre : (⟨V₀, yFst⟩ : F_q.CoGrothendieck) ⟶ cPre :=
    Pseudofunctor.CoGrothendieck.cartesianLift (F := F_q) cPre.fiber hBaseIso.inv
  have : IsIso mPre := isIso_cartesianLift_of_iso hBaseIso cPre.fiber
  let iTot : Ftot.obj ⟨V₀, yFst⟩ ≅ wTot := Ftot.mapIso (asIso mPre) ≪≫ iPre
  let iR : Sig.obj ((map qL).obj ⟨V₀, yFst⟩) ≅ rObj :=
    (e₁.app ⟨V₀, yFst⟩) ≪≫ projR.mapIso iTot ≪≫ eqToIso hwTot
  let iQ : (map qL).obj ⟨V₀, yFst⟩ ≅ ⟨V₀, aObj⟩ := Sig.preimageIso iR
  have hmAct_hi_c : mAct.hom.app cPre ≫ mAct.inv.app cPre = 𝟙 _ :=
    congrArg (fun τ => τ.app cPre) mAct.hom_inv_id
  have hmAct_ih_c : mAct.inv.app cPre ≫ mAct.hom.app cPre = 𝟙 _ :=
    congrArg (fun τ => τ.app cPre) mAct.inv_hom_id
  have hmAct_ih_y : mAct.inv.app ⟨V₀, yFst⟩ ≫ mAct.hom.app ⟨V₀, yFst⟩ = 𝟙 _ :=
    congrArg (fun τ => τ.app ⟨V₀, yFst⟩) mAct.inv_hom_id
  have h2 : (totalProj H).map (projR.map (Ftot.map mPre)) =
      mAct.hom.app ⟨V₀, yFst⟩ ≫ hBaseIso.inv ≫ mAct.inv.app cPre := by
    have hn : (totalProj H).map (projR.map (Ftot.map mPre)) ≫ mAct.hom.app cPre =
        mAct.hom.app ⟨V₀, yFst⟩ ≫ hBaseIso.inv := mAct.hom.naturality mPre
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hmAct_hi_c.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ mAct.inv.app cPre) hn).trans (Category.assoc _ _ _))))
  have h3 : (totalProj H).map (projR.map iPre.hom ≫ eqToHom hwTot) =
      mAct.hom.app cPre ≫ hBaseIso.hom ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm := by
    have hBhom : hBaseIso.hom =
        mAct.inv.app cPre ≫ (totalProj H).map (projR.map iPre.hom ≫ eqToHom hwTot) ≫
          eqToHom (hSig_base_eq ⟨V₀, aObj⟩) := rfl
    have hr1 : hBaseIso.hom ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm =
        mAct.inv.app cPre ≫ (totalProj H).map (projR.map iPre.hom ≫ eqToHom hwTot) :=
      (congrArg (· ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm) hBhom).trans
        ((Category.assoc _ _ _).trans
          (congrArg (mAct.inv.app cPre ≫ ·)
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
                (Category.comp_id _)))))
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) hmAct_hi_c.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (mAct.hom.app cPre ≫ ·) hr1.symm)))
  have hiTot_base_left : (totalProj H).map (projR.map iTot.hom ≫ eqToHom hwTot) =
      mAct.hom.app ⟨V₀, yFst⟩ ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm := by
    have hcomp : projR.map iTot.hom ≫ eqToHom hwTot =
        projR.map (Ftot.map mPre) ≫ (projR.map iPre.hom ≫ eqToHom hwTot) :=
      (congrArg (· ≫ eqToHom hwTot) (CategoryTheory.Functor.map_comp projR _ _)).trans
        (Category.assoc _ _ _)
    have hstep1 : (totalProj H).map (projR.map iTot.hom ≫ eqToHom hwTot) =
        (mAct.hom.app ⟨V₀, yFst⟩ ≫ hBaseIso.inv ≫ mAct.inv.app cPre) ≫
          (mAct.hom.app cPre ≫ hBaseIso.hom ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm) :=
      (congrArg (totalProj H).map hcomp).trans
        ((CategoryTheory.Functor.map_comp (totalProj H) _ _).trans (congrArg₂ (· ≫ ·) h2 h3))
    have hstep2 : (hBaseIso.inv ≫ mAct.inv.app cPre) ≫
        (mAct.hom.app cPre ≫ hBaseIso.hom ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm) =
        eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm :=
      (Category.assoc _ _ _).trans
        ((congrArg (hBaseIso.inv ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (hBaseIso.hom ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm)) hmAct_ih_c).trans
              (Category.id_comp _)))).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm) hBaseIso.inv_hom_id).trans
              (Category.id_comp _))))
    exact hstep1.trans ((Category.assoc _ _ _).trans (congrArg (mAct.hom.app ⟨V₀, yFst⟩ ≫ ·) hstep2))
  have hiR_base_left : iR.hom.base.left =
      eqToHom (hSig_base_eq ((map qL).obj ⟨V₀, yFst⟩)) ≫
        eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm := by
    have hRcomp : iR.hom.base.left =
        (e₁.hom.app ⟨V₀, yFst⟩).base.left ≫
          (totalProj H).map (projR.map iTot.hom ≫ eqToHom hwTot) := by
      change (e₁.hom.app ⟨V₀, yFst⟩).base.left ≫
          (projR.map iTot.hom).base.left ≫ (eqToIso hwTot).hom.base.left = _
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (totalProj H) _ _).symm)
    exact hRcomp.trans
      ((congrArg₂ (· ≫ ·) (he₁_base_left ⟨V₀, yFst⟩) hiTot_base_left).trans
        ((Category.assoc _ _ _).trans
          (congrArg (eqToHom (hSig_base_eq ((map qL).obj ⟨V₀, yFst⟩)) ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩).symm) hmAct_ih_y).trans
                (Category.id_comp _))))))
  have hiQ_base : iQ.hom.base = 𝟙 V₀ := by
    have hbl := hSig_map_base iQ.hom
    have hmap : Sig.map iQ.hom = iR.hom := Sig.map_preimage iR.hom
    have hbl' : eqToHom (hSig_base_eq ((map qL).obj ⟨V₀, yFst⟩)).symm ≫
        iR.hom.base.left ≫ eqToHom (hSig_base_eq ⟨V₀, aObj⟩) = iQ.hom.base := by
      have hm : (Sig.map iQ.hom).base.left = iR.hom.base.left :=
        congrArg (fun m => m.base.left) hmap
      exact (congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ eqToHom _) hm.symm)).trans hbl
    exact base_eq_id_of_eqToHom_sandwich (hSig_base_eq ((map qL).obj ⟨V₀, yFst⟩))
      (hSig_base_eq ⟨V₀, aObj⟩) hbl' hiR_base_left
  obtain ⟨yIso, hyIso⟩ := exists_fiberIso_of_coGrothIso (F := F_H) iQ hiQ_base
  have hiTot_e1 : e₁.inv.app ⟨V₀, yFst⟩ ≫
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom) =
      projR.map iTot.hom ≫ eqToHom hwTot := by
    have hmap : Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom) = iR.hom :=
      (congrArg Sig.map hyIso).trans (Sig.map_preimage iR.hom)
    have hih : e₁.inv.app ⟨V₀, yFst⟩ ≫ e₁.hom.app ⟨V₀, yFst⟩ = 𝟙 _ :=
      congrArg (fun τ => τ.app ⟨V₀, yFst⟩) e₁.inv_hom_id
    exact (congrArg (e₁.inv.app ⟨V₀, yFst⟩ ≫ ·) hmap).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (projR.map iTot.hom ≫ eqToHom hwTot)) hih).trans (Category.id_comp _)))
  exact ⟨yFst, yIso, iTot, hiTot_e1, hiTot_base_left⟩

/-- Wrap a morphism equality with an identity `eqToHom` transport on the left. -/
private theorem eq_eqToHom_comp {C : Type*} [Category C]
    {X Y : C} {f g : X ⟶ Y} (h : f = g) (hX : X = X) :
    f = eqToHom hX ≫ g := by
  simp only [eqToHom_refl, Category.id_comp]
  exact h

/-- Heterogeneous version of `eq_eqToHom_comp`, avoiding definitional comparison between the
transported domain endpoints. -/
private theorem eq_eqToHom_comp_het {C : Type*} [Category C]
    {X₁ X₂ Y : C} (hX : X₁ = X₂) {f : X₁ ⟶ Y} {g : X₂ ⟶ Y} (h : HEq f g) :
    f = eqToHom hX ≫ g := by
  subst hX
  cases eq_of_heq h
  simp only [eqToHom_refl, Category.id_comp]

/-- Polymorphic transport of the `ρ` and base-map identities along an equality `hz : z = ⟨V₀, yFst⟩`
in `F_q.CoGrothendieck` so concrete instantiations do not unfold `CoGrothendieck.map` or
`sliceExtension`. -/
private theorem essSurj_transport_rho_gen {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {F_q F_H : SchPseudofunctor.{0}}
    (qL : F_q ⟶ F_H)
    (Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck)
    {W_cat : Type*} [Category W_cat]
    (Ftot : F_q.CoGrothendieck ⥤ W_cat)
    (projR : W_cat ⥤ H.CoGrothendieck)
    (mAct : (Ftot ⋙ projR ⋙ totalProj H) ≅ Pseudofunctor.CoGrothendieck.forget F_q)
    (e₁ : (map qL ⋙ Sig) ≅ (Ftot ⋙ projR))
    (V₀ : Scheme.{0}) (yFst : F_q.obj ⟨op V₀⟩)
    (z : F_q.CoGrothendieck) (hz : z = ⟨V₀, yFst⟩)
    (aObj : F_H.obj ⟨op V₀⟩)
    (yIso : (qL.app ⟨op V₀⟩).toFunctor.obj yFst ≅ aObj)
    (wTot : W_cat)
    (hwTot : projR.obj wTot = Sig.obj ⟨V₀, aObj⟩)
    (iTot : Ftot.obj ⟨V₀, yFst⟩ ≅ wTot)
    (hiTot_e1 : e₁.inv.app ⟨V₀, yFst⟩ ≫
      Sig.map ((Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom) =
      projR.map iTot.hom ≫ eqToHom hwTot)
    {aObj_base_eq : (Sig.obj ⟨V₀, aObj⟩).base.left = V₀}
    (hiTot_base : (totalProj H).map (projR.map iTot.hom ≫ eqToHom hwTot) =
      mAct.hom.app ⟨V₀, yFst⟩ ≫ eqToHom aObj_base_eq.symm)
    {t : H.CoGrothendieck}
    (ρb : Sig.obj ⟨V₀, aObj⟩ ⟶ t)
    (ρx : projR.obj (Ftot.obj z) ⟶ t)
    (e2x : (map qL).obj z ⟶ ⟨V₀, aObj⟩)
    (he2x : e2x = eqToHom (congrArg (map qL).obj hz) ≫
      (Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom)
    (hρx : ρx = e₁.inv.app z ≫ Sig.map e2x ≫ ρb) :
    let iTotZ : Ftot.obj z ≅ wTot := eqToIso (congrArg Ftot.obj hz) ≪≫ iTot
    ρx = projR.map iTotZ.hom ≫ eqToHom hwTot ≫ ρb ∧
      (totalProj H).map (projR.map iTotZ.hom ≫ eqToHom hwTot) =
        mAct.hom.app z ≫ eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hz) ≫
          eqToHom aObj_base_eq.symm := by
  subst hz
  have he2x' : e2x = (Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom :=
    he2x.trans (eq_eqToHom_comp rfl _).symm
  rw [he2x'] at hρx
  simp only [eqToIso_refl, Iso.refl_trans]
  refine ⟨?_, ?_⟩
  · exact hρx.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ρb) hiTot_e1).trans (Category.assoc _ _ _)))
  · exact hiTot_base.trans (congrArg (mAct.hom.app ⟨V₀, yFst⟩ ≫ ·)
      ((congrArg (· ≫ eqToHom aObj_base_eq.symm) (eqToHom_refl _ _)).trans
        (Category.id_comp _)).symm)

/-- Equivalence and base-map properties of `sliceExtensionTotalComparison H` for any slice
pseudofunctor `H`. -/
private theorem sliceExtensionTotalComparison_essSurj_props {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    let Sig := sliceExtensionTotalComparison H
    Sig.IsEquivalence ∧
    ∀ (hBase : ∀ z : (sliceExtension H).CoGrothendieck, (Sig.obj z).base.left = z.base)
      {x y : (sliceExtension H).CoGrothendieck} (f : x ⟶ y),
      eqToHom (hBase x).symm ≫ (Sig.map f).base.left ≫ eqToHom (hBase y) = f.base :=
  ⟨sliceExtensionTotalComparison_isEquivalence H, fun _ _ _ f =>
    sliceExtensionTotalComparison_map_base_left H f⟩

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  schemeActionEquivariantChowStack

section EssSurjHelper

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)
local notation "hB" q => StackOver.ofAlgSpace
  (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q))

/-- Base scheme map formula for the torsor marking `e₁` in terms of `mAct`. -/
private theorem e1_hom_app_base_left {r : ℕ}
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (z : (sliceExtension (stackActionQuotientSlicePresentation (GTor(r)) F A).1).CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let mAct := (actionQuotientUnderlyingTestMarking G F A).val
    (e₁.hom.app z).base.left =
      eqToHom (sliceExtensionTotalComparison_obj_base_left H ((map q.left).obj z)) ≫
        mAct.inv.app z := by
  intro G H q e₁ mAct
  have he₁ := Classical.choose_spec (stackActionQuotientForgetTorsorMarking G F A)
  have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj z).base)
      (e₁.hom.app z) := he₁ z
  have hf := CategoryTheory.IsHomLift.fac (p := Pseudofunctor.CoGrothendieck.forget H)
    (𝟙 ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj z).base)
    (e₁.hom.app z)
  have h := congrArg (Over.forget S).map hf
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map] at h
  have hmid : ∀ {A B C : Scheme.{0}} (h1 : A = B) (h2 : C = A) {g : B ⟶ C},
      𝟙 A = eqToHom h1 ≫ g ≫ eqToHom h2 → g = eqToHom (h1.symm.trans h2.symm) := by
    rintro _ _ _ rfl rfl g h0
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h0.symm
  have he1_eq : (e₁.hom.app z).base.left = eqToHom _ := hmid _ _ h
  have hmProp := (actionQuotientUnderlyingTestMarking G F A).property z
  have hhi : mAct.hom.app z ≫ mAct.inv.app z = 𝟙 _ :=
    congrArg (fun τ => τ.app z) mAct.hom_inv_id
  rw [hmProp] at hhi
  have hinv_eq : ∀ {A B : Scheme.{0}} (hAB : A = B) {f : B ⟶ A},
      eqToHom hAB ≫ f = 𝟙 A → f = eqToHom hAB.symm := by
    rintro _ _ rfl f h0
    simpa only [eqToHom_refl, Category.id_comp] using h0
  have hmInv : mAct.inv.app z = eqToHom _ := hinv_eq _ hhi
  exact he1_eq.trans ((congrArg (eqToHom _ ≫ ·) hmInv).trans (eqToHom_trans _ _)).symm

section IrredSlice

attribute [local irreducible] quotientSlice sliceExtension

/-- Object-level formula for `(map (a.toQuotient q).left).obj ⟨V₀, ⟨yFst, bObj, yIso⟩⟩` over
abstract `Q` and `q`. -/
private theorem mixed_mk_toQuotient_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (yFst : Q.X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (bObj : (hB a.pair.quotient.hom).X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (yIso : (q.left.app ⟨op V₀⟩).toFunctor.obj yFst ≅
      (a.classifying.left.app ⟨op V₀⟩).toFunctor.obj bObj) :
    (map (a.toQuotient q).left).obj
      (⟨V₀, ⟨yFst, bObj, yIso⟩⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) =
      ⟨V₀, yFst⟩ := rfl

/-- Componentwise formula for `mixedChartE₂` at `⟨V₀, ⟨yFst, bObj, yIso⟩⟩` with explicit `eqToHom`
transport, over abstract `Q` and `q`. -/
private theorem mixed_mk_E2_eq {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V₀ : Scheme.{0})
    (yFst : Q.X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (bObj : (hB a.pair.quotient.hom).X.toSchPseudofunctor.obj ⟨op V₀⟩)
    (yIso : (q.left.app ⟨op V₀⟩).toFunctor.obj yFst ≅
      (a.classifying.left.app ⟨op V₀⟩).toFunctor.obj bObj) :
    let F_H := (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))).X.toSchPseudofunctor
    (mixedChartE₂ a q).hom.app
        (⟨V₀, ⟨yFst, bObj, yIso⟩⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) =
      eqToHom (congrArg (map q.left).obj (mixed_mk_toQuotient_eq a q V₀ yFst bObj yIso)) ≫
        (Pseudofunctor.CoGrothendieck.ι F_H V₀).map yIso.hom :=
  eq_eqToHom_comp_het
    (congrArg (map q.left).obj (mixed_mk_toQuotient_eq a q V₀ yFst bObj yIso))
    (heq_of_eq (mixedChartE₂_hom_app a q ⟨V₀, ⟨yFst, bObj, yIso⟩⟩))

end IrredSlice

/-- The pulled-back `G`-torsor object over `V₀` classified by `b : V₀ ⟶ a.pair.quotient.left`. -/
private def mixedChartRObj {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (V₀ : Scheme.{0})
    (b : V₀ ⟶ a.pair.quotient.left) :
    (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck :=
  (sliceExtensionTotalComparison (quotientSlice (GTor(r)).X (Over.mk (𝟙 S)))).obj
    ⟨V₀, (a.classifying.left.app ⟨op V₀⟩).toFunctor.obj ⟨⟨b⟩⟩⟩

/-- The base scheme of `mixedChartRObj a V₀ b` is `V₀`. -/
private theorem mixedChartRObj_base_left {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (V₀ : Scheme.{0})
    (b : V₀ ⟶ a.pair.quotient.left) :
    (mixedChartRObj a V₀ b).base.left = V₀ :=
  sliceExtensionTotalComparison_obj_base_left _ _

/-- The canonical morphism from `mixedChartRObj a V₀ b` to the universal torsor
`⟨a.pair.quotient, a.pair.torsorObject⟩`. -/
private def mixedChartRhoB {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (V₀ : Scheme.{0})
    (b : V₀ ⟶ a.pair.quotient.left) :
    mixedChartRObj a V₀ b ⟶ ⟨a.pair.quotient, a.pair.torsorObject⟩ :=
  let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
  let idB : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
  let toIdB : (⟨V₀, ⟨⟨b⟩⟩⟩ : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck) ⟶ idB :=
    ⟨b, homOfEq (yoneda.obj a.pair.quotient.left) (Category.comp_id b).symm⟩
  (sliceExtensionTotalComparison H).map ((map a.classifying.left).map toIdB) ≫
    (mixedChartEClass a).hom

section IrredInst

attribute [local irreducible] quotientSlice sliceExtensionTotalComparison sliceExtension

/-- Instantiation of `essSurj_construct_preimage_gen` for `a.mixed q` with `quotientSlice`,
`sliceExtensionTotalComparison`, and `sliceExtension` held irreducible. -/
private theorem essSurj_construct_preimage_inst {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (V₀ : Scheme.{0})
    (b : V₀ ⟶ a.pair.quotient.left)
    (wTot : StackActionQuotientTotal (GTor(r)) A)
    (hwTot : (Pseudofunctor.CoGrothendieck.forget _).obj wTot = mixedChartRObj a V₀ b) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G F A).val
    ∃ (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩)
      (iTot : W.obj ⟨V₀, y⟩ ≅ wTot),
      (mixedChartRho a F A).app ⟨V₀, y⟩ = iTot.hom.base ≫ eqToHom hwTot ≫ mixedChartRhoB a V₀ b ∧
      (iTot.hom.base ≫ eqToHom hwTot).base.left =
        χMixed.hom.app ⟨V₀, y⟩ ≫ eqToHom (mixedChartRObj_base_left a V₀ b).symm := by
  intro G P q cF W χMixed
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let F_q : SchPseudofunctor.{0} := (stackActionQuotient G F A).X.toSchPseudofunctor
  let F_H : SchPseudofunctor.{0} := (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor
  let qL : F_q ⟶ F_H := q.left
  let Sig : F_H.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
  let Ftot : F_q.CoGrothendieck ⥤ StackActionQuotientTotal G A :=
    sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  have : (sliceExtensionTotalComparison P.1).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence P.1
  let hFtot : Ftot.IsEquivalence :=
    ((sliceExtensionTotalComparison P.1).asEquivalence.trans P.2.val).isEquivalence_functor
  let projR : StackActionQuotientTotal G A ⥤ H.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget _
  let mAct : (Ftot ⋙ projR ⋙ totalProj H) ≅ Pseudofunctor.CoGrothendieck.forget F_q :=
    (actionQuotientUnderlyingTestMarking G F A).val
  let e₁ : (map qL ⋙ Sig) ≅ (Ftot ⋙ projR) :=
    Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
  let bObj : (hB a.pair.quotient.hom).X.toSchPseudofunctor.obj ⟨op V₀⟩ := ⟨⟨b⟩⟩
  let aObj : F_H.obj ⟨op V₀⟩ := (a.classifying.left.app ⟨op V₀⟩).toFunctor.obj bObj
  let idB : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
  let toIdB : (⟨V₀, bObj⟩ : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck) ⟶ idB :=
    ⟨b, homOfEq (yoneda.obj a.pair.quotient.left) (Category.comp_id b).symm⟩
  obtain ⟨hSig, hSig_map_base⟩ := sliceExtensionTotalComparison_essSurj_props H
  have hSig_base_eq : ∀ z : F_H.CoGrothendieck, (Sig.obj z).base.left = z.base :=
    fun z => sliceExtensionTotalComparison_obj_base_left H z
  obtain ⟨yFst, yIso, iTot, hiTot_e1, hiTot_base⟩ :=
    essSurj_construct_preimage_gen H qL Sig hSig hSig_base_eq (hSig_map_base hSig_base_eq) Ftot
      hFtot projR mAct e₁ (fun z => e1_hom_app_base_left F A z) V₀ aObj wTot hwTot
  let y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V₀⟩ := ⟨yFst, bObj, yIso⟩
  let x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨V₀, y⟩
  have hz : cF.obj x = ⟨V₀, yFst⟩ := mixed_mk_toQuotient_eq a q V₀ yFst bObj yIso
  let e2x : (map qL).obj (cF.obj x) ⟶ ⟨V₀, aObj⟩ := (mixedChartE₂ a q).hom.app x
  have hρx : (mixedChartRho a F A).app x =
      e₁.inv.app (cF.obj x) ≫ Sig.map e2x ≫ mixedChartRhoB a V₀ b := by
    have h1 := mixedChartRho_app_eq a F A x
    have h3 : (mixedChartToId a q).app x = toIdB := mixedChartToId_app a q x
    exact h1.trans (congrArg (e₁.inv.app (cF.obj x) ≫ ·)
      (congrArg (Sig.map e2x ≫ ·)
        (congrArg (· ≫ (mixedChartEClass a).hom)
          (congrArg Sig.map (congrArg (map a.classifying.left).map h3)))))
  obtain ⟨hρ_eq, hbase_eq⟩ := essSurj_transport_rho_gen H qL Sig Ftot projR mAct e₁ V₀ yFst
    (cF.obj x) hz aObj yIso wTot hwTot iTot hiTot_e1
    (aObj_base_eq := mixedChartRObj_base_left a V₀ b) hiTot_base (mixedChartRhoB a V₀ b)
    ((mixedChartRho a F A).app x) e2x (mixed_mk_E2_eq a q V₀ yFst bObj yIso) hρx
  refine ⟨y, eqToIso (congrArg Ftot.obj hz) ≪≫ iTot, hρ_eq, ?_⟩
  exact hbase_eq.trans (congrArg (χMixed.hom.app x ≫ ·)
    ((congrArg (· ≫ eqToHom (mixedChartRObj_base_left a V₀ b).symm) (eqToHom_refl _ _)).trans
      (Category.id_comp _)))

end IrredInst

section IrredEssSurj

attribute [local irreducible] sliceExtensionTotalComparison sliceExtension

/-- Construct the equivariant lift `(fb, gOver)` on the pulled-back torsor `mixedChartRObj` for a
point `g : V₀ ⟶ Y.left` of the associated bundle `Y`. -/
private theorem essSurj_build_lift
    (X : Over S) (T : Grp (Over S))
    [ModObj T.X X] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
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
    (V₀ : Scheme.{0}) (g : V₀ ⟶ Y.left) :
    let G := GTor(r)
    letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
    let YOver : Over S := (Over.map a.pair.quotient.hom).obj Y
    let rObj := mixedChartRObj a V₀ (g ≫ Y.hom)
    let ρb := mixedChartRhoB a V₀ (g ≫ Y.hom)
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    letI : ModObj G.X rObj.fiber.E := rObj.fiber.act
    ∃ (fb : rObj.fiber.E ⟶ X) (_ : IsModHom G.X fb) (gOver : rObj.base ⟶ YOver),
      gOver.left = eqToHom (mixedChartRObj_base_left a V₀ (g ≫ Y.hom)) ≫ g ∧
      lift (E.map ρb) fb ≫ cover = rObj.fiber.π ≫ gOver := by
  intro G YOver rObj ρb E
  let B := a.pair.quotient
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let bObj : (hB B.hom).X.toSchPseudofunctor.obj ⟨op V₀⟩ := ⟨⟨g ≫ Y.hom⟩⟩
  let idB : (hB B.hom).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  let toIdB : (⟨V₀, bObj⟩ : (hB B.hom).X.toSchPseudofunctor.CoGrothendieck) ⟶ idB :=
    ⟨g ≫ Y.hom, homOfEq (yoneda.obj B.left) (Category.comp_id (g ≫ Y.hom)).symm⟩
  let : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
  let : ModObj G.X a.pair.torsorObject.E := a.pair.torsorObject.act
  let : ModObj G.X rObj.fiber.E := rObj.fiber.act
  have : IsFppfGTorsor (G := G.X) rObj.fiber.π := rObj.fiber.isTorsor
  let ub : rObj.fiber.E ⟶ a.pair.torsorObject.E := E.map ρb
  have : IsModHom G.X ub := ((torsorTotalSpace G).map ρb).isModHom
  let YtoB : YOver ⟶ B := Over.homMk Y.hom rfl
  obtain ⟨hAssPb, hAssInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have haObj_base : rObj.base.left = V₀ := mixedChartRObj_base_left a V₀ (g ≫ Y.hom)
  have hρb_base_left : ρb.base.left = eqToHom haObj_base ≫ (g ≫ Y.hom) :=
    comp_eClass_base_left H a.classifying.left toIdB (t := ⟨B, a.pair.torsorObject⟩)
      (mixedChartEClass a).hom (mixedChartEClass_isHomLift a)
  have hg_w : (eqToHom haObj_base ≫ g) ≫ YOver.hom = rObj.base.hom := by
    have h1 : (eqToHom haObj_base ≫ g) ≫ Y.hom ≫ B.hom =
        (eqToHom haObj_base ≫ (g ≫ Y.hom)) ≫ B.hom :=
      (Category.assoc _ _ _).trans ((congrArg (eqToHom haObj_base ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
    exact h1.trans ((congrArg (· ≫ B.hom) hρb_base_left.symm).trans ρb.base.w)
  let gOver : rObj.base ⟶ YOver := Over.homMk (eqToHom haObj_base ≫ g) hg_w
  have hcomm : (rObj.fiber.π ≫ gOver) ≫ YtoB = ub ≫ a.pair.torsorObject.π := by
    have hgb : gOver ≫ YtoB = ρb.base := Over.OverMorphism.ext
      ((Over.comp_left _ _).trans ((Category.assoc _ _ _).trans hρb_base_left.symm))
    exact (Category.assoc _ _ _).trans
      ((congrArg (rObj.fiber.π ≫ ·) hgb).trans (torsorTotalSpaceCartesianSquare G ρb).w.symm)
  obtain ⟨fb, hfb_mod, hlift_fb⟩ := exists_associated_lift_modHom G a.pair.torsorObject.π
    rObj.fiber.π YtoB cover hAssPb hAssInv ub gOver hcomm
  exact ⟨fb, hfb_mod, gOver, rfl, hlift_fb⟩

attribute [local irreducible] mixedChartRObj mixedChartRhoB

/-- Essential surjectivity of `(yr.left.app V).toFunctor` for the chart constructed in
`exists_mixedChartYr_core`. -/
private theorem mixedChartYr_essSurj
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
    (mkEq :
      let G := GTor(r)
      letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
      let Z := schemeActionEquivariantChowStack T X ρ
      let Pmod : Mod (Over S) G.X := { X := X, mod := inferInstance }
      ∀ {Q : Mod (Over S) G.X}, (Q ⟶ Pmod) → CoherentEquivariantMaps G Z.action Q)
    (ev :
      let G := GTor(r)
      letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
      let Z := schemeActionEquivariantChowStack T X ρ
      let Pmod : Mod (Over S) G.X := { X := X, mod := inferInstance }
      ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G Z.action Q → (Q ⟶ Pmod))
    (hev_mk : ∀ {Q} (m : Q ⟶ _), ev (mkEq m) = m)
    (hev_hom : ∀ {Q} {f₁ f₂ : CoherentEquivariantMaps (GTor(r))
        (schemeActionEquivariantChowStack T X ρ).action Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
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
    ((yr.left.app V).toFunctor).EssSurj := by
  let G := GTor(r)
  let : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
  let Z := schemeActionEquivariantChowStack T X ρ
  let P := stackActionQuotientSlicePresentation G Z.stack Z.action
  let q := stackActionQuotientForget G Z.stack Z.action
  let cF := map (a.toQuotient q).left
  let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
  let V₀ : Scheme.{0} := V.as.unop
  refine ⟨fun gObj => ?_⟩
  let g : V₀ ⟶ Y.left := gObj.down.as
  let rObj := mixedChartRObj a V₀ (g ≫ Y.hom)
  let ρb := mixedChartRhoB a V₀ (g ≫ Y.hom)
  obtain ⟨fb, hfb_mod, gOver, hgOver, hlift_fb⟩ := essSurj_build_lift X T ρ a Y cover hAss V₀ g
  let : ModObj G.X rObj.fiber.E := rObj.fiber.act
  let wb : CoherentEquivariantMaps G Z.action ((torsorTotalSpace G).obj rObj) :=
    mkEq { hom := fb, isModHom := hfb_mod }
  let wTot : StackActionQuotientTotal G Z.action := ⟨rObj, wb⟩
  obtain ⟨y, iTot, hρ_eq, hiTot_base⟩ :=
    essSurj_construct_preimage_inst a Z.stack Z.action V₀ (g ≫ Y.hom) wTot rfl
  refine ⟨y, ⟨?_⟩⟩
  have hy_eq : ((yr.left.app ⟨op V₀⟩).toFunctor.obj y).down.as = g := by
    let x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨V₀, y⟩
    obtain ⟨φ, hφ, hobj⟩ := hDesc x
    have hρ_x : (mixedChartRho a Z.stack Z.action).app x = iTot.hom.base ≫ ρb :=
      hρ_eq.trans (congrArg (iTot.hom.base ≫ ·)
        ((congrArg (· ≫ ρb) (eqToHom_refl _ _)).trans (Category.id_comp _)))
    have hiTot_base_x : iTot.hom.base.base.left =
        χMixed.hom.app x ≫ eqToHom (mixedChartRObj_base_left a V₀ (g ≫ Y.hom)).symm :=
      (congrArg (fun m : (R.obj x) ⟶ rObj => m.base.left)
        ((congrArg (iTot.hom.base ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)).symm).trans
        hiTot_base
    have hf_eq : (ev (W.obj x).fiber).hom = E.map iTot.hom.base ≫ fb := by
      have h1 : ev (W.obj x).fiber =
          ev ((coherentEquivariantMapsPrecomp G Z.action ((torsorTotalSpace G).map iTot.hom.base)).obj
            wTot.fiber) := hev_hom iTot.hom.fiber
      have h2 := h1.trans ((hev_precomp ((torsorTotalSpace G).map iTot.hom.base) wTot.fiber).trans
        (congrArg (((torsorTotalSpace G).map iTot.hom.base) ≫ ·) (hev_mk _)))
      exact congrArg Mod.Hom.hom h2
    exact essSurj_hy_eq_gen G rObj (R.obj x) ⟨a.pair.quotient, a.pair.torsorObject⟩ cover
      iTot.hom.base ρb ((mixedChartRho a Z.stack Z.action).app x) hρ_x fb gOver hlift_fb
      (ev (W.obj x).fiber).hom hf_eq φ hφ V₀ (mixedChartRObj_base_left a V₀ (g ≫ Y.hom))
      (χMixed.inv.app x) (χMixed.hom.app x) (congrArg (fun τ => τ.app x) χMixed.inv_hom_id)
      hiTot_base_x g _ hgOver hobj
  exact {
    hom := homOfEq (yoneda.obj Y.left) hy_eq
    inv := homOfEq (yoneda.obj Y.left) hy_eq.symm
    hom_inv_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
    inv_hom_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ }

end IrredEssSurj

end EssSurjHelper

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- For any rank `r`, torus homomorphism `ρ : GTor(r) ⟶ T`, stable pair `a`, and algebraic
associated bundle `(Y, cover)`, there exists a morphism `yr : a.mixed q ⟶ Rep Y` satisfying
`MixedAssociatedBundleQuotientChart`, which is a fibrewise equivalence commuting with the
projection to `a.pair.quotient`. -/
theorem exists_mixedAssociatedBundleQuotientChart
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (hAss :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let B := a.pair.quotient
    ∃ yr : StackOver.Hom (a.mixed q) (Rep ((Over.map B.hom).obj Y)),
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over ((Over.map B.hom).obj Y) rep cover yr ∧
      (∀ V, ((yr.left.app V).toFunctor).IsEquivalence) ∧
      yr.left.vcomp (schemeStackMap Y.hom) =
        (StackOver.twoFibreProductSnd q a.classifying).left.vcomp
          (Pseudofunctor.StrongTrans.id (Rep B).X.toSchPseudofunctor) := by
  intro G Z q B
  obtain ⟨mkEq, ev, yr, hev_mk, hev_hom, hev_inj, hSubEq, hev_precomp, hChart, hyr_base, hDesc⟩ :=
    exists_mixedChartYr_core X.over T ρ a Y cover rep hAss
  refine ⟨yr, hChart, fun V => ?_, strongTrans_eq_of_pt hyr_base⟩
  obtain ⟨hFaith, hFull⟩ :=
    mixedChartYr_faithful_full X.over T ρ a Y cover hAss ev hev_inj hSubEq hev_precomp yr hyr_base hDesc V
  have hEss :=
    mixedChartYr_essSurj X.over T ρ a Y cover hAss mkEq ev hev_mk hev_hom hev_precomp yr hDesc V
  exact ⟨hFaith, hFull, hEss⟩

end HodgeAtoms
