module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.etale_chart_cube
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover

/-!
# Common étale refinements of two arrows to étale charts

Two arrows from a test point of a Deligne–Mumford stack to étale scheme charts factor, after an étale
cover of the test point, through a test point which is étale over both charts.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two arrows to the identity point of a scheme stack are equal. -/
private theorem schemeStack_arrow_to_identity_ext {T : Scheme.{u}}
    {x : (schemeStack T).toSchPseudofunctor.CoGrothendieck}
    (f g : x ⟶ ⟨T, show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩⟩) : f = g :=
  schemeStack_arrow_ext f g (((Category.comp_id _).symm.trans (schemeStack_arrow_base f)).trans
    ((Category.comp_id _).symm.trans (schemeStack_arrow_base g)).symm)

/-- A test point of a scheme stack given by a morphism with a property maps to the identity point by an
arrow with that property. -/
private theorem exists_arrow_to_identity {P : MorphismProperty Scheme.{u}} {V T : Scheme.{u}}
    {d : V ⟶ T} (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck)
    (hx : x = ⟨V, show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨d⟩⟩⟩) (hd : P d) :
    ∃ l : x ⟶ ⟨T, show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩⟩, P l.base := by
  subst hx
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow d (𝟙 T) d (Category.comp_id _)
  exact ⟨k, hk.symm ▸ hd⟩

/-- The test point of the 2-fibre product of two charts given by a pair of arrows. -/
private theorem exists_twoFibreProduct_point {Z : StackInGroupoids.{u}} {T T₁ : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Z) (t₁ : StackInGroupoids.Hom (schemeStack T₁) Z)
    (N : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁) ⋙
        Pseudofunctor.CoGrothendieck.map t ≅
      Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁) ⋙
        Pseudofunctor.CoGrothendieck.map t₁)
    (hN : ∀ y, N.hom.app y = (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor y.base).map
      (show TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t t₁ (op y.base) from y.fiber).iso.hom)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (ρ : x ⟶ schemePointObject t)
    (ρ₁ : x ⟶ schemePointObject t₁) :
    ∃ (y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t t₁ (op x.base))
      (e : x ⟶ (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁)).obj ⟨x.base, y⟩))
      (k : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁)).obj
          ⟨x.base, y⟩ ⟶ ⟨T, show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩⟩)
      (k₁ : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁)).obj
          ⟨x.base, y⟩ ⟶ ⟨T₁, show ULift.{u + 1} (Discrete (T₁ ⟶ T₁)) from ⟨⟨𝟙 T₁⟩⟩⟩),
      e.base = 𝟙 _ ∧ e ≫ (Pseudofunctor.CoGrothendieck.map t).map k = ρ ∧
        e ≫ N.hom.app ⟨x.base, y⟩ ≫ (Pseudofunctor.CoGrothendieck.map t₁).map k₁ = ρ₁ := by
  obtain ⟨Q, x⟩ := x
  let a : Q ⟶ T := ρ.base
  let b : Q ⟶ T₁ := ρ₁.base
  let pa : (schemeStack T).toSchPseudofunctor.CoGrothendieck :=
    ⟨Q, show ULift.{u + 1} (Discrete (Q ⟶ T)) from ⟨⟨a⟩⟩⟩
  let pb : (schemeStack T₁).toSchPseudofunctor.CoGrothendieck :=
    ⟨Q, show ULift.{u + 1} (Discrete (Q ⟶ T₁)) from ⟨⟨b⟩⟩⟩
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow a (𝟙 T) a (Category.comp_id _)
  obtain ⟨k₁, hk₁⟩ := exists_schemeStack_arrow b (𝟙 T₁) b (Category.comp_id _)
  obtain ⟨e, he, hek⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (Y := (Pseudofunctor.CoGrothendieck.map t).obj pa) ρ
    ((Pseudofunctor.CoGrothendieck.map t).map k) (𝟙 Q) ((Category.id_comp _).trans hk)
  obtain ⟨e₁, he₁, hek₁⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (Y := (Pseudofunctor.CoGrothendieck.map t₁).obj pb) ρ₁
    ((Pseudofunctor.CoGrothendieck.map t₁).map k₁) (𝟙 Q) ((Category.id_comp _).trans hk₁)
  obtain ⟨φ, rfl⟩ := exists_ι_map_of_base_eq_id e he
  obtain ⟨ψ, rfl⟩ := exists_ι_map_of_base_eq_id e₁ he₁
  have := Z.isGroupoid Q
  let y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t t₁ (op Q) :=
    ⟨pa.fiber, pb.fiber, (asIso φ).symm ≪≫ asIso ψ⟩
  refine ⟨y, (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor Q).map φ, k, k₁, rfl, hek, ?_⟩
  have h : (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor Q).map φ ≫ N.hom.app ⟨Q, y⟩ =
      (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor Q).map ψ := by
    refine (congrArg (_ ≫ ·) (hN ⟨Q, y⟩)).trans
      (((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor Q).map_comp _ _).symm.trans ?_)
    exact congrArg (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor Q).map
      (IsIso.hom_inv_id_assoc φ ψ)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans hek₁)

/-- The 2-cell of the 2-fibre product as an isomorphism of functors on test points. -/
private theorem exists_twoFibreProduct_cell {Z X Y : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom X Z) (t₁ : StackInGroupoids.Hom Y Z) :
    ∃ N : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁) ⋙
        Pseudofunctor.CoGrothendieck.map t ≅
      Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁) ⋙
        Pseudofunctor.CoGrothendieck.map t₁,
      ∀ y, N.hom.app y = (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor y.base).map
        (show TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t t₁ (op y.base) from y.fiber).iso.hom := by
  obtain ⟨N, hN⟩ := exists_iso_map_comp (W := twoFibreProductStack t t₁) (X := X) (Y := Y)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁) t
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁) t₁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} t t₁)
  refine ⟨N, fun y => (hN y).trans ?_⟩
  exact congrArg (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor y.base).map
    (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} t t₁ ⟨op y.base⟩ y.fiber)

/-- Lift a pair of arrows through a given étale atlas of the fibre product.
The projections retain any specified property of their maps of schemes. -/
theorem exists_common_refinement_of_atlas {Z : StackInGroupoids.{u}}
    {T T₁ V : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    (t₁ : StackInGroupoids.Hom (schemeStack T₁) Z)
    (c : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack t t₁))
    (hcE : IsRepresentableWith (HoldsViaSome @Etale) c)
    (hcS : IsRepresentableWith (HoldsViaSome @Surjective) c)
    {d : V ⟶ T} {d₁ : V ⟶ T₁}
    (hd : c.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁) = schemeStackMap d)
    (hd₁ : c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁) = schemeStackMap d₁)
    (P : MorphismProperty Scheme.{u}) (hdE : P d) (hd₁E : P d₁)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (ρ : x ⟶ schemePointObject t)
    (ρ₁ : x ⟶ schemePointObject t₁) :
    ∃ (r : schemePointObject ((schemeStackMap d).vcomp t) ⟶ schemePointObject t)
      (r₁ : schemePointObject ((schemeStackMap d).vcomp t) ⟶ schemePointObject t₁)
      (x' : Z.toSchPseudofunctor.CoGrothendieck) (e : x' ⟶ x)
      (h : x' ⟶ schemePointObject ((schemeStackMap d).vcomp t)),
      P r.base ∧ P r₁.base ∧ Etale e.base ∧ Surjective e.base ∧
        h ≫ r = e ≫ ρ ∧ h ≫ r₁ = e ≫ ρ₁ := by
  rw [← hd]
  let F := twoFibreProductStack t t₁
  let f : StackInGroupoids.Hom F (schemeStack T) := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁
  let f₁ : StackInGroupoids.Hom F (schemeStack T₁) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁
  obtain ⟨N, hN⟩ := exists_twoFibreProduct_cell t t₁
  obtain ⟨y, e₀, k, k₁, he₀, hk, hk₁⟩ := exists_twoFibreProduct_point t t₁ N hN ρ ρ₁
  let ηV : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨V, show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩⟩
  let π := Pseudofunctor.CoGrothendieck.map f
  let π₁ := Pseudofunctor.CoGrothendieck.map f₁
  let τ := Pseudofunctor.CoGrothendieck.map t
  let τ₁ := Pseudofunctor.CoGrothendieck.map t₁
  let v : F.toSchPseudofunctor.CoGrothendieck := (Pseudofunctor.CoGrothendieck.map c).obj ηV
  have hvd : π.obj v = ⟨V, show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨𝟙 V ≫ d⟩⟩⟩ :=
    congrArg (fun k : StackInGroupoids.Hom (schemeStack V) (schemeStack T) =>
      (⟨V, (k.app ⟨op V⟩).toFunctor.obj ηV.fiber⟩ :
        (schemeStack T).toSchPseudofunctor.CoGrothendieck)) hd
  have hvd₁ : π₁.obj v = ⟨V, show ULift.{u + 1} (Discrete (V ⟶ T₁)) from ⟨⟨𝟙 V ≫ d₁⟩⟩⟩ :=
    congrArg (fun k : StackInGroupoids.Hom (schemeStack V) (schemeStack T₁) =>
      (⟨V, (k.app ⟨op V⟩).toFunctor.obj ηV.fiber⟩ :
        (schemeStack T₁).toSchPseudofunctor.CoGrothendieck)) hd₁
  let ηT : (schemeStack T).toSchPseudofunctor.CoGrothendieck :=
    ⟨T, show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩⟩
  let ηT₁ : (schemeStack T₁).toSchPseudofunctor.CoGrothendieck :=
    ⟨T₁, show ULift.{u + 1} (Discrete (T₁ ⟶ T₁)) from ⟨⟨𝟙 T₁⟩⟩⟩
  obtain ⟨l, hl⟩ : ∃ l : π.obj v ⟶ ηT, P l.base :=
    exists_arrow_to_identity (P := P) _ hvd ((Category.id_comp d).symm ▸ hdE)
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : π₁.obj v ⟶ ηT₁, P l₁.base :=
    exists_arrow_to_identity (P := P) _ hvd₁ ((Category.id_comp d₁).symm ▸ hd₁E)
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) c := by
    obtain ⟨h₁, h₂, h₃⟩ := hcE
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, ρ, hρ⟩ := h₃ T t
    have := hρ
    exact ⟨R, ρ, inferInstance⟩
  let A : SmoothAtlas F.toSchPseudofunctor := ⟨V, c, hsm, hcS⟩
  obtain ⟨E, e, s, w, hee, hes⟩ := StacksBridge.atlasLift_exists (𝒳 := ⟨F, f⟩) A y
  let y₀ : F.toSchPseudofunctor.CoGrothendieck := ⟨x.base, y⟩
  let y' : F.toSchPseudofunctor.CoGrothendieck := (Pseudofunctor.CoGrothendieck.map c).obj
    ⟨E, show ULift.{u + 1} (Discrete (E ⟶ V)) from ⟨⟨s⟩⟩⟩
  let α : y' ⟶ y₀ := ⟨e, w.hom⟩
  obtain ⟨m, hm⟩ := exists_schemeStack_arrow s (𝟙 V) s (Category.comp_id _)
  let β : y' ⟶ v := (Pseudofunctor.CoGrothendieck.map c).map m
  let x' : Z.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift x.fiber e
  let ex : x' ⟶ x := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber e
  obtain ⟨g, hg, hgα⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (ex ≫ e₀) (τ.map (π.map α)) (𝟙 E) (by
      change 𝟙 E ≫ e = e ≫ e₀.base
      rw [he₀]
      exact (Category.id_comp e).trans (Category.comp_id e).symm)
  have hβ : π.map β ≫ l = π.map α ≫ k := schemeStack_arrow_to_identity_ext _ _
  have hβ₁ : π₁.map β ≫ l₁ = π₁.map α ≫ k₁ := schemeStack_arrow_to_identity_ext _ _
  refine ⟨τ.map l, N.hom.app v ≫ τ₁.map l₁, x', ex, g ≫ τ.map (π.map β), hl, ?_,
    hee, hes, ?_, ?_⟩
  · have hb : (N.hom.app v ≫ τ₁.map l₁).base = l₁.base := by
      change (N.hom.app v).base ≫ l₁.base = l₁.base
      rw [hN v]
      exact Category.id_comp _
    rw [hb]
    exact hl₁
  · calc (g ≫ τ.map (π.map β)) ≫ τ.map l = g ≫ τ.map (π.map β ≫ l) :=
          (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (τ.map_comp _ _).symm)
      _ = g ≫ τ.map (π.map α) ≫ τ.map k :=
          congrArg (g ≫ ·) ((congrArg τ.map hβ).trans (τ.map_comp _ _))
      _ = (ex ≫ e₀) ≫ τ.map k :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ.map k) hgα)
      _ = ex ≫ ρ := (Category.assoc _ _ _).trans (congrArg (ex ≫ ·) hk)
  · have n₁ : τ.map (π.map β) ≫ N.hom.app v = N.hom.app y' ≫ τ₁.map (π₁.map β) :=
      N.hom.naturality β
    have n₂ : τ.map (π.map α) ≫ N.hom.app y₀ = N.hom.app y' ≫ τ₁.map (π₁.map α) :=
      N.hom.naturality α
    have key : τ.map (π.map β) ≫ N.hom.app v ≫ τ₁.map l₁ =
        τ.map (π.map α) ≫ N.hom.app y₀ ≫ τ₁.map k₁ := by
      calc _ = N.hom.app y' ≫ τ₁.map (π₁.map β) ≫ τ₁.map l₁ :=
            (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ₁.map l₁) n₁).trans
              (Category.assoc _ _ _))
        _ = N.hom.app y' ≫ τ₁.map (π₁.map α) ≫ τ₁.map k₁ := congrArg (N.hom.app y' ≫ ·)
            ((τ₁.map_comp _ _).symm.trans ((congrArg τ₁.map hβ₁).trans (τ₁.map_comp _ _)))
        _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ₁.map k₁) n₂.symm).trans
              (Category.assoc _ _ _))
    calc (g ≫ τ.map (π.map β)) ≫ N.hom.app v ≫ τ₁.map l₁
        = g ≫ τ.map (π.map α) ≫ N.hom.app y₀ ≫ τ₁.map k₁ :=
          (Category.assoc _ _ _).trans (congrArg (g ≫ ·) key)
      _ = (ex ≫ e₀) ≫ N.hom.app y₀ ≫ τ₁.map k₁ :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.hom.app y₀ ≫ τ₁.map k₁) hgα)
      _ = ex ≫ ρ₁ := (Category.assoc _ _ _).trans (congrArg (ex ≫ ·) hk₁)

/-- **Common étale refinement.** Two arrows from a test point `x` of a Deligne–Mumford stack to the
objects classified by two étale morphisms from schemes factor, after an étale surjective base change of
`x`, through a test point with étale arrows to both. -/
theorem exists_common_etale_refinement {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    {T T₁ : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (t₁ : StackInGroupoids.Hom (schemeStack T₁) Z)
    (ht₁ : IsRepresentableWith (HoldsViaSome @Etale) t₁)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (ρ : x ⟶ schemePointObject t)
    (ρ₁ : x ⟶ schemePointObject t₁) :
    ∃ (p : Z.toSchPseudofunctor.CoGrothendieck) (r : p ⟶ schemePointObject t)
      (r₁ : p ⟶ schemePointObject t₁) (x' : Z.toSchPseudofunctor.CoGrothendieck) (e : x' ⟶ x)
      (h : x' ⟶ p), Etale r.base ∧ Etale r₁.base ∧ Etale e.base ∧ Surjective e.base ∧
        h ≫ r = e ≫ ρ ∧ h ≫ r₁ = e ≫ ρ₁ := by
  let F := twoFibreProductStack t t₁
  let f : StackInGroupoids.Hom F (schemeStack T) := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t₁
  let f₁ : StackInGroupoids.Hom F (schemeStack T₁) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t₁
  obtain ⟨V, c, d₁, hcE, hcS, hd₁, hE, -⟩ :=
    exists_fibreProduct_chart t (schemeStack_isDeligneMumford T) hZ t₁ ht₁
  obtain ⟨d, hd, -⟩ := schemeStackHom_representation (c.vcomp f)
  have hdE : Etale d := by
    refine etale_of_isRepresentableWith_etale_schemeStackMap d ?_
    rw [← hd]
    exact hE
  have hsnd : IsRepresentableWith (HoldsViaSome @Etale) f₁ :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := F)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian t t₁)) ht
  have hd₁E : Etale d₁ := by
    refine etale_of_isRepresentableWith_etale_schemeStackMap d₁ ?_
    rw [← hd₁]
    exact compositionRepresentableEtale _ _ hcE hsnd
  obtain ⟨r, r₁, x', e, h, hr, hr₁, he, hs, eq, eq₁⟩ :=
    exists_common_refinement_of_atlas t t₁ c hcE hcS hd hd₁ (@Etale) hdE hd₁E ρ ρ₁
  exact ⟨_, r, r₁, x', e, h, hr, hr₁, he, hs, eq, eq₁⟩

end HodgeAtoms.Stack
