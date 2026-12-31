module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.affine_line_density
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.identity_point
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.rigidity_points
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell

/-!
# Rigidity of maps with a flat parameter

Two maps from a stack to a stack that is separated and representable over a third one are
isomorphic if their composites are, provided that the isomorphism of the composites lifts at the
point of an atlas. If the source is flat over the affine line, it is enough that the isomorphism
lifts where the parameter is invertible.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- A modification from the atlas whose image at the identity point is the value of `σ` has the
values of `σ` as images at all points. -/
private theorem map_app_eq_of_identityPoint {U : Scheme.{u}} {X P Q : SchPseudofunctor.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ X) (l l' : X ⟶ P) (r : P ⟶ Q)
    (σ : l ≫ r ⟶ l' ≫ r) (η : a ≫ l ⟶ a ≫ l')
    (h : (r.app ⟨op U⟩).toFunctor.map ((η.as.app ⟨op U⟩).toNatTrans.app (homPoint (𝟙 U))) =
      (σ.as.app ⟨op U⟩).toNatTrans.app ((a.app ⟨op U⟩).toFunctor.obj (homPoint (𝟙 U))))
    (T : Scheme.{u}) (x : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :
    (r.app ⟨op T⟩).toFunctor.map ((η.as.app ⟨op T⟩).toNatTrans.app x) =
      (σ.as.app ⟨op T⟩).toNatTrans.app ((a.app ⟨op T⟩).toFunctor.obj x) := by
  have key : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) η r =
      (Bicategory.associator (B := SchPseudofunctor.{u}) a l r).hom ≫
        Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) a σ ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) a l' r).inv := by
    refine modification_eq_of_app_identityPoint _ _ ?_
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hx := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x) key
  exact hx.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Let `r : P ⟶ Q` be representable. Two maps `l` and `l'` to `P` are isomorphic if there is an
isomorphism `σ` of their composites with `r` that lifts at the point of an atlas of the source. -/
theorem nonempty_iso_of_lift_at_atlas {S : Scheme.{u}} {X P : StackOver S}
    {Q : StackInGroupoids.{u}} (A : SmoothAtlas X.X.toSchPseudofunctor) (hP : IsAlgebraicStack P.X)
    {K : BaseHomProperty.{u}} (r : StackInGroupoids.Hom P.X Q) (hr : IsRepresentableWith K r)
    (l l' : StackOver.Hom X P)
    (σ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := Q.toSchPseudofunctor)) (l.left.vcomp r) (l'.left.vcomp r))
    (hσ : ∃ θ : (l.left.app ⟨op A.U⟩).toFunctor.obj ((A.map.app ⟨op A.U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) ⟶
        (l'.left.app ⟨op A.U⟩).toFunctor.obj ((A.map.app ⟨op A.U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)),
      (r.app ⟨op A.U⟩).toFunctor.map θ = (σ.hom.as.app ⟨op A.U⟩).toNatTrans.app
        ((A.map.app ⟨op A.U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := P.X.toSchPseudofunctor)) l.left l'.left) := by
  have := P.X.isGroupoid
  obtain ⟨θ, hθ⟩ := hσ
  obtain ⟨η, hη⟩ := exists_modification_app_identityPoint
    (p := A.map.vcomp l.left) (q := A.map.vcomp l'.left) θ
  have key := map_app_eq_of_identityPoint A.map l.left l'.left r σ.hom η
    ((congrArg (r.app ⟨op A.U⟩).toFunctor.map hη).trans hθ)
  obtain ⟨γ, hγ, -⟩ := StacksBridge.modification_unique_of_atlasAgreement A hP l l'
    (A.map.vcomp l'.left) η.as (Pseudofunctor.StrongTrans.Modification.id _)
    (fun T a => inferInstance) (fun T a => inferInstanceAs (IsIso (𝟙 _)))
    (fun {T _ _} e => (l'.left.app ⟨op T⟩).toFunctor.mapIso e)
    (by
      intro T a b e
      refine faithful_of_representable hr _ _ ?_
      refine ((r.app ⟨op T⟩).toFunctor.map_comp _ _).trans ?_
      refine Eq.trans ?_ ((r.app ⟨op T⟩).toFunctor.map_comp _ _).symm
      refine (congrArg (_ ≫ ·) (key T b)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (key T a)).symm
      exact (σ.hom.as.app ⟨op T⟩).toNatTrans.naturality e.hom)
    (by
      intro T a b e
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hi (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsIso (γ.app b).toNatTrans := by
    have hi : ∀ x, IsIso ((γ.app b).toNatTrans.app x) := fun x => hγ b.as.unop x
    exact NatIso.isIso_of_isIso_app (γ.app b).toNatTrans
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (asIso (γ.app b).toNatTrans)) (fun f => γ.naturality f)⟩

/-- A lift of `σ` at the restriction of an object is a lift of the restriction of `σ`. -/
private theorem exists_restricted_lift {X P Q : SchPseudofunctor.{u}}
    (hP : ∀ T, IsGroupoid (P.obj T)) (l l' : X ⟶ P) (r : P ⟶ Q) (σ : l ≫ r ⟶ l' ≫ r)
    {W T : Scheme.{u}} (d : W ⟶ T) (x : X.obj ⟨op T⟩)
    (τ : (l.app ⟨op W⟩).toFunctor.obj ((X.map d.op.toLoc).toFunctor.obj x) ⟶
      (l'.app ⟨op W⟩).toFunctor.obj ((X.map d.op.toLoc).toFunctor.obj x))
    (hτ : (r.app ⟨op W⟩).toFunctor.map τ =
      (σ.as.app ⟨op W⟩).toNatTrans.app ((X.map d.op.toLoc).toFunctor.obj x)) :
    ∃ τ' : (P.map d.op.toLoc).toFunctor.obj ((l.app ⟨op T⟩).toFunctor.obj x) ⟶
        (P.map d.op.toLoc).toFunctor.obj ((l'.app ⟨op T⟩).toFunctor.obj x),
      (r.app ⟨op W⟩).toFunctor.map τ' ≫ (r.naturality d.op.toLoc).hom.toNatTrans.app
          ((l'.app ⟨op T⟩).toFunctor.obj x) =
        (r.naturality d.op.toLoc).hom.toNatTrans.app ((l.app ⟨op T⟩).toFunctor.obj x) ≫
          (Q.map d.op.toLoc).toFunctor.map ((σ.as.app ⟨op T⟩).toNatTrans.app x) := by
  have := hP ⟨op W⟩
  let n := (l.naturality d.op.toLoc).hom.toNatTrans.app x
  let n' := (l'.naturality d.op.toLoc).hom.toNatTrans.app x
  refine ⟨inv n ≫ τ ≫ n', ?_⟩
  have h := modification_naturality_app σ.as d.op.toLoc x
  have h₁ := vcomp_naturality_app_public.{u + 1, u, u + 1} l r d.op.toLoc x
  have h₂ := vcomp_naturality_app_public.{u + 1, u, u + 1} l' r d.op.toLoc x
  have h₃ : (r.app ⟨op W⟩).toFunctor.map τ ≫ (r.app ⟨op W⟩).toFunctor.map n' ≫
      (r.naturality d.op.toLoc).hom.toNatTrans.app ((l'.app ⟨op T⟩).toFunctor.obj x) =
      ((r.app ⟨op W⟩).toFunctor.map n ≫
        (r.naturality d.op.toLoc).hom.toNatTrans.app ((l.app ⟨op T⟩).toFunctor.obj x)) ≫
          (Q.map d.op.toLoc).toFunctor.map ((σ.as.app ⟨op T⟩).toNatTrans.app x) :=
    (congrArg₂ (· ≫ ·) hτ h₂.symm).trans (h.trans (congrArg (· ≫ _) h₁))
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, Category.assoc, Category.assoc,
    IsIso.inv_comp_eq]
  exact h₃.trans (Category.assoc _ _ _)

/-- Let `r : P ⟶ Q` be representable and separated, and let `X` be flat over the affine line over
an affine scheme. Two maps `l` and `l'` from `X` to `P` are isomorphic if there is an isomorphism
`σ` of their composites with `r` that lifts at every point where the parameter is invertible. -/
theorem nonempty_iso_of_flat_parameter {S B : Scheme.{u}} [IsAffine B] {X P : StackOver S}
    {Q : StackInGroupoids.{u}} (A : SmoothAtlas X.X.toSchPseudofunctor)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) A.map) (hP : IsAlgebraicStack P.X)
    (r : StackInGroupoids.Hom P.X Q) (hr : IsRepresentableWith IsSeparatedHom r)
    (t : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (ht : IsFlatMorphismDMStacks t) (l l' : StackOver.Hom X P)
    (σ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := Q.toSchPseudofunctor)) (l.left.vcomp r) (l'.left.vcomp r))
    (hσ : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩)
      (g : T ⟶ ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)).toScheme),
      (t.app ⟨op T⟩).toFunctor.obj x = (show ULift.{u + 1} (Discrete (T ⟶ 𝔸(PUnit.{u + 1}; B)))
        from ⟨⟨g ≫ ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)).ι⟩⟩) →
      ∃ τ : (l.left.app ⟨op T⟩).toFunctor.obj x ⟶ (l'.left.app ⟨op T⟩).toFunctor.obj x,
        (r.app ⟨op T⟩).toFunctor.map τ = (σ.hom.as.app ⟨op T⟩).toNatTrans.app x) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := P.X.toSchPseudofunctor)) l.left l'.left) := by
  let O := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
  obtain ⟨f, hf⟩ : ∃ f : A.U ⟶ 𝔸(PUnit.{u + 1}; B), A.map.vcomp t = schemeStackMap f :=
    ⟨_, delta_flat_strongTrans_eq_schemeStackMap (A.map.vcomp t)⟩
  have : Flat f := flat_of_isFlatMorphismDMStacks t ht A.map hA A.isSurjective f hf
  have := isSchemeTheoreticallyDominant_preimage_basicOpen_coord f
  let d := (f ⁻¹ᵁ O).ι
  let x₀ := (A.map.app ⟨op A.U⟩).toFunctor.obj (homPoint (𝟙 A.U))
  have hpt : (t.app ⟨op (f ⁻¹ᵁ O).toScheme⟩).toFunctor.obj
      ((X.X.toSchPseudofunctor.map d.op.toLoc).toFunctor.obj x₀) =
      (show ULift.{u + 1} (Discrete ((f ⁻¹ᵁ O).toScheme ⟶ 𝔸(PUnit.{u + 1}; B))) from
        ⟨⟨(f ∣_ O) ≫ O.ι⟩⟩) := by
    have h₁ : (t.app ⟨op A.U⟩).toFunctor.obj x₀ =
        (show ULift.{u + 1} (Discrete (A.U ⟶ 𝔸(PUnit.{u + 1}; B))) from ⟨⟨𝟙 _ ≫ f⟩⟩) :=
      congrArg (fun k : StackInGroupoids.Hom (schemeStack A.U) (schemeStack 𝔸(PUnit.{u + 1}; B)) =>
        (k.app ⟨op A.U⟩).toFunctor.obj (homPoint (𝟙 A.U))) hf
    have h₂ := (t.naturality d.op.toLoc).hom.toNatTrans.app x₀
    refine (ULift.ext (Discrete.ext (Discrete.eq_of_hom h₂))).trans ?_
    refine (congrArg ((schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor.map
      d.op.toLoc).toFunctor.obj h₁).trans ?_
    refine ULift.ext (Discrete.ext ?_)
    change d ≫ 𝟙 _ ≫ f = (f ∣_ O) ≫ O.ι
    rw [Category.id_comp, morphismRestrict_ι]
  obtain ⟨τ, hτ⟩ := hσ _ _ (f ∣_ O) hpt
  obtain ⟨τ', hτ'⟩ := exists_restricted_lift (fun T => P.X.isGroupoid T.as.unop) l.left l'.left r
    σ.hom d x₀ τ hτ
  exact nonempty_iso_of_lift_at_atlas A hP r hr l l' σ
    (exists_map_eq_of_isSchemeTheoreticallyDominant r hr d _ _ _ τ' hτ')

end HodgeAtoms.Stack
