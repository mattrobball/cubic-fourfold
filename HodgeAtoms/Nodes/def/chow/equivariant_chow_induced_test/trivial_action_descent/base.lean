module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_descend_hom
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import HodgeAtoms.Nodes.«def».stack_layer.torsor_evaluation_nat_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.action_label_invariant_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))

lemma id_toPseudofunctor'_isoMapOfCommSq_app_local
    {X₁ X₂ Y₁ Y₂ : LocallyDiscrete Cat.{u + 1, u + 1}}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂}
    (sq : CommSq t l r b) (z : X₁.as) :
    (((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.isoMapOfCommSq sq).hom.toNatTrans.app z) =
      eqToHom (by
        have h : t.as ≫ r.as = l.as ≫ b.as := congrArg (fun k : X₁ ⟶ Y₂ => k.as) sq.w
        exact congrArg (fun (G : X₁.as ⟶ Y₂.as) => G.toFunctor.obj z) h) := by
  have h : t ≫ r = l ≫ b := sq.w
  unfold Pseudofunctor.isoMapOfCommSq Pseudofunctor.mapComp'
  have htr : ∀ {φ : X₁ ⟶ Y₂} (hφ : l ≫ b = φ),
      (eqToIso (congrArg (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.map hφ.symm)).hom.toNatTrans.app z =
        eqToHom (by subst hφ; rfl) := by
    rintro φ rfl; rfl
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, htr h.symm]
  erw [Category.id_comp, Category.comp_id]

private lemma coGrothendieck_map_mapNatTrans_id {C : Type*} [Category* C]
    (K : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}) :
    Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans (𝟙 K)) =
      𝟭 (K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').CoGrothendieck := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {x y} f => ?_)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change f.fiber ≫ (((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans (𝟙 K)).naturality
      f.base.op.toLoc).hom.toNatTrans.app y.fiber = f.fiber ≫ 𝟙 _
  rw [Pseudofunctor.mapNatTrans_naturality]
  erw [id_toPseudofunctor'_isoMapOfCommSq_app_local]
  simp only [eqToHom_refl, Category.comp_id]
  exact Category.comp_id f.fiber

/-- Postcomposition with the identity equivariant map on `StackActionQuotientTotal` is the
identity functor. -/
theorem stackActionQuotientTotalMap_id_eq
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    stackActionQuotientTotalMap G (𝟙 A.action) = 𝟭 (StackActionQuotientTotal G A) := by
  have hnat : Functor.whiskerLeft (torsorTotalSpace G).op
      (coherentEquivariantMapsFunctorMap G (𝟙 A.action)) = 𝟙 _ := by
    apply NatTrans.ext
    funext Q
    rw [Functor.whiskerLeft_app, coherentEquivariantMapsFunctorMap_app]
    apply Cat.Hom.ext
    change coherentEquivariantMapsPostcomp G (𝟙 A.action) _ = 𝟭 _
    apply eq_of_comp_fiberInclusion
    change Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight _ _ _).obj
      (Pseudofunctor.Grothendieck.map (𝟙 A.action)) = _
    rw [Pseudofunctor.Grothendieck.map_id_eq]
    rfl
  unfold stackActionQuotientTotalMap
  rw [hnat]
  exact coGrothendieck_map_mapNatTrans_id _

private lemma grothendieckPrecomp_id_heq {C : Type*} [Category* C]
    (P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (hcomp : (𝟭 C).toPseudofunctor.comp P = P) :
    HEq (grothendieckPrecomp (𝟭 C) P) (𝟭 (Pseudofunctor.Grothendieck P)) := by
  have hstep : ∀ (P' : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (hP' : P' = P)
      (G' : Pseudofunctor.Grothendieck P' ⥤ Pseudofunctor.Grothendieck P),
      (∀ x, (G'.obj x).base = x.base ∧ HEq (G'.obj x).fiber x.fiber) →
      (∀ {x y} (f : x ⟶ y), HEq (G'.map f).base f.base ∧ HEq (G'.map f).fiber f.fiber) →
      HEq G' (𝟭 (Pseudofunctor.Grothendieck P)) := by
    rintro P' rfl G' ho hm
    apply heq_of_eq
    refine CategoryTheory.Functor.ext (fun x => Pseudofunctor.Grothendieck.ext (ho x).1 (ho x).2)
      (fun {x y} f => ?_)
    have hox : G'.obj x = x := Pseudofunctor.Grothendieck.ext (ho x).1 (ho x).2
    have hoy : G'.obj y = y := Pseudofunctor.Grothendieck.ext (ho y).1 (ho y).2
    have h1 : ∀ {a b a' b' : Pseudofunctor.Grothendieck P'} (ea : a = a') (eb : b = b')
        (u : a ⟶ b) (v : a' ⟶ b'), HEq u.base v.base → HEq u.fiber v.fiber →
        u = eqToHom ea ≫ v ≫ eqToHom eb.symm := by
      rintro a b _ _ rfl rfl u v hub huf
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rcases u with ⟨ub, uf⟩
      rcases v with ⟨vb, vf⟩
      dsimp only at hub huf ⊢
      have hb : ub = vb := eq_of_heq hub
      subst vb
      have hf : uf = vf := eq_of_heq huf
      subst vf
      rfl
    exact h1 hox hoy (G'.map f) f (hm f).1 (hm f).2
  exact hstep _ hcomp (grothendieckPrecomp (𝟭 C) P)
    (fun _ => ⟨rfl, HEq.rfl⟩) (fun _ => ⟨HEq.rfl, HEq.rfl⟩)

lemma trivialAction_restrictId_K_heq (Z : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj G) Z.val
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
    HEq (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action ⋙ K) K := by
  let A := trivialCoherentAction (yonedaGrp.obj G) Z.val
  let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
  have hK_eq : ∀ (ρ : yonedaGrp.obj G ⟶ yonedaGrp.obj G) (hρ : ρ = 𝟙 _),
      HEq (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action ⋙ K) K := by
    rintro ρ rfl
    have hB : A.restrictGroup (𝟙 (yonedaGrp.obj G)) = A :=
      trivialCoherentAction_restrictGroup (𝟙 (yonedaGrp.obj G)) Z.val
    have hwh : Functor.whiskerRight (𝟙 (yonedaGrp.obj G))
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat) = 𝟙 _ := by
      apply NatTrans.ext
      funext U
      simp
    have hmap : Grothendieck.map (Functor.whiskerRight (𝟙 (yonedaGrp.obj G))
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) = 𝟭 _ := by
      rw [hwh]
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {a b} f => ?_)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      refine Grothendieck.ext _ _ rfl ?_
      simp
    have hstep : ∀ (J : _ ⥤ _) (hJ : J = 𝟭 _),
        HEq (grothendieckPrecomp J A.action ⋙ K) K := by
      rintro J rfl
      have hcomp : (𝟭 _).toPseudofunctor.comp A.action = A.action := by
        have : A.restrictGroup (𝟙 (yonedaGrp.obj G)) = A := hB
        simpa only [CoherentGroupPresheafAction.restrictGroup, hmap] using
          congrArg CoherentGroupPresheafAction.action this
      have hstep2 : ∀ (P' : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1})
          (hP' : P' = A.action)
          (G' : P'.Grothendieck ⥤ A.action.Grothendieck)
          (hG' : HEq G' (𝟭 A.action.Grothendieck)),
          HEq (G' ⋙ K) K := by
        rintro P' rfl G' hG'
        rw [eq_of_heq hG']
        rfl
      exact hstep2 _ hcomp (grothendieckPrecomp (𝟭 _) A.action)
        (grothendieckPrecomp_id_heq A.action hcomp)
    exact hstep _ hmap
  exact hK_eq (yonedaGrp.map (𝟙 G)) (yonedaGrp.map_id G)

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The descended morphism from the slice presentation of `[Z/G]` for the trivial `G`-action
back to `Z`. -/
def trivialActionDescentSlice (Z : FppfSliceStack S) :
    (stackActionQuotientSlicePresentation G Z
      (trivialCoherentAction (yonedaGrp.obj G) Z.val)).1 ⟶ Z.val :=
  (congrArg (fun B => (stackActionQuotientSlicePresentation G Z B).1 ⟶ Z.val)
    (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Z.val)).mp
    (torsorQuotientCoconeDescentMap (𝟙 G) Z Z
      (trivialCoherentAction (yonedaGrp.obj G) Z.val) (𝟙 _))

/-- Unfolding equation for `trivialActionDescentSlice`. -/
theorem trivialActionDescentSlice_eq (Z : FppfSliceStack S) :
    trivialActionDescentSlice G Z =
      (congrArg (fun B => (stackActionQuotientSlicePresentation G Z B).1 ⟶ Z.val)
        (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Z.val)).mp
        (torsorQuotientCoconeDescentMap (𝟙 G) Z Z
          (trivialCoherentAction (yonedaGrp.obj G) Z.val) (𝟙 _)) := by
  rfl

/-- The quotient slice presentation used by the trivial-action descent functor. -/
abbrev trivialActionDescentPresentation (Z : FppfSliceStack S) :=
  stackActionQuotientSlicePresentation G Z (trivialCoherentAction (yonedaGrp.obj G) Z.val)

/-- The descended functor from the total category of `[Z/G]` for the trivial `G`-action to the
total category of `Z`. An `abbrev` so that importers can unfold it by defeq. -/
abbrev trivialActionDescentTotal (Z : FppfSliceStack S) :
    StackActionQuotientTotal G (trivialCoherentAction (yonedaGrp.obj G) Z.val) ⥤
      Z.val.CoGrothendieck :=
  (trivialActionDescentPresentation G Z).2.val.inverse ⋙
    Pseudofunctor.CoGrothendieck.map (trivialActionDescentSlice G Z)

/-- The canonical isomorphism comparing the base projection of `trivialActionDescentTotal` with
`stackActionQuotientProjection`. -/
def trivialActionDescentTotalOver (Z : FppfSliceStack S) :
    trivialActionDescentTotal G Z ⋙ Pseudofunctor.CoGrothendieck.forget Z.val ≅
      stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) Z.val) :=
  let P := trivialActionDescentPresentation G Z
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft P.2.val.inverse
      (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_forget (trivialActionDescentSlice G Z))) ≪≫
    Functor.isoWhiskerLeft P.2.val.inverse (eqToIso P.2.property.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight P.2.val.counitIso
      (stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) Z.val)) ≪≫
    Functor.leftUnitor _

/-- Component formula for the canonical base-projection comparison of
`trivialActionDescentTotal`. -/
theorem trivialActionDescentOver_hom_app (Z : FppfSliceStack S)
    (w : StackActionQuotientTotal G (trivialCoherentAction (yonedaGrp.obj G) Z.val)) :
    (trivialActionDescentTotalOver G Z).hom.app w =
      eqToHom (Functor.congr_obj
        (trivialActionDescentPresentation G Z).2.property
        ((trivialActionDescentPresentation G Z).2.val.inverse.obj w)).symm ≫
        ((trivialActionDescentPresentation G Z).2.val.counitIso.hom.app w).base.base := by
  dsimp only [trivialActionDescentTotalOver]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToIso.hom, eqToHom_app, Category.id_comp]
  rfl

end HodgeAtoms.Stack
