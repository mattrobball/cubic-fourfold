module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-! # An equivariant map of stacks is the pullback of the map of action quotients

For an equivariant map `X ⟶ Y` of stacks with an action of a flat affine group scheme `G` of finite
presentation, the square with corners `X`, `[X/G]`, `Y` and `[Y/G]` is 2-Cartesian. -/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

section Abstract

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {EF : Type u₁} {EY : Type u₂} {EP : Type u₃} {EH : Type u₄} {D : Type u₅} {B : Type u₆}
  [Category.{v₁} EF] [Category.{v₂} EY] [Category.{v₃} EP] [Category.{v₄} EH]
  [Category.{v₅} D] [Category.{v₆} B]

/-- Two functors that are cartesian over a functor of bases, commuting with a functor between their
targets up to an isomorphism over the base, form a 2-pullback square. -/
private theorem cartesian_square_of_cartesian_functors (Φ : EF ⥤ EP) (Φ' : EY ⥤ EH) (Q : EP ⥤ EH)
    (p : EF ⥤ EY) (πF : EF ⥤ D) (πY : EY ⥤ D) (ρP : EP ⥤ B) (ρH : EH ⥤ B) (τ : D ⥤ B)
    (hΦ : Φ ⋙ ρP = πF ⋙ τ) (hΦ' : Φ' ⋙ ρH = πY ⋙ τ) (hQ : Q ⋙ ρH = ρP) (hp : p ⋙ πY = πF)
    (N : Φ ⋙ Q ≅ p ⋙ Φ') (hN : ∀ z, ∃ h, ρH.map (N.hom.app z) = eqToHom h)
    (full : ∀ {z z' : EF} (n : Φ.obj z ⟶ Φ.obj z') (g : πF.obj z ⟶ πF.obj z'),
      ρP.map n ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ τ.map g → ∃! h : z ⟶ z', πF.map h = g ∧ Φ.map h = n)
    (full' : ∀ {z z' : EY} (n : Φ'.obj z ⟶ Φ'.obj z') (g : πY.obj z ⟶ πY.obj z'),
      ρH.map n ≫ eqToHom (Functor.congr_obj hΦ' z') =
        eqToHom (Functor.congr_obj hΦ' z) ≫ τ.map g → ∃! h : z ⟶ z', πY.map h = g ∧ Φ'.map h = n)
    (ess : ∀ (y : EP) (U : D) (ζ : ρP.obj y ≅ τ.obj U), ∃ (z : EF) (hz : πF.obj z = U)
      (k : y ≅ Φ.obj z),
        ρP.map k.hom ≫ eqToHom (Functor.congr_obj hΦ z) ≫ τ.map (eqToHom hz) = ζ.hom)
    (iso : ∀ {c c' : EY} (l : c ⟶ c'), IsIso (πY.map l) → IsIso l) :
    (∀ {x y : EF} (n : Φ.obj x ⟶ Φ.obj y) (g : p.obj x ⟶ p.obj y),
      Q.map n ≫ N.hom.app y = N.hom.app x ≫ Φ'.map g →
        ∃! h : x ⟶ y, Φ.map h = n ∧ p.map h = g) ∧
      ∀ (y : EP) (c : EY) (ζ : Q.obj y ≅ Φ'.obj c), ∃ (z : EF) (k : y ≅ Φ.obj z)
        (l : c ≅ p.obj z), Q.map k.hom ≫ N.hom.app z = ζ.hom ≫ Φ'.map l.hom := by
  refine ⟨fun {x y} n g hn => ?_, fun y c ζ => ?_⟩
  · have e : HEq (ρP.map n) (τ.map (πY.map g)) := by
      obtain ⟨hx, ex⟩ := hN x
      obtain ⟨hy, ey⟩ := hN y
      have h := congrArg ρH.map hn
      rw [ρH.map_comp, ρH.map_comp, ex, ey] at h
      exact (Functor.hcongr_hom hQ n).symm.trans ((comp_eqToHom_heq _ _).symm.trans
        ((heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans (Functor.hcongr_hom hΦ' g))))
    let g₀ : πF.obj x ⟶ πF.obj y :=
      eqToHom (Functor.congr_obj hp x).symm ≫ πY.map g ≫ eqToHom (Functor.congr_obj hp y)
    have key : ρP.map n ≫ eqToHom (Functor.congr_obj hΦ y) =
        eqToHom (Functor.congr_obj hΦ x) ≫ τ.map g₀ := by
      simp only [g₀, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc]
      apply eq_of_heq
      refine (comp_eqToHom_heq _ _).trans (e.trans ?_)
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    obtain ⟨h, ⟨hb, hm⟩, hu⟩ := full n g₀ key
    have hpb : ∀ h' : x ⟶ y, πY.map (p.map h') =
        eqToHom (Functor.congr_obj hp x) ≫ πF.map h' ≫ eqToHom (Functor.congr_obj hp y).symm :=
      fun h' => Functor.congr_hom hp h'
    have hg : p.map h = g := by
      have compat : ρH.map (Φ'.map g) ≫ eqToHom (Functor.congr_obj hΦ' (p.obj y)) =
          eqToHom (Functor.congr_obj hΦ' (p.obj x)) ≫ τ.map (πY.map g) := by
        have c : ρH.map (Φ'.map g) = eqToHom (Functor.congr_obj hΦ' (p.obj x)) ≫
            τ.map (πY.map g) ≫ eqToHom (Functor.congr_obj hΦ' (p.obj y)).symm :=
          Functor.congr_hom hΦ' g
        rw [c]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      refine (full' (Φ'.map g) (πY.map g) compat).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · rw [hpb, hb]
        simp only [g₀, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
          eqToHom_trans_assoc, Category.id_comp]
      · have nat : Q.map (Φ.map h) ≫ N.hom.app y = N.hom.app x ≫ Φ'.map (p.map h) :=
          N.hom.naturality h
        rw [hm, hn] at nat
        exact ((cancel_epi (N.hom.app x)).mp nat).symm
    refine ⟨h, ⟨hm, hg⟩, fun h' hh' => hu h' ⟨?_, hh'.1⟩⟩
    have c := hpb h'
    rw [hh'.2] at c
    simp only [g₀, c, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp]
  · let ζ₀ : ρP.obj y ≅ τ.obj (πY.obj c) := eqToIso (Functor.congr_obj hQ y).symm ≪≫
      ρH.mapIso ζ ≪≫ eqToIso (Functor.congr_obj hΦ' c)
    obtain ⟨z, hz, k, hk⟩ := ess y (πY.obj c) ζ₀
    have e : HEq (ρP.map k.hom) (ρH.map ζ.hom) := by
      have hk' : ρP.map k.hom ≫ eqToHom (Functor.congr_obj hΦ z) ≫ τ.map (eqToHom hz) =
          eqToHom (Functor.congr_obj hQ y).symm ≫ ρH.map ζ.hom ≫
            eqToHom (Functor.congr_obj hΦ' c) := hk
      rw [eqToHom_map, eqToHom_trans] at hk'
      exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq hk').trans
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))
    have w : ρH.obj (Φ'.obj c) = ρH.obj (Q.obj (Φ.obj z)) :=
      (Functor.congr_obj hΦ' c).trans ((congrArg τ.obj hz.symm).trans
        ((Functor.congr_obj hΦ z).symm.trans (Functor.congr_obj hQ _).symm))
    have hkq : ρH.map (Q.map k.hom) = ρH.map ζ.hom ≫ eqToHom w :=
      eq_of_heq (((Functor.hcongr_hom hQ k.hom).trans e).trans (comp_eqToHom_heq _ _).symm)
    let n' : Φ'.obj c ⟶ Φ'.obj (p.obj z) := ζ.inv ≫ Q.map k.hom ≫ N.hom.app z
    let g₁ : πY.obj c ⟶ πY.obj (p.obj z) := eqToHom (hz.symm.trans (Functor.congr_obj hp z).symm)
    have compat : ρH.map n' ≫ eqToHom (Functor.congr_obj hΦ' (p.obj z)) =
        eqToHom (Functor.congr_obj hΦ' c) ≫ τ.map g₁ := by
      obtain ⟨hz', ez⟩ := hN z
      have hn' : ∃ h, ρH.map n' = eqToHom h := by
        refine ⟨w.trans hz', ?_⟩
        dsimp only [n']
        rw [ρH.map_comp, ρH.map_comp, hkq, ez, Category.assoc, ← ρH.map_comp_assoc,
          ζ.inv_hom_id, ρH.map_id, Category.id_comp, eqToHom_trans]
      obtain ⟨_, en⟩ := hn'
      simp only [en, g₁, eqToHom_map, eqToHom_trans]
    obtain ⟨l, ⟨hlb, hlm⟩, -⟩ := full' n' g₁ compat
    have : IsIso l := iso l (by rw [hlb]; dsimp only [g₁]; infer_instance)
    refine ⟨z, k, asIso l, ?_⟩
    rw [asIso_hom, hlm]
    exact (ζ.hom_inv_id_assoc _).symm

end Abstract

variable {S : Scheme.{u}}

/-- A comparison through an equivalence: pasting with a lift through its inverse gives a
comparison of the composites, which is over the base if the two data are. -/
private theorem exists_comparison_through_equivalence {C₁ C₂ M C₄ N C₆ B : Type*} [Category* C₁]
    [Category* C₂] [Category* M] [Category* C₄] [Category* N] [Category* C₆] [Category* B]
    (L : C₁ ⥤ C₂) (cQ : C₂ ⥤ M) (cP : C₁ ⥤ C₄) (T : C₄ ⥤ M) (E : M ≌ N) (P : C₄ ⥤ C₆)
    (m : C₆ ⥤ N) (e₁ : L ⋙ cQ ≅ cP ⋙ T) (s : T ≅ (P ⋙ m) ⋙ E.inverse) (pN : M ⥤ B) (q : N ⥤ B)
    (h : E.functor ⋙ q = pN) (h₁ : ∀ x, ∃ h, pN.map (e₁.hom.app x) = eqToHom h)
    (hs : ∀ z, ∃ (a : pN.obj (E.inverse.obj ((P ⋙ m).obj z)) =
          q.obj (E.functor.obj (E.inverse.obj ((P ⋙ m).obj z))))
        (b : pN.obj (T.obj z) = q.obj ((P ⋙ m).obj z)),
      pN.map (s.hom.app z) ≫ eqToHom a ≫ q.map (E.counitIso.hom.app ((P ⋙ m).obj z)) =
        eqToHom b) :
    ∃ e : L ⋙ (cQ ⋙ E.functor) ≅ (cP ⋙ P) ⋙ m, ∀ x, ∃ h, q.map (e.hom.app x) = eqToHom h := by
  subst h
  let s' : T ⋙ E.functor ≅ P ⋙ m := isoWhiskerRight s E.functor ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (P ⋙ m) E.counitIso ≪≫ (P ⋙ m).rightUnitor
  have hs' : ∀ z, s'.hom.app z =
      E.functor.map (s.hom.app z) ≫ E.counitIso.hom.app ((P ⋙ m).obj z) := fun z => by
    simp [s']
  refine ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e₁ E.functor ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft cP s' ≪≫ (Functor.associator _ _ _).symm,
    fun x => ?_⟩
  obtain ⟨_, k₁⟩ := h₁ x
  obtain ⟨_, _, k₂⟩ := hs (cP.obj x)
  have k₁' : q.map (E.functor.map (e₁.hom.app x)) = eqToHom (by assumption) := k₁
  have k₂' : ∃ h, q.map (s'.hom.app (cP.obj x)) = eqToHom h := by
    rw [hs', q.map_comp]
    rw [eqToHom_refl, Category.id_comp] at k₂
    exact ⟨_, k₂⟩
  obtain ⟨_, k₂'⟩ := k₂'
  have hx : ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e₁ E.functor ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft cP s' ≪≫ (Functor.associator _ _ _).symm).hom.app x
        = E.functor.map (e₁.hom.app x) ≫ s'.hom.app (cP.obj x) := by
    simp
  refine ⟨?_, ?_⟩
  swap
  · rw [hx, q.map_comp, k₁', k₂', eqToHom_trans]

/-- A morphism of a total category with groupoid fibres is an isomorphism if its base is. -/
private theorem isIso_of_isIso_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) {x y : F.CoGrothendieck} (l : x ⟶ y)
    (h : IsIso ((Pseudofunctor.CoGrothendieck.forget F).map l)) : IsIso l := by
  have : ∀ c, IsGroupoid (F.obj c) := fun c => hF c.as
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (Pseudofunctor.CoGrothendieck.forget F)
    ((Pseudofunctor.CoGrothendieck.forget F).map l) l

/-- Cancelling the trailing identification in a composite equal to the identity. -/
private theorem eq_eqToHom_of_comp_eq_id {C : Type*} [Category* C] {W X₁ X₂ X₃ : C} (u : W ⟶ X₁)
    (e₁ : X₁ = X₂) (v : X₂ ⟶ X₃) (e₂ : X₃ = W)
    (h : u ≫ 𝟙 X₁ ≫ (eqToHom e₁ ≫ v ≫ 𝟙 X₃) ≫ eqToHom e₂ = 𝟙 W) (a : X₁ = X₂)
    (b : W = X₃) : u ≫ eqToHom a ≫ v = eqToHom b := by
  subst e₂ e₁
  simpa using h

/-- The slice presentation of equivariant postcomposition lifts it through the presentations,
up to an isomorphism over the base. -/
private theorem exists_sliceMap_lift (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ s : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ≅
        ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
          stackActionQuotientTotalMap G f) ⋙
            (stackActionQuotientSlicePresentation G Y D).2.val.inverse,
      ∀ z, ∃ (a : (Pseudofunctor.CoGrothendieck.forget
              (stackActionQuotientSlicePresentation G Y D).1).obj
            ((stackActionQuotientSlicePresentation G Y D).2.val.inverse.obj
              (((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
                stackActionQuotientTotalMap G f).obj z)) =
          (stackActionQuotientProjection G D).obj
            ((stackActionQuotientSlicePresentation G Y D).2.val.functor.obj
              ((stackActionQuotientSlicePresentation G Y D).2.val.inverse.obj
                (((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
                  stackActionQuotientTotalMap G f).obj z))))
        (b : (Pseudofunctor.CoGrothendieck.forget
              (stackActionQuotientSlicePresentation G Y D).1).obj
            ((Pseudofunctor.CoGrothendieck.map
              (stackActionQuotientSliceMap G X Y A D f)).obj z) =
          (stackActionQuotientProjection G D).obj
            (((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
              stackActionQuotientTotalMap G f).obj z)),
        (Pseudofunctor.CoGrothendieck.forget
            (stackActionQuotientSlicePresentation G Y D).1).map (s.hom.app z) ≫ eqToHom a ≫
          (stackActionQuotientProjection G D).map
            ((stackActionQuotientSlicePresentation G Y D).2.val.counitIso.hom.app
              (((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
                stackActionQuotientTotalMap G f).obj z)) = eqToHom b := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y D
  have hQ := stackActionQuotient_isStack G Y D Q.1 Q.2.val Q.2.property
  let q := stackActionQuotientProjection G D
  let m := stackActionQuotientTotalMap G f
  let fM := (P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse
  let inverseOver : Q.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅ q :=
    isoWhiskerLeft Q.2.val.inverse (eqToIso Q.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight Q.2.val.counitIso q ≪≫
      Functor.leftUnitor q
  let overM : fM ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅
      Pseudofunctor.CoGrothendieck.forget P.1 :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (P.2.val.functor ⋙ m) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G f)).trans
          P.2.property))
  obtain ⟨esMap, hM⟩ : ∃ esMap : Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientSliceMap G X Y A D f) ≅ fM,
      ∀ z, (Pseudofunctor.CoGrothendieck.forget Q.1).map (esMap.hom.app z) ≫
        overM.hom.app z = 𝟙 z.base :=
    Classical.choose_spec (strongTrans_of_fibredFunctor hQ.1 fM overM)
  refine ⟨esMap, fun z => ?_⟩
  have hz := hM z
  simp only [overM, inverseOver, Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom,
    isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.leftUnitor_hom_app, Iso.symm_hom, eqToIso.hom,
    eqToHom_app, Category.id_comp] at hz
  exact ⟨(Functor.congr_obj Q.2.property _).symm, (Functor.congr_obj
      ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G f)).trans
        P.2.property) z).symm,
    eq_eqToHom_of_comp_eq_id _ _ _ _ hz _ _⟩

/-- The comparison of a map of bundled quotients with equivariant postcomposition on torsors, over
the slice presentations. -/
theorem exists_quotientMap_comparison (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientMap G X Y A D f).left ⋙
          (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
            (stackActionQuotientSlicePresentation G Y D).2.val.functor) ≅
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
          (stackActionQuotientSlicePresentation G X A).2.val.functor) ⋙
            stackActionQuotientTotalMap G f,
      ∀ x, ∃ h, (stackActionQuotientProjection G D).map (e.hom.app x) = eqToHom h := by
  obtain ⟨s, hs⟩ := exists_sliceMap_lift G X Y A D f
  have hP := stackActionQuotient_isStack G X A _ (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  have hQ := stackActionQuotient_isStack G Y D _ (stackActionQuotientSlicePresentation G Y D).2.val
    (stackActionQuotientSlicePresentation G Y D).2.property
  obtain ⟨e₁, h₁⟩ : ∃ e₁ : Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientMap G X Y A D f).left ⋙
          sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ≅
        sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
          Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f),
      ∀ x, (Pseudofunctor.CoGrothendieck.forget
          (stackActionQuotientSlicePresentation G Y D).1).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation G X A).1).obj x).base) (e₁.hom.app x) :=
    ⟨StackOver.ofSliceMapComparison hP.1 hQ.1 hP.2 hQ.2
        (stackActionQuotientSliceMap G X Y A D f),
      StackOver.ofSliceMapComparison_vertical hP.1 hQ.1 hP.2 hQ.2
        (stackActionQuotientSliceMap G X Y A D f)⟩
  refine exists_comparison_through_equivalence _
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1) _
    (stackActionQuotientSlicePresentation G Y D).2.val
    (stackActionQuotientSlicePresentation G X A).2.val.functor (stackActionQuotientTotalMap G f)
    e₁ s (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G Y D).1)
    (stackActionQuotientProjection G D) (stackActionQuotientSlicePresentation G Y D).2.property
    (fun x => ?_) hs
  have := h₁ x
  have l := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget
      (stackActionQuotientSlicePresentation G Y D).1)
    (𝟙 ((sliceExtensionTotalComparison
      (stackActionQuotientSlicePresentation G X A).1).obj x).base) (e₁.hom.app x)
  rw [Category.id_comp, eqToHom_trans] at l
  exact ⟨_, l⟩

/-- Over every object of a category over `Sch/S` there is a cover of type `Q` along which its
pullbacks come from a functor `Φ'`; then a morphism of stacks presented compatibly with `Φ'` lifts
every object after a base change of type `Q`. -/
private theorem exists_local_lift_of_cover {M N : Type*} [Category* M] [Category* N]
    (p : M ⥤ Over S) (Yf H : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hH : ∀ T, IsGroupoid (H.obj ⟨op T⟩)) (t : Yf ⟶ H)
    (cY : Yf.CoGrothendieck ⥤ N) [cY.EssSurj]
    (cH : H.CoGrothendieck ⥤ M) [cH.Full]
    (hcH : cH ⋙ (p ⋙ Over.forget S) = Pseudofunctor.CoGrothendieck.forget H)
    (Φ' : N ⥤ M) (et : Pseudofunctor.CoGrothendieck.map t ⋙ cH ≅ cY ⋙ Φ')
    (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso]
    (cover : ∀ y : M, ∃ (E : Over S) (π : E ⟶ p.obj y), Q π.left ∧
      ∀ (y' : M) (n : y' ⟶ y) (l : p.obj y' ⟶ E), l ≫ π = p.map n →
        ∃ z : N, Nonempty (y' ≅ Φ'.obj z))
    (T : Scheme.{u}) (b : H.obj ⟨op T⟩) :
    ∃ (W : Scheme.{u}) (g : W ⟶ T), Q g ∧
      ∃ y : Yf.obj ⟨op W⟩,
        Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅ (H.map g.op.toLoc).toFunctor.obj b) := by
  let x : H.CoGrothendieck := ⟨T, b⟩
  obtain ⟨E, π, hπ, hlift⟩ := cover (cH.obj x)
  have hU : (p.obj (cH.obj x)).left = T := Functor.congr_obj hcH x
  let g : E.left ⟶ T := π.left ≫ eqToHom hU
  let x' : H.CoGrothendieck := ⟨E.left, (H.map g.op.toLoc).toFunctor.obj b⟩
  let n₀ : x' ⟶ x := ⟨g, 𝟙 _⟩
  have hU' : (p.obj (cH.obj x')).left = E.left := Functor.congr_obj hcH x'
  have hn : (p.map (cH.map n₀)).left = eqToHom hU' ≫ g ≫ eqToHom hU.symm :=
    Functor.congr_hom hcH n₀
  have hn' : (p.map (cH.map n₀)).left = eqToHom hU' ≫ π.left := by
    rw [hn]
    simp [g]
  let l : p.obj (cH.obj x') ⟶ E := Over.homMk (eqToHom hU') (by
    rw [← Over.w (p.map (cH.map n₀)), hn', Category.assoc, Over.w π])
  obtain ⟨z, ⟨k⟩⟩ := hlift (cH.obj x') (cH.map n₀) l (Over.OverMorphism.ext hn'.symm)
  let w := cY.objPreimage z
  let α : cH.obj ((Pseudofunctor.CoGrothendieck.map t).obj w) ≅ cH.obj x' :=
    et.app w ≪≫ Φ'.mapIso (cY.objObjPreimageIso z) ≪≫ k.symm
  let m := cH.preimage (α.hom ≫ cH.map n₀)
  have hm : cH.map m = α.hom ≫ cH.map n₀ := cH.map_preimage _
  obtain ⟨a, c, ha, hc, h⟩ : ∃ (a : w.base ⟶ E.left) (c : (p.obj (cH.obj x)).left ⟶ T)
      (_ : IsIso a) (_ : IsIso c), m.base = a ≫ π.left ≫ c := by
    have h1 : (p.map (cH.map m)).left =
        eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)) ≫ m.base ≫
          eqToHom hU.symm := Functor.congr_hom hcH m
    have h : m.base =
        eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)).symm ≫
          (p.map (cH.map m)).left ≫ eqToHom hU := by
      rw [h1]
      simp
    have : IsIso (p.map α.hom).left :=
      inferInstanceAs (IsIso ((p ⋙ Over.forget S).map α.hom))
    refine ⟨eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)).symm ≫
      (p.map α.hom).left ≫ eqToHom hU', eqToHom hU, inferInstance, inferInstance, ?_⟩
    rw [h, hm, p.map_comp, Over.comp_left, hn']
    simp only [Category.assoc]
  have := hH w.base
  have : IsIso m.fiber := IsGroupoid.all_isIso _
  refine ⟨w.base, m.base, ?_, w.fiber, ⟨asIso m.fiber⟩⟩
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso Q _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso Q _ _).2 hπ)

/-- A pullback of an object of the action quotient whose base factors through the total space of
the torsor has a trivial underlying torsor. -/
private theorem nonempty_trivialTorsor_of_factor (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (y y' : StackActionQuotientTotal G D) (n : y' ⟶ y)
    (l : (stackActionQuotientProjection G D).obj y' ⟶ y.base.fiber.E)
    (hl : l ≫ y.base.fiber.π = (stackActionQuotientProjection G D).map n) :
    Nonempty (y'.base ≅
      (trivialTorsorFunctor G).obj ((stackActionQuotientProjection G D).obj y')) := by
  let Q := y.base.fiber
  let Q' := y'.base.fiber
  let m : QuotientStackHom Q' (HodgeAtoms.Stack.QuotientStack.pullbackObj n.base.base Q) :=
    n.base.fiber
  have := m.isIso
  have e : inv m.u ≫ Q'.π = Limits.pullback.snd Q.π n.base.base :=
    (IsIso.inv_comp_eq m.u).2 m.overT.symm
  have hs : (Limits.pullback.lift l (𝟙 _) (show l ≫ Q.π = 𝟙 _ ≫ n.base.base from
      hl.trans (Category.id_comp _).symm) ≫ inv m.u) ≫ Q'.π = 𝟙 _ := by
    rw [Category.assoc, e]
    exact Limits.pullback.lift_snd _ _ _
  obtain ⟨i, -⟩ := trivialTorsorFunctor_iso_of_section G Q' _ hs
  exact ⟨i.symm⟩

/-- An object of the action quotient over `U` has a flat surjective cover of `U`, locally of finite
presentation, along which every pullback of it has a trivial underlying torsor. -/
theorem exists_trivializing_cover (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (y : StackActionQuotientTotal G D) :
    ∃ (E : Over S) (π : E ⟶ (stackActionQuotientProjection G D).obj y), Flat π.left ∧
      LocallyOfFinitePresentation π.left ∧ Surjective π.left ∧
      ∀ (y' : StackActionQuotientTotal G D) (n : y' ⟶ y)
        (l : (stackActionQuotientProjection G D).obj y' ⟶ E),
        l ≫ π = (stackActionQuotientProjection G D).map n →
          Nonempty (y'.base ≅
            (trivialTorsorFunctor G).obj ((stackActionQuotientProjection G D).obj y')) := by
  exact ⟨y.base.fiber.E, y.base.fiber.π, y.base.fiber.isTorsor.isFlat,
    y.base.fiber.isTorsor.locallyOfFinitePresentation, y.base.fiber.isTorsor.isSurjective,
    fun y' n l hl => nonempty_trivialTorsor_of_factor G Y D y y' n l hl⟩

/-- For a smooth group, an object of the action quotient over `U` has an étale surjective cover of
`U` along which every pullback of it has a trivial underlying torsor. -/
private theorem exists_etale_trivializing_cover (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom]
    (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (y : StackActionQuotientTotal G D) :
    ∃ (E : Over S) (π : E ⟶ (stackActionQuotientProjection G D).obj y),
      (Etale π.left ∧ Surjective π.left) ∧
      ∀ (y' : StackActionQuotientTotal G D) (n : y' ⟶ y)
        (l : (stackActionQuotientProjection G D).obj y' ⟶ E),
        l ≫ π = (stackActionQuotientProjection G D).map n →
          Nonempty (y'.base ≅
            (trivialTorsorFunctor G).obj ((stackActionQuotientProjection G D).obj y')) := by
  let Q := y.base.fiber
  let U := (stackActionQuotientProjection G D).obj y
  let q : Q.E.left ⟶ U.left := Q.π.left
  have hsm : Smooth q := by
    have := Q.isTorsor
    exact fppfTorsor_smooth (G := G.X) Q.π
  have hsurj : Surjective q := Q.isTorsor.isSurjective
  choose x hx using q.surjective
  choose W hW hEt w hw σ hσ using fun u : U.left => exists_etale_section_of_smooth q (x u)
  let e : ∐ W ⟶ U.left := Limits.Sigma.desc hW
  let s : ∐ W ⟶ Q.E.left := Limits.Sigma.desc σ
  have hs : s ≫ q = e := by
    refine Limits.Sigma.hom_ext _ _ fun u => ?_
    simp [s, e, hσ]
  have he : Etale e := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) hEt
  have hes : Surjective e := ⟨fun u => ⟨Limits.Sigma.ι W u (w u), by
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc, hw, hx]⟩⟩
  let E : Over S := Over.mk (e ≫ U.hom)
  let π : E ⟶ U := Over.homMk e
  let σ' : E ⟶ Q.E := Over.homMk s (by
    change s ≫ Q.E.hom = e ≫ U.hom
    rw [← Over.w Q.π, ← Category.assoc]
    exact congrArg (· ≫ U.hom) hs)
  have hσ' : σ' ≫ Q.π = π := Over.OverMorphism.ext hs
  refine ⟨E, π, ⟨he, hes⟩, fun y' n l hl => ?_⟩
  exact nonempty_trivialTorsor_of_factor G Y D y y' n (l ≫ σ')
    ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hσ').trans hl))

/-- The 2-Cartesian square of an equivariant map over `Y ⟶ [Y/G]`, with the lifting property of its
bottom arrow for every type of cover along which torsors become trivial. -/
private theorem exists_unit_square_and_lift (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X)
      (kY : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X)
      (t0 : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      IsTwoCartesian kY (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase
        (stackActionQuotientForget G Y D).left t0 ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t0.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      (∀ (T : Scheme.{u})
        (y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
        Nonempty ((kY.app ⟨op T⟩).toFunctor.obj y ≅ (t.app ⟨op T⟩).toFunctor.obj y)) ∧
      ∀ (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso],
        (∀ y : StackActionQuotientTotal G D,
          ∃ (E : Over S) (π : E ⟶ (stackActionQuotientProjection G D).obj y), Q π.left ∧
            ∀ (y' : StackActionQuotientTotal G D) (n : y' ⟶ y)
              (l : (stackActionQuotientProjection G D).obj y' ⟶ E),
              l ≫ π = (stackActionQuotientProjection G D).map n →
                Nonempty (y'.base ≅
                  (trivialTorsorFunctor G).obj ((stackActionQuotientProjection G D).obj y'))) →
      ∀ (T : Scheme.{u}) (b : (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Q g ∧
          ∃ y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient G Y D).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                b) := by
  obtain ⟨Φ, Φ', hΦ, hΦ', N, hN, full, ess, full', ess'⟩ :=
    exists_equivariantUnitFunctor_natural A D X.property.1 Y.property.1 f
  obtain ⟨eQ, heQ⟩ := exists_quotientMap_comparison G X Y A D f
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f
  have hQ : stackActionQuotientTotalMap G f ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget _ := by
    unfold stackActionQuotientTotalMap
    rfl
  have hΦb : Φ ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget X.val :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ ·) (trivialTorsorFunctor_forget G))
  have hΦ'b : Φ' ⋙ stackActionQuotientProjection G D =
      Pseudofunctor.CoGrothendieck.forget Y.val :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ').trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget Y.val ⋙ ·) (trivialTorsorFunctor_forget G))
  obtain ⟨sqfull, sqess⟩ := cartesian_square_of_cartesian_functors Φ Φ'
    (stackActionQuotientTotalMap G f) (Pseudofunctor.CoGrothendieck.map f')
    (Pseudofunctor.CoGrothendieck.forget X.val) (Pseudofunctor.CoGrothendieck.forget Y.val)
    (Pseudofunctor.CoGrothendieck.forget _) (Pseudofunctor.CoGrothendieck.forget _)
    (trivialTorsorFunctor G) hΦ hΦ' hQ rfl N
    (fun z => (hN z).imp fun _ h => h) full full' ess
    (fun l h => isIso_of_isIso_base Y.property.1 l h)
  have := sliceExtensionTotalComparison_isEquivalence X.val
  have := sliceExtensionTotalComparison_isEquivalence Y.val
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G X A).1
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G Y D).1
  obtain ⟨k, t, -, et, sq, -, het, -⟩ := exists_twoCartesianSquareAt_of_models_iso
    (P := sliceExtension (stackActionQuotientSlicePresentation G X A).1)
    (H := sliceExtension (stackActionQuotientSlicePresentation G Y D).1)
    (Y := sliceExtension Y.val) (F := sliceExtension X.val)
    (fun T => (stackActionQuotient G X A).X.isGroupoid _)
    (fun T => (stackActionQuotient G Y D).X.isGroupoid _)
    (fun T => (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.isGroupoid _)
    (stackActionQuotientMap G X Y A D f).left
    (coherentActionUnderlyingMap G X A Y D f).left
    (totalProj X.val) (stackActionQuotientProjection G A ⋙ Over.forget S)
    (stackActionQuotientProjection G D ⋙ Over.forget S) (totalProj Y.val)
    (K' := Φ) (Q' := stackActionQuotientTotalMap G f)
    (p' := Pseudofunctor.CoGrothendieck.map f') (t' := Φ')
    (congrArg (· ⋙ Over.forget S) hΦb)
    (congrArg (· ⋙ Over.forget S) (stackActionQuotientTotalMap_comp_projection G f))
    (congrArg (· ⋙ Over.forget S) hΦ'b)
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      (stackActionQuotientSlicePresentation G Y D).2.val.functor)
    (sliceExtensionTotalComparison Y.val)
    (totalComparison_forget _)
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G X A).2.property).trans
        (totalComparison_forget _))
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G Y D).2.property).trans
        (totalComparison_forget _))
    (totalComparison_forget _)
    eQ
    (fun x => by
      obtain ⟨_, h⟩ := heQ x
      exact ⟨_, (congrArg (Over.forget S).map h).trans (eqToHom_map _ _)⟩)
    (coherentActionUnderlyingMapComparison G X A Y D f)
    (fun x => by
      have := coherentActionUnderlyingMapComparison_vertical G X A Y D f x
      have l := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget Y.val)
        (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base)
        ((coherentActionUnderlyingMapComparison G X A Y D f).hom.app x)
      rw [Category.id_comp, eqToHom_trans] at l
      exact ⟨_, (congrArg (Over.forget S).map l).trans (eqToHom_map _ _)⟩)
    N
    (fun x => by
      obtain ⟨_, h⟩ := hN x
      exact ⟨_, (congrArg (fun a => (Over.forget S).map
        ((Pseudofunctor.CoGrothendieck.forget _).map a)) h).trans
          ((congrArg (Over.forget S).map (eqToHom_map _ _)).trans (eqToHom_map _ _))⟩)
    sqfull sqess
  obtain ⟨kY, t0, hunit, ht, hk⟩ :=
    stackActionQuotient_unit_isTwoCartesian_of_unitFunctor G Y D Φ' hΦ' full' ess'
  have hiso : ∀ (T : Scheme.{u})
      (y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty ((kY.app ⟨op T⟩).toFunctor.obj y ≅ (t.app ⟨op T⟩).toFunctor.obj y) := by
    intro T y
    obtain ⟨e₁, h₁⟩ := hk T y
    let e₂ := et.app ⟨T, y⟩
    let cP := sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      (stackActionQuotientSlicePresentation G Y D).2.val.functor
    let x : (sliceExtension (stackActionQuotientSlicePresentation G Y D).1).CoGrothendieck :=
      ⟨T, (kY.app ⟨op T⟩).toFunctor.obj y⟩
    let z : (sliceExtension (stackActionQuotientSlicePresentation G Y D).1).CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj y⟩
    let φ : x ≅ z := cP.preimageIso (e₁ ≪≫ e₂.symm)
    have hcP : cP ⋙ stackActionQuotientProjection G D ⋙ Over.forget S =
        Pseudofunctor.CoGrothendieck.forget
          (sliceExtension (stackActionQuotientSlicePresentation G Y D).1) :=
      (congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
        · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G Y D).2.property).trans
          (totalComparison_forget _)
    let πD := stackActionQuotientProjection G D ⋙ Over.forget S
    have hφ : φ.hom.base = 𝟙 T := by
      have h := Functor.congr_hom hcP φ.hom
      have hmap : (cP ⋙ πD).map φ.hom = πD.map e₁.hom ≫ πD.map e₂.inv :=
        (congrArg πD.map (cP.map_preimage _)).trans (πD.map_comp _ _)
      obtain ⟨a₁, h₁'⟩ := h₁
      obtain ⟨a₂, h₂⟩ := het ⟨T, y⟩
      have h₂' : πD.map e₂.inv = eqToHom a₂.symm :=
        congrArg Iso.inv (show πD.mapIso e₂ = eqToIso a₂ from Iso.ext h₂)
      rw [hmap, h₁', h₂', eqToHom_trans] at h
      apply (cancel_epi (eqToHom (Functor.congr_obj hcP x))).1
      apply (cancel_mono (eqToHom (Functor.congr_obj hcP z).symm)).1
      refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
      exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
    have := (stackActionQuotient G Y D).X.isGroupoid T
    have key : ∀ m : x ⟶ z, m.base = 𝟙 T →
        Nonempty ((kY.app ⟨op T⟩).toFunctor.obj y ≅ (t.app ⟨op T⟩).toFunctor.obj y) := by
      rintro ⟨b, m⟩ hb
      change b = 𝟙 T at hb
      subst hb
      exact ⟨asIso (C := (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩)
        (m ≫ ((sliceExtension (stackActionQuotientSlicePresentation G Y D).1).mapId
          ⟨op T⟩).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj y))⟩
    exact key φ.hom hφ
  refine ⟨k, t, kY, t0, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩, hunit, ht, hiso,
    fun Q _ cover => ?_⟩
  refine exists_local_lift_of_cover (stackActionQuotientProjection G D) _ _
    (fun T => (stackActionQuotient G Y D).X.isGroupoid _) t
    (sliceExtensionTotalComparison Y.val) _
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G Y D).2.property).trans
        (totalComparison_forget _))
    Φ' et Q fun y => ?_
  obtain ⟨E, π, hπ, h⟩ := cover y
  refine ⟨E, π, hπ, fun y' n l hl => ?_⟩
  obtain ⟨ζ⟩ := h y' n l hl
  obtain ⟨z, -, k, -⟩ := ess' y' _ ζ
  exact ⟨z, ⟨k⟩⟩

/-- For an equivariant map `X ⟶ Y` of fppf stacks with an action of a flat affine group scheme `G`
of finite presentation, the stack `X` is the 2-fibre product of the induced map `[X/G] ⟶ [Y/G]`
along a morphism `Y ⟶ [Y/G]`, and every object of `[Y/G]` lifts to `Y` after a flat surjective
base change locally of finite presentation. -/
@[blueprint "stack_action_quotient_map_square"]
theorem stackActionQuotientMap_unit_isTwoCartesian (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      ∀ (T : Scheme.{u}) (b : (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
          ∃ y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient G Y D).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                b) := by
  obtain ⟨k, t, -, -, hsq, -, -, -, hlift⟩ := exists_unit_square_and_lift G X Y A D f
  refine ⟨k, t, hsq, fun T b => ?_⟩
  have : (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective :
      MorphismProperty Scheme.{u}).RespectsIso := inferInstance
  obtain ⟨W, g, ⟨⟨h₁, h₂⟩, h₃⟩, hy⟩ := hlift (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective)
    (fun y => by
      obtain ⟨E, π, hflat, hlfp, hsurj, h⟩ := exists_trivializing_cover G Y D y
      exact ⟨E, π, ⟨⟨hflat, hlfp⟩, hsurj⟩, h⟩) T b
  exact ⟨W, g, h₁, h₂, h₃, hy⟩

/-- For a smooth affine group scheme, the bottom arrow of the 2-Cartesian square of an equivariant
map lifts every object of `[Y/G]` after an étale surjective base change. -/
@[blueprint "stack_action_quotient_map_square_etale"]
theorem stackActionQuotientMap_unit_isTwoCartesian_etale (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      ∀ (T : Scheme.{u}) (b : (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Etale g ∧ Surjective g ∧
          ∃ y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient G Y D).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                b) := by
  obtain ⟨k, t, -, -, hsq, -, -, -, hlift⟩ := exists_unit_square_and_lift G X Y A D f
  refine ⟨k, t, hsq, fun T b => ?_⟩
  have : (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).RespectsIso := inferInstance
  obtain ⟨W, g, ⟨h₁, h₂⟩, hy⟩ := hlift (@Etale ⊓ @Surjective)
    (exists_etale_trivializing_cover G Y D) T b
  exact ⟨W, g, h₁, h₂, hy⟩

/-- The square of `stackActionQuotientMap_unit_isTwoCartesian`, together with a unit square of
`Y` over `BG` whose side into `[Y/G]` agrees on points with the bottom side of the first square. -/
theorem stackActionQuotientMap_unit_isTwoCartesian_forget (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X)
      (kY : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X)
      (t0 : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      IsTwoCartesian kY (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase
        (stackActionQuotientForget G Y D).left t0 ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t0.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      (∀ (T : Scheme.{u})
        (y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
        Nonempty ((kY.app ⟨op T⟩).toFunctor.obj y ≅ (t.app ⟨op T⟩).toFunctor.obj y)) ∧
      ∀ (T : Scheme.{u}) (b : (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
          ∃ y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient G Y D).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                b) := by
  obtain ⟨k, t, kY, t0, hsq, hunit, ht, hiso, hlift⟩ := exists_unit_square_and_lift G X Y A D f
  refine ⟨k, t, kY, t0, hsq, hunit, ht, hiso, fun T b => ?_⟩
  have : (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective :
      MorphismProperty Scheme.{u}).RespectsIso := inferInstance
  obtain ⟨W, g, ⟨⟨h₁, h₂⟩, h₃⟩, hy⟩ := hlift (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective)
    (fun y => by
      obtain ⟨E, π, hflat, hlfp, hsurj, h⟩ := exists_trivializing_cover G Y D y
      exact ⟨E, π, ⟨⟨hflat, hlfp⟩, hsurj⟩, h⟩) T b
  exact ⟨W, g, h₁, h₂, h₃, hy⟩

/-- The 2-Cartesian square of an equivariant map induced by a given pair of cartesian unit functors
`Φ` and `Φ'` commuting with `stackActionQuotientTotalMap` via a vertical isomorphism `N`, together
with the vertical comparisons identifying the top and bottom arrows with `Φ` and `Φ'`. -/
theorem stackActionQuotientMap_isTwoCartesian_of_unitFunctors (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (Φ' : Y.val.CoGrothendieck ⥤ StackActionQuotientTotal G D)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (hΦ' : Φ' ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget Y.val ⋙ trivialTorsorFunctor G)
    (N : Φ ⋙ stackActionQuotientTotalMap G f ≅
      Pseudofunctor.CoGrothendieck.map (show X.val ⟶ Y.val from A.restrict ▸ D.restrict ▸
        (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) ⋙ Φ')
    (hN : ∀ z, ∃ h, (N.hom.app z).base = eqToHom h)
    (full : ∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom)
    (full' : ∀ {z z' : Y.val.CoGrothendieck} (n : Φ'.obj z ⟶ Φ'.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ' z') =
        eqToHom (Functor.congr_obj hΦ' z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ'.map h = n) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X)
      (eK : Pseudofunctor.CoGrothendieck.map k ⋙
          (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
            (stackActionQuotientSlicePresentation G X A).2.val.functor) ≅
        sliceExtensionTotalComparison X.val ⋙ Φ)
      (et : Pseudofunctor.CoGrothendieck.map t ⋙
          (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
            (stackActionQuotientSlicePresentation G Y D).2.val.functor) ≅
        sliceExtensionTotalComparison Y.val ⋙ Φ'),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      (∀ x, ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map (eK.hom.app x) =
        eqToHom h) ∧
      ∀ x, ∃ h, (stackActionQuotientProjection G D ⋙ Over.forget S).map (et.hom.app x) =
        eqToHom h := by
  obtain ⟨eQ, heQ⟩ := exists_quotientMap_comparison G X Y A D f
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f
  have hQ : stackActionQuotientTotalMap G f ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget _ := by
    unfold stackActionQuotientTotalMap
    rfl
  have hΦb : Φ ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget X.val :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ ·) (trivialTorsorFunctor_forget G))
  have hΦ'b : Φ' ⋙ stackActionQuotientProjection G D =
      Pseudofunctor.CoGrothendieck.forget Y.val :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ').trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget Y.val ⋙ ·) (trivialTorsorFunctor_forget G))
  obtain ⟨sqfull, sqess⟩ := cartesian_square_of_cartesian_functors Φ Φ'
    (stackActionQuotientTotalMap G f) (Pseudofunctor.CoGrothendieck.map f')
    (Pseudofunctor.CoGrothendieck.forget X.val) (Pseudofunctor.CoGrothendieck.forget Y.val)
    (Pseudofunctor.CoGrothendieck.forget _) (Pseudofunctor.CoGrothendieck.forget _)
    (trivialTorsorFunctor G) hΦ hΦ' hQ rfl N
    (fun z => (hN z).imp fun _ h => h) full full' ess
    (fun l h => isIso_of_isIso_base Y.property.1 l h)
  have := sliceExtensionTotalComparison_isEquivalence X.val
  have := sliceExtensionTotalComparison_isEquivalence Y.val
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G X A).1
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G Y D).1
  obtain ⟨k, t, eK, et, sq, heK, het, -⟩ := exists_twoCartesianSquareAt_of_models_iso
    (P := sliceExtension (stackActionQuotientSlicePresentation G X A).1)
    (H := sliceExtension (stackActionQuotientSlicePresentation G Y D).1)
    (Y := sliceExtension Y.val) (F := sliceExtension X.val)
    (fun T => (stackActionQuotient G X A).X.isGroupoid _)
    (fun T => (stackActionQuotient G Y D).X.isGroupoid _)
    (fun T => (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.isGroupoid _)
    (stackActionQuotientMap G X Y A D f).left
    (coherentActionUnderlyingMap G X A Y D f).left
    (totalProj X.val) (stackActionQuotientProjection G A ⋙ Over.forget S)
    (stackActionQuotientProjection G D ⋙ Over.forget S) (totalProj Y.val)
    (K' := Φ) (Q' := stackActionQuotientTotalMap G f)
    (p' := Pseudofunctor.CoGrothendieck.map f') (t' := Φ')
    (congrArg (· ⋙ Over.forget S) hΦb)
    (congrArg (· ⋙ Over.forget S) (stackActionQuotientTotalMap_comp_projection G f))
    (congrArg (· ⋙ Over.forget S) hΦ'b)
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      (stackActionQuotientSlicePresentation G Y D).2.val.functor)
    (sliceExtensionTotalComparison Y.val)
    (totalComparison_forget _)
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G X A).2.property).trans
        (totalComparison_forget _))
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G Y D).2.property).trans
        (totalComparison_forget _))
    (totalComparison_forget _)
    eQ
    (fun x => by
      obtain ⟨_, h⟩ := heQ x
      exact ⟨_, (congrArg (Over.forget S).map h).trans (eqToHom_map _ _)⟩)
    (coherentActionUnderlyingMapComparison G X A Y D f)
    (fun x => by
      have := coherentActionUnderlyingMapComparison_vertical G X A Y D f x
      have l := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget Y.val)
        (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base)
        ((coherentActionUnderlyingMapComparison G X A Y D f).hom.app x)
      rw [Category.id_comp, eqToHom_trans] at l
      exact ⟨_, (congrArg (Over.forget S).map l).trans (eqToHom_map _ _)⟩)
    N
    (fun x => by
      obtain ⟨_, h⟩ := hN x
      exact ⟨_, (congrArg (fun a => (Over.forget S).map
        ((Pseudofunctor.CoGrothendieck.forget _).map a)) h).trans
          ((congrArg (Over.forget S).map (eqToHom_map _ _)).trans (eqToHom_map _ _))⟩)
    sqfull sqess
  exact ⟨k, t, eK, et, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩, heK, het⟩

end HodgeAtoms.Stack
