module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false

variable {A C : Over U} [GrpObj A] [ModObj A C]

theorem quotientSlice_carrier_pullback {x y : (quotientSlice A C).CoGrothendieck}
    (f : x ⟶ y) {T R : Scheme.{0}} (hx : x.base.left = T) (hy : y.base.left = R)
    (g : T ⟶ R) (h : eqToHom hx.symm ≫ f.base.left ≫ eqToHom hy = g) :
    IsPullback (normalQuotientCarrierMap f).left (x.fiber.π.left ≫ eqToHom hx)
      (y.fiber.π.left ≫ eqToHom hy) g := by
  let j : x.fiber ⟶ QuotientStack.pullbackObj f.base y.fiber := f.fiber
  have hp : IsPullback (normalQuotientCarrierMap f) x.fiber.π y.fiber.π f.base :=
    IsPullback.of_iso_pullback ⟨(normalQuotientCarrierMap_laws f).1⟩ (asIso j.u) rfl j.overT
  have H := (Over.forget U).map_isPullback hp
  apply H.of_iso (Iso.refl _) (Iso.refl _) (eqToIso hx) (eqToIso hy)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · change f.base.left ≫ eqToHom hy = eqToHom hx ≫ g
    rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem quotientSlice_atlasFamily
    (Q : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck ⥤ (quotientSlice A C).CoGrothendieck)
    (e : ∀ x, (Q.obj x).base.left = x.base)
    (he : ∀ {x y} (f : x ⟶ y), eqToHom (e x).symm ≫ (Q.map f).base.left ≫ eqToHom (e y) = f.base) :
    let b : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck := ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩
    ∀ r : C.left ⟶ (Q.obj b).fiber.E.left,
      (r ≫ (Q.obj b).fiber.π.left) ≫ eqToHom (e b) = 𝟙 C.left →
      r ≫ (Q.obj b).fiber.eps.left = 𝟙 C.left →
    ∃ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck, x.base ⟶ (Q.obj x).fiber.E.left,
      (∀ x, σ x ≫ (Q.obj x).fiber.π.left ≫ eqToHom (e x) = 𝟙 x.base) ∧
      (∀ x, σ x ≫ (Q.obj x).fiber.eps.left = x.fiber.down.as) ∧
      ∀ {x y} (k : x ⟶ y), σ x ≫ (normalQuotientCarrierMap (Q.map k)).left = k.base ≫ σ y := by
  intro b r hπ hε
  obtain ⟨term⟩ := nonempty_isTerminal_schemeStack_id C.left
  let f : ∀ x, x ⟶ b := fun x => term.from x
  let p := fun x => (Q.obj x).fiber.π.left ≫ eqToHom (e x)
  let u := fun {x y} (k : x ⟶ y) => (normalQuotientCarrierMap (Q.map k)).left
  have pb {x y} (k : x ⟶ y) : IsPullback (u k) (p x) (p y) k.base :=
    quotientSlice_carrier_pullback (Q.map k) _ _ _ (he k)
  have hr : r ≫ p b = 𝟙 _ := (Category.assoc _ _ _).symm.trans hπ
  have ex (x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck) : ∃ s : x.base ⟶ (Q.obj x).fiber.E.left,
      s ≫ p x = 𝟙 _ ∧ s ≫ u (f x) = (f x).base ≫ r := by
    have h : ((f x).base ≫ r) ≫ p b = 𝟙 _ ≫ (f x).base := by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
    exact ⟨(pb (f x)).lift _ _ h, (pb (f x)).lift_snd _ _ h, (pb (f x)).lift_fst _ _ h⟩
  choose σ hp hu using ex
  refine ⟨σ, hp, ?_, ?_⟩
  · intro x
    have a : u (f x) ≫ (Q.obj b).fiber.eps.left = (Q.obj x).fiber.eps.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws (Q.map (f x))).2
    have hf : (f x).base ≫ 𝟙 C.left = x.fiber.down.as := schemeStack_arrow_base (f x)
    rw [← a, ← Category.assoc, hu, Category.assoc, hε, hf]
  · intro x y k
    have h : u k ≫ u (f y) = u (f x) := by
      have a := normalQuotientCarrierMap_comp (Q.map k) (Q.map (f y))
      rw [← Q.map_comp, show k ≫ f y = f x from term.hom_ext _ _] at a
      exact congrArg CommaMorphism.left a.symm
    have h' : k.base ≫ (f y).base = (f x).base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (show k ≫ f y = f x from term.hom_ext _ _)
    apply (pb (f y)).hom_ext
    · rw [Category.assoc, h, hu, Category.assoc, hu, ← Category.assoc, h']
    · rw [Category.assoc, (pb k).w, ← Category.assoc, hp, Category.id_comp,
        Category.assoc, hp, Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
