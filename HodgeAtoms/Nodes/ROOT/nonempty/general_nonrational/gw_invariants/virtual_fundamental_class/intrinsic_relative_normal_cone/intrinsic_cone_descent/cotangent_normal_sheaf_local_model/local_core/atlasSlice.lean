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

variable {A C : Over U} [GrpObj A] [ModObj A C] [Smooth A.hom]

theorem quotientSlice_marked_scheme_ext {x y : (quotientSlice A C).CoGrothendieck}
    {T : Scheme.{0}} (e : x.base.left = T) (s : T ⟶ x.fiber.E.left)
    (h : s ≫ x.fiber.π.left ≫ eqToHom e = 𝟙 T) (f g : x ⟶ y)
    (he : s ≫ (normalQuotientCarrierMap f).left = s ≫ (normalQuotientCarrierMap g).left) : f = g := by
  subst T
  rw [eqToHom_refl, Category.comp_id] at h
  let r : x.base ⟶ x.fiber.E := Over.homMk s (by rw [← Over.w x.fiber.π, ← Category.assoc, h, Category.id_comp])
  have hr : r ≫ x.fiber.π = 𝟙 _ := Over.OverMorphism.ext h
  exact quotientSlice_marked_ext r (by rw [hr]; infer_instance) f g (Over.OverMorphism.ext he)

theorem quotientSlice_marked_scheme_lift {x y : (quotientSlice A C).CoGrothendieck}
    {T : Scheme.{0}} (e : x.base.left = T) (s : T ⟶ x.fiber.E.left)
    (h : s ≫ x.fiber.π.left ≫ eqToHom e = 𝟙 T)
    (t : T ⟶ y.fiber.E.left) (he : s ≫ x.fiber.eps.left = t ≫ y.fiber.eps.left) :
    ∃ f : x ⟶ y, s ≫ (normalQuotientCarrierMap f).left = t := by
  subst T
  rw [eqToHom_refl, Category.comp_id] at h
  let r : x.base ⟶ x.fiber.E := Over.homMk s (by rw [← Over.w x.fiber.π, ← Category.assoc, h, Category.id_comp])
  have hr : r ≫ x.fiber.π = 𝟙 _ := Over.OverMorphism.ext h
  let b : x.base ⟶ y.fiber.E := Over.homMk t (by
    rw [← Over.w y.fiber.eps, ← Category.assoc, ← he, Category.assoc, Over.w]
    exact Over.w r)
  obtain ⟨f, hf⟩ := quotientSlice_marked_lift r (by rw [hr]; infer_instance) b (Over.OverMorphism.ext he)
  exact ⟨f, congrArg CommaMorphism.left hf⟩

theorem conormalAtlasLift
    {Z : SchPseudofunctor.{0}}
    (Q : Z.CoGrothendieck ⥤ (quotientSlice A C).CoGrothendieck) [Q.Full]
    (e : ∀ x, (Q.obj x).base.left = x.base)
    (he : ∀ {x y} (f : x ⟶ y), eqToHom (e x).symm ≫ (Q.map f).base.left ≫ eqToHom (e y) = f.base)
    {T : Scheme.{0}} (x y : Z.obj ⟨op T⟩)
    (s : T ⟶ (Q.obj ⟨T,x⟩).fiber.E.left)
    (t : T ⟶ (Q.obj ⟨T,y⟩).fiber.E.left)
    (hs : s ≫ (Q.obj ⟨T,x⟩).fiber.π.left ≫ eqToHom (e ⟨T,x⟩) = 𝟙 T)
    (ht : t ≫ (Q.obj ⟨T,y⟩).fiber.π.left ≫ eqToHom (e ⟨T,y⟩) = 𝟙 T)
    (hc : s ≫ (Q.obj ⟨T,x⟩).fiber.eps.left = t ≫ (Q.obj ⟨T,y⟩).fiber.eps.left) :
    ∃ f : x ⟶ y, s ≫ (normalQuotientCarrierMap (Q.map ((Pseudofunctor.CoGrothendieck.ι Z T).map f))).left = t := by
  obtain ⟨g,hg⟩ := quotientSlice_marked_scheme_lift (x := Q.obj ⟨T,x⟩) (y := Q.obj ⟨T,y⟩)
    (e _) s hs t hc
  let k := Q.preimage g
  have hk : Q.map k = g := Q.map_preimage g
  have hb : k.base = 𝟙 T := by
    have h := he k
    rw [hk] at h
    have hπ : (normalQuotientCarrierMap g).left ≫ (Q.obj ⟨T,y⟩).fiber.π.left =
        (Q.obj ⟨T,x⟩).fiber.π.left ≫ g.base.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws g).1
    calc
      k.base = (s ≫ (Q.obj ⟨T,x⟩).fiber.π.left ≫ eqToHom (e ⟨T,x⟩)) ≫ k.base := by
        rw [hs, Category.id_comp]
      _ = 𝟙 T := by
        rw [← h, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, ← Category.assoc (Q.obj ⟨T,x⟩).fiber.π.left, ← hπ,
          Category.assoc, ← Category.assoc, hg, ht]
  obtain ⟨f,hf⟩ := exists_ι_map_of_base_eq_id k hb
  exact ⟨f, by rw [hf,hk]; exact hg⟩

end HodgeAtoms.Stack.CotangentLocal
