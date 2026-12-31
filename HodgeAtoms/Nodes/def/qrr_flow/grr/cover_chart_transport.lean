module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.fibre_negative_twist
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_acyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false

theorem qrrCover_chartTransport {U M : StackInGroupoids.{0}} {D C T : Scheme.{0}}
    {f : StackInGroupoids.Hom U M}
    {t : StackInGroupoids.Hom (schemeStack T) M} {p : D ⟶ T} {r : C ⟶ T}
    {a : StackInGroupoids.Hom (schemeStack D) U} {b : StackInGroupoids.Hom (schemeStack C) U}
    (sq : IsTwoCartesian a (schemeStackMap p) f t)
    (sq' : IsTwoCartesian b (schemeStackMap r) f t) :
    ∃ i : D ≅ C, i.hom ≫ r = p ∧ Nonempty
      ((a.app ⟨op D⟩).toFunctor.obj ⟨⟨𝟙 D⟩⟩ ≅ (b.app ⟨op D⟩).toFunctor.obj ⟨⟨i.hom⟩⟩) := by
  obtain ⟨Q, ha, hb, hc⟩ := sq
  obtain ⟨R, hd, hf, hg⟩ := sq'
  let A := TwoCartesianSquareAt.mk Q ha hb hc
  let B := TwoCartesianSquareAt.mk R hd hf hg
  let V := chartSpaceRep f t p a A.comm A.square A.apex_eq A.fst_heq A.snd_heq A.comm_heq.symm
  let W := chartSpaceRep f t r b B.comm B.square B.apex_eq B.fst_heq B.snd_heq B.comm_heq.symm
  obtain ⟨e, he, ⟨v⟩⟩ := exists_spaceRep_iso_bicategoricalEquivalence V W
  let i : D ⟶ C := yoneda.preimage e.hom
  let j : C ⟶ D := yoneda.preimage e.inv
  have hi : yoneda.map i = e.hom := yoneda.map_preimage _
  have hj : yoneda.map j = e.inv := yoneda.map_preimage _
  have hij : i ≫ j = 𝟙 D := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hi, hj, e.hom_inv_id, yoneda.map_id]
  have hji : j ≫ i = 𝟙 C := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hi, hj, e.inv_hom_id, yoneda.map_id]
  refine ⟨⟨i, j, hij, hji⟩, ?_, ?_⟩
  · change i ≫ r = p
    apply yoneda.map_injective
    rw [yoneda.map_comp, hi,
      ← chartSpaceRep_toBase f t p a A.comm A.square A.apex_eq A.fst_heq A.snd_heq A.comm_heq.symm,
      ← chartSpaceRep_toBase f t r b B.comm B.square B.apex_eq B.fst_heq B.snd_heq B.comm_heq.symm]
    exact he
  · let x : ULift.{1} (Discrete (D ⟶ D)) := ⟨⟨𝟙 D⟩⟩
    have h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp v ⟨op D⟩)).app x
    have hi' : e.hom.app (op D) (𝟙 D) = i :=
      (congrArg (fun k : yoneda.obj D ⟶ yoneda.obj C => k.app (op D) (𝟙 D)) hi.symm).trans
        (Category.id_comp i)
    have hh : Nonempty ((V.equiv (op D)).obj x ≅
        (W.equiv (op D)).obj ⟨⟨e.hom.app (op D) (𝟙 D)⟩⟩) := by
      rw [← SpaceRep.bicategoricalEquivalence_hom_app_obj,
        ← SpaceRep.bicategoricalEquivalence_hom_app_obj]
      exact ⟨h⟩
    rw [hi'] at hh
    obtain ⟨m⟩ := hh
    have hfst := (CategoricalPullback.π₁ (f.app ⟨op D⟩).toFunctor
      (t.app ⟨op D⟩).toFunctor).mapIso m
    have e₁ : ((V.equiv (op D)).obj x).fst = (a.app ⟨op D⟩).toFunctor.obj x :=
      twoFibreProductLift_app_obj_fst f t a (schemeStackMap p) A.comm ⟨op D⟩ x
    have e₂ : ((W.equiv (op D)).obj ⟨⟨i⟩⟩).fst = (b.app ⟨op D⟩).toFunctor.obj ⟨⟨i⟩⟩ :=
      twoFibreProductLift_app_obj_fst f t b (schemeStackMap r) B.comm ⟨op D⟩ ⟨⟨i⟩⟩
    exact ⟨eqToIso e₁.symm ≪≫ hfst ≪≫ eqToIso e₂⟩

end HodgeAtoms
