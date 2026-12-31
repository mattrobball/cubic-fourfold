module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.affine_test

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport a test object through compatible charts, tracking its restriction
as an arrow over the map to the chart. -/
theorem chart_local_image_of_comparison {C D V W : StackInGroupoids.{u}}
    (inc : StackInGroupoids.Hom C D) (L : ClosedSubstack D)
    (emb : StackInGroupoids.Hom C V) (z : StackInGroupoids.Hom W V)
    {A B : Scheme.{u}} (s : A ⟶ B) (c : StackInGroupoids.Hom (schemeStack A) C)
    (d : StackInGroupoids.Hom (schemeStack B) D)
    (he : IsRepresentableWith (HoldsViaSome @Etale) c)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (θ : @Iso ((schemeStack A).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp inc) ((schemeStackMap s).vcomp d))
    {S : Scheme.{u}} (x : C.toSchPseudofunctor.obj ⟨op S⟩)
    (hx : (L.inverseImage inc).objects.prop _ x)
    (h : ∀ (Q : Scheme.{u}) [IsAffine Q] (u : V.toSchPseudofunctor.obj ⟨op Q⟩)
      (f : (⟨Q, u⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨A, ((c.vcomp emb).app ⟨op A⟩).toFunctor.obj ⟨⟨𝟙 A⟩⟩⟩),
      L.objects.prop _ ((d.app ⟨op Q⟩).toFunctor.obj (schemePt (f.base ≫ s))) →
      ∃ y : W.toSchPseudofunctor.obj ⟨op Q⟩, Nonempty (u ≅ (z.app _).toFunctor.obj y)) :
    ∃ R : Presieve S, Sieve.generate R ∈ Scheme.fppfTopology S ∧
      ∀ ⦃Q : Scheme.{u}⦄ (p : Q ⟶ S), R p →
        ∃ y : W.toSchPseudofunctor.obj ⟨op Q⟩, Nonempty
          ((V.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((emb.app _).toFunctor.obj x) ≅ (z.app _).toFunctor.obj y) := by
  obtain ⟨R, hR, hr⟩ := exists_affine_chart_tests c he hs x
  refine ⟨R, hR, ?_⟩
  intro Q p hp
  obtain ⟨ha, v, ⟨e⟩⟩ := hr p hp
  let u := (V.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj ((emb.app _).toFunctor.obj x)
  have hv : ((schemeStack A).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      ⟨⟨𝟙 A⟩⟩ = schemePt v := by
    rw [← schemePt_eq_mk (𝟙 A), schemePt_map, Category.comp_id]
    rfl
  let f : (⟨Q, u⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨A, ((c.vcomp emb).app ⟨op A⟩).toFunctor.obj ⟨⟨𝟙 A⟩⟩⟩ :=
    { base := v
      fiber := (emb.naturality p.op.toLoc).inv.toNatTrans.app x ≫
        (emb.app _).toFunctor.map e.inv ≫
        ((c.vcomp emb).app _).toFunctor.map (eqToHom hv.symm) ≫
        ((c.vcomp emb).naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 A⟩⟩ }
  refine h Q u f ?_
  have hL := (L.inverseImage inc).isClosedUnderMapObj
  have hI := (L.inverseImage inc).isClosedUnderIsomorphisms
  have hc := ((L.inverseImage inc).objects.prop _).prop_of_iso e.symm
    ((L.inverseImage inc).objects.map_obj hx p.op.toLoc)
  have := L.isClosedUnderIsomorphisms
  change L.objects.prop _ ((d.app _).toFunctor.obj (schemePt (v ≫ s)))
  rw [← schemeStackMap_obj_schemePt s (op Q) v]
  exact (L.objects.prop _).prop_of_iso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op Q⟩)).app (schemePt v))
    ((ClosedSubstack.mem_inverseImage_iff L inc _ _).mp hc)

end HodgeAtoms.Stack
