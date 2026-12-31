module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_opening
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Open-image shrinking step for the coarse generic pullback cover: in the setting of
`stack_coarse_generic_pullback_purely_inseparable_descent`, for every open neighbourhood
`D` of `q` in `Q` there is an open neighbourhood `VV` of the generic point `η` of `V`
such that every point of `W` whose coarse image in the coarse space comes from a point
of `VV` is the image of a point of `D` under the atlas. This is the shrinking step of
assessment #239 step 2; the geometric lifting to a surjective cover is separate. -/
@[blueprint "coarse_generic_pullback_cover"]
theorem coarseGenericPullback_cover_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V) (D : Q.Opens) (hqD : q ∈ D),
        ∃ VV : V.Opens, genericPoint V ∈ VV ∧
          ∀ w : StackPoints W.W.toStack,
            (∃ v : V, v ∈ VV ∧
              stackPointsMap c.2.1.left w =
                StackPoints.ofScheme (U := c.2.2.1) (X := ofAlgSpace c.1.left)
                  (ofPresheafHom c.2.2.2.1) v) →
            ∃ d : Q, d ∈ D ∧ StackPoints.ofScheme t (aQ d) = w := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ D hqD
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp c.2.1.left)
  obtain ⟨haQopen, -, -⟩ :=
    coarseGenericPullback_opening X W U t hEtale Q aQ ψ hpb q hqψ
  haveI : IsOpenImmersion aQ := haQopen
  -- The modification comparing the coarse image of the restricted atlas with `ψ ≫ e`.
  have hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap aQ).vcomp t).vcomp c.2.1.left)
      (ofPresheafHom (yoneda.map ψ ≫ e))) := by
    obtain ⟨βp, hβp⟩ := Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp c.2.1.left)
    have hβα : βp = α := by
      ext S x
      have h1 := homOfStrongTrans_app (t.vcomp c.2.1.left) S x
      have h2 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        βp (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj
          (.mk S) from ⟨⟨x⟩⟩)
      have h3 : (Pseudofunctor.ofPresheaf.objEquiv S)
            (((t.vcomp c.2.1.left).app (.mk S)).toFunctor.obj ⟨⟨x⟩⟩) =
          (Pseudofunctor.ofPresheaf.objEquiv S)
            ((((Pseudofunctor.ofPresheafMap βp).app (.mk S)).toFunctor.obj
              ⟨⟨x⟩⟩)) :=
        congrArg _ (congrArg (fun η => (η.app (.mk S)).toFunctor.obj ⟨⟨x⟩⟩) hβp)
      exact (h1.trans (h3.trans h2)).symm
    have heq : ((schemeStackMap aQ).vcomp t).vcomp c.2.1.left =
        ofPresheafHom (yoneda.map ψ ≫ e) := by
      have e1 : ((schemeStackMap aQ).vcomp t).vcomp c.2.1.left =
          (schemeStackMap aQ).vcomp (t.vcomp c.2.1.left) :=
        strongTrans_vcomp_assoc_algSpace _ _ _
      have e2 : (schemeStackMap aQ).vcomp (t.vcomp c.2.1.left) =
          (ofPresheafHom (yoneda.map aQ)).vcomp (ofPresheafHom βp) := by
        rw [schemeStackMap_def]
        exact congrArg
          ((Pseudofunctor.ofPresheafMap (yoneda.map aQ)).vcomp ·) hβp
      have e3 : (ofPresheafHom (yoneda.map aQ)).vcomp (ofPresheafHom βp) =
          ofPresheafHom (yoneda.map aQ ≫ βp) :=
        (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj Q)
          (B := AlgSpace.ofScheme.obj U) (C := c.1.left)
          (yoneda.map aQ) βp).symm
      have e4 : ofPresheafHom (yoneda.map aQ ≫ βp) =
          ofPresheafHom (yoneda.map ψ ≫ e) := by
        rw [hβα]
        exact congrArg ofPresheafHom hpb.w.symm
      exact e1.trans (e2.trans (e3.trans e4))
    exact nonempty_modification_of_eq heq
  -- The coarse image of the point over `q` is the generic point of `V`.
  have hpre : StackPoints.ofScheme ((schemeStackMap aQ).vcomp t) q =
      StackPoints.ofScheme t (aQ q) := by
    rw [schemeStackMap_def]
    exact StackPoints.ofScheme_precomp t aQ q
  have hqeq : stackPointsMap c.2.1.left (StackPoints.ofScheme t (aQ q)) =
      StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
        (ofPresheafHom e) (genericPoint V) := by
    obtain ⟨m⟩ := hco
    have step1 : stackPointsMap c.2.1.left (StackPoints.ofScheme t (aQ q)) =
        StackPoints.ofScheme (U := Q) (X := ofAlgSpace c.1.left)
          (((schemeStackMap aQ).vcomp t).vcomp c.2.1.left) q :=
      (congrArg (stackPointsMap c.2.1.left) hpre.symm).trans
        (stackPointsMap_ofScheme_comp ((schemeStackMap aQ).vcomp t) c.2.1.left q)
    have step2 : StackPoints.ofScheme (U := Q) (X := ofAlgSpace c.1.left)
          (((schemeStackMap aQ).vcomp t).vcomp c.2.1.left) q =
        StackPoints.ofScheme (U := Q) (X := ofAlgSpace c.1.left)
          (ofPresheafHom (yoneda.map ψ ≫ e)) q :=
      StackPoints.ofScheme_eq_of_modification (Y := ofAlgSpace c.1.left) m q
    have step3 : StackPoints.ofScheme (U := Q) (X := ofAlgSpace c.1.left)
          (ofPresheafHom (yoneda.map ψ ≫ e)) q =
        StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
          (ofPresheafHom e) (ψ q) := by
      obtain ⟨mm⟩ := nonempty_modification_of_eq
        (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj Q)
          (B := AlgSpace.ofScheme.obj V) (C := c.1.left) (yoneda.map ψ) e)
      exact (StackPoints.ofScheme_eq_of_modification (Y := ofAlgSpace c.1.left)
        mm q).trans
        (StackPoints.ofScheme_precomp (U := V) (X := ofAlgSpace c.1.left)
          (ofPresheafHom e) ψ q)
    have step4 : StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
          (ofPresheafHom e) (ψ q) =
        StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
          (ofPresheafHom e) (genericPoint V) := by
      rw [hqψ]
    exact step1.trans (step2.trans (step3.trans step4))
  -- The coarse map on points is the given homeomorphism.
  obtain ⟨eh0, heh⟩ := coarseMap_pointsHomeomorph_overBase
    (W.W.toStackOver X) c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.1.left
    c.2.1.left c.2.2.2.2.2.2.2.1
  let eh : StackPoints W.W.toStack ≃ₜ StackPoints (ofAlgSpace c.1.left) := eh0
  have heh' : ∀ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      eh (Quot.mk _ b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        (c.2.1.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩ :
          StackPoints (ofAlgSpace c.1.left)) := heh
  have heh_eq : ∀ w : StackPoints W.W.toStack,
      eh w = stackPointsMap c.2.1.left w := by
    intro w
    induction w using Quot.ind with
    | mk b =>
      obtain ⟨S, hS, x⟩ := b
      exact (heh' ⟨S, hS, x⟩).trans
        (stackPointsMap_mk c.2.1.left S hS x).symm
  -- The image of `D` in the point space of `W` is open.
  have hopen_t : IsOpenMap (StackPoints.ofScheme t) := etaleChart_isOpenMap t hEtale
  let OW : Set (StackPoints W.W.toStack) :=
    (StackPoints.ofScheme t) '' (aQ '' (D : Set Q))
  have hOW : IsOpen OW := by
    have h1 : IsOpen (aQ '' (D : Set Q)) :=
      aQ.isOpenEmbedding.isOpenMap _ D.isOpen
    exact hopen_t _ h1
  have hqOW : StackPoints.ofScheme t (aQ q) ∈ OW :=
    ⟨aQ q, ⟨q, hqD, rfl⟩, rfl⟩
  have hOM : @IsOpen _ (StackPoints.instTopologicalSpace (ofAlgSpace c.1.left))
      ((stackPointsMap c.2.1.left :
        StackPoints W.W.toStack → StackPoints (ofAlgSpace c.1.left)) '' OW) := by
    have himg : (stackPointsMap c.2.1.left :
        StackPoints W.W.toStack → StackPoints (ofAlgSpace c.1.left)) '' OW =
        eh '' OW :=
      Set.image_congr fun w _ => (heh_eq w).symm
    exact himg.symm ▸ eh.isOpen_image.mpr hOW
  have hcont_e : Continuous
      (StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
        (ofPresheafHom e)) := by
    rw [continuous_def]
    intro s hs
    exact StackPoints.isOpen_iff_ofScheme.mp hs V (ofPresheafHom e)
  let VV : V.Opens :=
    ⟨(StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
        (ofPresheafHom e)) ⁻¹' ((stackPointsMap c.2.1.left :
          StackPoints W.W.toStack → StackPoints (ofAlgSpace c.1.left)) '' OW),
      hcont_e.isOpen_preimage _ hOM⟩
  refine ⟨VV, ?_, ?_⟩
  · show StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
        (ofPresheafHom e) (genericPoint V) ∈
      (stackPointsMap c.2.1.left :
        StackPoints W.W.toStack → StackPoints (ofAlgSpace c.1.left)) '' OW
    rw [← hqeq]
    exact ⟨_, hqOW, rfl⟩
  · intro w hw
    obtain ⟨v, hvVV, hvw⟩ := hw
    have hv : StackPoints.ofScheme (U := V) (X := ofAlgSpace c.1.left)
        (ofPresheafHom e) v ∈ stackPointsMap c.2.1.left '' OW := hvVV
    obtain ⟨w', hw'OW, hw'eq⟩ := hv
    have hww' : w' = w := by
      apply eh.injective
      rw [heh_eq w', heh_eq w, hw'eq, hvw]
    obtain ⟨u, hu, hwu⟩ := hw'OW
    obtain ⟨d, hdD, hdu⟩ := hu
    refine ⟨d, hdD, ?_⟩
    rw [hdu]
    exact hwu.trans hww'

end HodgeAtoms.Stack
