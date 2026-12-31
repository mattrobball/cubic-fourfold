module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A dense scheme chart of a whole integral closed substack sends its generic point to a
generic stack point represented by an étale atlas of that substack. -/
@[blueprint "dense_open_chart_generic_point"]
theorem denseOpenChartGenericPoint {B : Scheme.{u}} (S : StackOver B)
    (W : IntegralClosedSubstack S) (hwhole : W.W.objects.prop = ⊤)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) S.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i)) :
    ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {StackPoints.ofScheme i (genericPoint U)} =
        Set.range (StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver S W.W).left)) ∧
      closure {StackPoints.ofScheme i (genericPoint U)} =
        Set.univ ∧
      ∃ t₀ : T, StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S W.W).left) t₀ =
          StackPoints.ofScheme i (genericPoint U) := by
  classical
  -- The étale surjective scheme atlas of `W` provided by the integral closed substack data.
  obtain ⟨T, t, htE, htS⟩ := W.etaleAtlas_exists
  -- On points, the composite `T → W → S` is the inclusion's point map after the atlas's.
  have hcomp : ∀ s : T,
      StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver S W.W).left) s =
        W.W.pointsMap (StackPoints.ofScheme t s) := by
    intro s
    rfl
  -- The inclusion `W → S` is surjective on stack points: the object property is everything.
  have hmem : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : S.X.toSchPseudofunctor.obj T'),
      W.W.objects.prop T'
        (((𝟙 S.X : StackInGroupoids.Hom S.X S.X).app T').toFunctor.obj w) := by
    intro T' w
    rw [hwhole]
    trivial
  have hsurjι : Function.Surjective W.W.pointsMap := by
    intro z
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
    obtain ⟨K, hK, x⟩ := a
    let ε := W.W.lift (𝟙 S.X : StackInGroupoids.Hom S.X S.X) hmem
    have hεx : ((ε.app ⟨Opposite.op K⟩).toFunctor.obj x).obj = x := rfl
    refine ⟨Quot.mk _ ⟨K, hK, (ε.app ⟨Opposite.op K⟩).toFunctor.obj x⟩, ?_⟩
    show W.W.pointsMap (Quot.mk _ ⟨K, hK, (ε.app ⟨Opposite.op K⟩).toFunctor.obj x⟩) = _
    rw [show W.W.pointsMap (Quot.mk _ ⟨K, hK, (ε.app ⟨Opposite.op K⟩).toFunctor.obj x⟩) =
      Quot.mk _ ⟨K, hK, ((ε.app ⟨Opposite.op K⟩).toFunctor.obj x).obj⟩ from rfl,
      hεx]
    exact (StackPoints.mk_eq_quot_mk ⟨K, hK, x⟩).symm
  -- The atlas is surjective on stack points: an étale surjective atlas is a smooth atlas.
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    obtain ⟨h1, h2, h3⟩ := htE
    refine ⟨h1, h2, ?_⟩
    intro T' t'
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, inferInstance⟩
  have hsurj_t : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective W.W.toStack ⟨T, t, hsmooth, htS⟩
  -- Hence the composite atlas `T → W → S` is surjective on stack points.
  have hsurj : Function.Surjective (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver S W.W).left)) := by
    have hfun : StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S W.W).left) =
        W.W.pointsMap ∘ StackPoints.ofScheme t := funext hcomp
    rw [hfun]
    exact hsurjι.comp hsurj_t
  -- The image of the generic point of `U` is dense in the stack points of `S`.
  have hcont : Continuous (StackPoints.ofScheme i) :=
    continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := i) continuous_coinduced_rng)
  have hsub : Set.range (StackPoints.ofScheme i) ⊆
      closure {StackPoints.ofScheme i (genericPoint U)} := by
    have hd : Dense ({genericPoint U} : Set U) := by
      rw [dense_iff_closure_eq]
      exact @genericPoint_closure ↥U _ _ _
    have h := hcont.range_subset_closure_image_dense (s := ({genericPoint U} : Set U)) hd
    rwa [Set.image_singleton] at h
  have hgen : closure {StackPoints.ofScheme i (genericPoint U)} = Set.univ := by
    have h1 : Set.univ ⊆ closure {StackPoints.ofScheme i (genericPoint U)} := by
      rw [← hi_dense.closure_range]
      exact closure_minimal hsub isClosed_closure
    exact Set.eq_univ_of_univ_subset h1
  refine ⟨T, t, htE, htS, ?_, hgen, ?_⟩
  · rw [Set.range_eq_univ.mpr hsurj]
    exact hgen
  · exact hsurj (StackPoints.ofScheme i (genericPoint U))

end HodgeAtoms.Stack
