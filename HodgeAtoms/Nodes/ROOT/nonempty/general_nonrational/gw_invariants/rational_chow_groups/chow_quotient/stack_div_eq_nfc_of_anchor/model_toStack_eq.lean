module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Transport of a closed substack along an equality of ambient pairs (stack, point). -/
private def transportSub (P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : P = Q)
    (V : ClosedSubstack P.1) : ClosedSubstack Q.1 :=
  Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z => ClosedSubstack w.1) V E

private theorem transportSub_toStack (P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : P = Q)
    (V : ClosedSubstack P.1) : (transportSub P Q E V).toStack = V.toStack := by
  subst E
  rfl

private theorem transportSub_pointsMap_range (P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z)
    (E : P = Q) (V : ClosedSubstack P.1) :
    Set.range (ClosedSubstack.pointsMap (transportSub P Q E V))
      = Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          Set (StackPoints w.1)) (Set.range (ClosedSubstack.pointsMap V)) E := by
  subst E
  rfl

/-- Transport along an equality of ambient pairs (stack, point) commutes with the closure of
a singleton, for the topology on stack points (`StackPoints.instTopologicalSpace`). -/
private theorem transport_closure (P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : P = Q)
    (p : StackPoints P.1) :
    Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        Set (StackPoints w.1))
        (@closure (StackPoints P.1) (StackPoints.instTopologicalSpace P.1) {p}) E
      = @closure (StackPoints Q.1) (StackPoints.instTopologicalSpace Q.1)
          {Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints w.1) p E} := by
  subst E
  rfl

private theorem ndrec_points_of_heq (P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : P = Q)
    (a : StackPoints P.1) (b : StackPoints Q.1) (h : HEq a b) :
    Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints w.1) a E = b := by
  subst E
  exact heq_iff_eq.mp h

/-- The range of the point map of a closed substack with a representable étale surjective atlas
whose composite with the inclusion has image the closure of a point. -/
private theorem range_pointsMap_eq_closure {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) (pt : StackPoints X.X)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) V.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hpt : closure ({pt} : Set (StackPoints X.X)) = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X V).left))) :
    Set.range (ClosedSubstack.pointsMap V) = closure ({pt} : Set (StackPoints X.X)) := by
  have hcomp := ClosedSubstack.pointsMap_ofScheme X V U₀ t₀
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t₀ :=
    ⟨ht₀.1, ht₀.2.1, fun T a => (ht₀.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t₀) :=
    smoothAtlas_pointOfScheme_surjective V.toStack ⟨U₀, t₀, hsmooth, hts₀⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, hs⟩ := hsurj z
    rw [← hs, hcomp, hpt]
    exact Set.mem_range_self s
  · rw [hpt]
    rintro ⟨s, rfl⟩
    exact ⟨StackPoints.ofScheme t₀ s, (hcomp s).symm⟩

/-- The point image of a closed substack is the image of any étale surjective atlas. -/
theorem range_pointsMap_eq_closure_public {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) (pt : StackPoints X.X)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) V.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hpt : closure ({pt} : Set (StackPoints X.X)) = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X V).left))) :
    Set.range V.pointsMap = closure ({pt} : Set (StackPoints X.X)) :=
  range_pointsMap_eq_closure X V pt U₀ t₀ ht₀ hts₀ hpt

/-- Membership in the target closed substack of the image of a field point, from equality of the
point-map ranges. -/
private theorem mem_image_of_pointRange {X : StackInGroupoids.{u}} (V W : ClosedSubstack X)
    (hr : Set.range (ClosedSubstack.pointsMap V) = Set.range (ClosedSubstack.pointsMap W))
    (f : StackInGroupoids.Hom V.toStack X)
    (hcomp : ∀ a : StackFieldPoint V.toStack.toSchPseudofunctor,
      ClosedSubstack.pointsMap V (Quot.mk _ a)
        = (Quot.mk _ ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          StackPoints X))
    (a : StackFieldPoint V.toStack.toSchPseudofunctor) :
    W.objects.prop ⟨op a.S⟩ ((f.app ⟨op a.S⟩).toFunctor.obj a.x) := by
  have h1 : ClosedSubstack.pointsMap V (Quot.mk _ a) ∈
      Set.range (ClosedSubstack.pointsMap W) := by
    rw [← hr]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := h1
  revert hc
  induction c using Quot.ind with
  | mk b =>
    intro hc
    exact W.mem_of_points_eq ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ ((hcomp a).symm.trans hc.symm) b.x.property

/-- Generalized `IntegralClosedSubstack.map_mem_of_fieldPoints`: the integral fields used are only
an étale surjective atlas all of whose like atlases are reduced. -/
private theorem map_mem_of_fieldPointsGen {X Y : StackInGroupoids.{u}} (V : ClosedSubstack X)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) V.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀) (hred : IsReduced U₀)
    (f : StackInGroupoids.Hom V.toStack Y) (V' : ClosedSubstack Y)
    (h : ∀ a : StackFieldPoint V.toStack.toSchPseudofunctor,
      V'.objects.prop ⟨op a.S⟩ ((f.app ⟨op a.S⟩).toFunctor.obj a.x))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : V.toStack.toSchPseudofunctor.obj T) :
    V'.objects.prop T ((f.app T).toFunctor.obj w) := by
  refine ClosedSubstack.map_mem_of_etaleAtlas t₀ ht₀ hts₀ f V' (fun T' t => ?_) T w
  exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints (t₀.vcomp f) V'
    (fun S hS g => h ⟨S, hS, (t₀.app ⟨op S⟩).toFunctor.obj g⟩) T' t

private theorem repr_transport (A B : StackInGroupoids.{u}) (h : A = B) (S : StackInGroupoids.{u}) (R)
    (t : StackInGroupoids.Hom S A) (ht : IsRepresentableWith R t) :
    IsRepresentableWith R (h ▸ t) := by
  subst h
  exact ht

@[blueprint "stack_div_anchor_model_toStack_eq"]
theorem stackDivAnchorModelToStackEq {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (W : IntegralClosedSubstack X)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (W' : IntegralClosedSubstack Y)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left))) :
    W'.W.toStack = W.W.toStack ∧
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        ClosedSubstack w.1) W'.W hY = W.W := by
  classical
  have hPair : Y.X = X.X ∧ HEq ζ ξ := by
    rw [Sigma.mk.injEq] at hY
    exact hY
  obtain ⟨hXY, hHEq⟩ := hPair
  set hW'' : ClosedSubstack X.X := transportSub _ _ hY W'.W with hW''def
  have h_b := transportSub_toStack _ _ hY W'.W
  have hFA := range_pointsMap_eq_closure X W.W ξ U₀ t₀ ht₀ hts₀ hξ
  have hFB' := range_pointsMap_eq_closure Y W'.W ζ U' t' ht' hts' hζ
  have hFB : Set.range (ClosedSubstack.pointsMap hW'') = closure ({ξ} : Set (StackPoints X.X)) := by
    have step1 : Set.range (ClosedSubstack.pointsMap hW'')
        = Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            Set (StackPoints w.1)) (Set.range (ClosedSubstack.pointsMap W'.W)) hY :=
      transportSub_pointsMap_range _ _ hY W'.W
    have step2 : Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        Set (StackPoints w.1)) (Set.range (ClosedSubstack.pointsMap W'.W)) hY
        = Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            Set (StackPoints w.1)) (closure ({ζ} : Set (StackPoints Y.X))) hY :=
      congrArg (fun S => Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u},
          StackPoints Z => Set (StackPoints w.1)) S hY) hFB'
    have step3 : Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        Set (StackPoints w.1)) (closure ({ζ} : Set (StackPoints Y.X))) hY
        = closure ({Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints w.1) ζ hY} : Set (StackPoints X.X)) :=
      transport_closure _ _ hY ζ
    have step4 : Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints w.1) ζ hY = ξ :=
      ndrec_points_of_heq _ _ hY ζ ξ hHEq
    rw [step1, step2, step3, step4]
  have hWW : hW'' = W.W := by
    have hdir1 : W.W ≤ hW'' := by
      rw [ClosedSubstack.le_iff]
      intro T x hx
      have hinner := mem_image_of_pointRange W.W hW'' (hFA.trans hFB.symm)
        (ClosedSubstack.inclusionOver X W.W).left (fun a => rfl)
      exact IntegralClosedSubstack.map_mem_of_fieldPoints W
        (ClosedSubstack.inclusionOver X W.W).left hW'' hinner T ⟨x, hx⟩
    have hdir2 : hW'' ≤ W.W := by
      rw [ClosedSubstack.le_iff]
      intro T x hx
      have hinner := mem_image_of_pointRange hW'' W.W (hFB.trans hFA.symm)
        (ClosedSubstack.inclusionOver X hW'').left (fun a => rfl)
      have ht'' : IsRepresentableWith (HoldsViaSome @Etale)
          (h_b.symm ▸ (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)) :=
        repr_transport _ _ h_b.symm (schemeStack U') _ t' ht'
      have hts'' : IsRepresentableWith (HoldsViaSome @Surjective)
          (h_b.symm ▸ (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)) :=
        repr_transport _ _ h_b.symm (schemeStack U') _ t' hts'
      have hred : IsReduced U' := W'.etaleAtlases_reduced U' t' ht' hts'
      exact map_mem_of_fieldPointsGen hW'' U' (h_b.symm ▸ (t' : StackInGroupoids.Hom
        (schemeStack U') W'.W.toStack)) ht'' hts'' hred
        (ClosedSubstack.inclusionOver X hW'').left W.W hinner T ⟨x, hx⟩
    exact le_antisymm hdir2 hdir1
  refine ⟨?_, hWW⟩
  calc W'.W.toStack = hW''.toStack := h_b.symm
    _ = W.W.toStack := by rw [hWW]

end HodgeAtoms.Stack
