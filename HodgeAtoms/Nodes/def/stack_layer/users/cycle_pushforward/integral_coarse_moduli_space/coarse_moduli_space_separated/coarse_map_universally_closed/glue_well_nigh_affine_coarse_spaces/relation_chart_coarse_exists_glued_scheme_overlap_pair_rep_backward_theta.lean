module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The descent datum for a morphism out of the chart of a finite flat presentation
whose target is discrete: two `A i`-points over a scheme with isomorphic images in
`O i` have the same invariant-spectrum point, via the arrow of the relation
groupoid attached to the isomorphism. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward_theta"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackwardTheta
    (K : Type u) (A : K → Scheme.{u}) (O : K → StackInGroupoids.{u})
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k)) (i : K)
    (Rar : Scheme.{u}) (G : AffineSchemeGroupoid (A i) Rar)
    (Rrep : SpaceRep (a i) (a i)) (eR : yoneda.obj Rar ≅ Rrep.space)
    (hsR : eR.hom ≫ Rrep.toSource = yoneda.map G.source)
    (htR : eR.hom ≫ Rrep.toBase = yoneda.map G.target)
    (q0 : A i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
    (hInv : ∀ {T' : Scheme.{u}} (r : T' ⟶ Rar),
      (r ≫ G.source) ≫ q0 = (r ≫ G.target) ≫ q0)
    (ψ : StackInGroupoids.Hom (schemeStack (A i))
      (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hψpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A i),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) =
        α ≫ q0) :
    ∃ θ : ∀ {T' : Scheme.{u}}
        {a₁ b₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T'))},
        (((a i).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj b₁) →
        (((ψ).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((ψ).app (.mk (op T'))).toFunctor.obj b₁),
      (∀ {T' T : Scheme.{u}} (φ : T' ⟶ T)
        {a₁ b₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T))}
        (e : ((a i).app (.mk (op T))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T))).toFunctor.obj b₁),
        ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app a₁).hom ≫
          (((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso ((a i).naturality φ.op.toLoc)).app a₁ ≪≫
          (((O i).toSchPseudofunctor.map φ.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso ((a i).naturality φ.op.toLoc)).app b₁).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app b₁).hom) ∧
      (∀ {T' : Scheme.{u}}
        {a₁ b₁ c₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T'))}
        (e₁ : ((a i).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj b₁)
        (e₂ : ((a i).app (.mk (op T'))).toFunctor.obj b₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj c₁),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) := by
  -- The projections of a point of the representing space of `a i ×_{O i} a i`.
  have htoSource_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback ((a i).app ⟨b⟩).toFunctor ((a i).app ⟨b⟩).toFunctor),
      Rrep.toSource.app b (Rrep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro b c
    rw [Rrep.toSource_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (A i)) e.hom.fst
  have htoBase_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback ((a i).app ⟨b⟩).toFunctor ((a i).app ⟨b⟩).toFunctor),
      Rrep.toBase.app b (Rrep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro b c
    rw [Rrep.toBase_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (A i)) e.hom.snd
  -- Two `A i`-points with isomorphic images in `O i` have the same `q0`-point.
  have hθeq : ∀ {T' : Scheme.{u}} {α β : T' ⟶ A i},
      Nonempty (((a i).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)) ≅
        ((a i).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk β))) →
      α ≫ q0 = β ≫ q0 := by
    intro T' α β ⟨e⟩
    let c : CategoricalPullback ((a i).app ⟨op T'⟩).toFunctor
        ((a i).app ⟨op T'⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk α), ULift.up (Discrete.mk β), e⟩
    let r : T' ⟶ Rar := eR.inv.app (op T') (Rrep.pointOf c)
    have hinvapp : ∀ (x : Rrep.space.obj (op T')),
        eR.hom.app (op T') (eR.inv.app (op T') x) = x := by
      intro x
      have h : ((eR.inv ≫ eR.hom).app (op T')) x = x := by
        rw [eR.inv_hom_id]
        rfl
      exact h
    have hr_source : r ≫ G.source = α := by
      have h1 : (yoneda.map G.source).app (op T') r =
          Rrep.toSource.app (op T') (Rrep.pointOf c) := by
        calc (yoneda.map G.source).app (op T') r =
              (eR.hom ≫ Rrep.toSource).app (op T') r := by rw [hsR]
          _ = Rrep.toSource.app (op T') (eR.hom.app (op T') r) := rfl
          _ = Rrep.toSource.app (op T') (Rrep.pointOf c) := by
              rw [show r = eR.inv.app (op T') (Rrep.pointOf c) from rfl, hinvapp]
      have h2 : (yoneda.map G.source).app (op T') r = r ≫ G.source := by simp
      rw [h2] at h1
      rw [h1, htoSource_pointOf]
      rfl
    have hr_target : r ≫ G.target = β := by
      have h1 : (yoneda.map G.target).app (op T') r =
          Rrep.toBase.app (op T') (Rrep.pointOf c) := by
        calc (yoneda.map G.target).app (op T') r =
              (eR.hom ≫ Rrep.toBase).app (op T') r := by rw [htR]
          _ = Rrep.toBase.app (op T') (eR.hom.app (op T') r) := rfl
          _ = Rrep.toBase.app (op T') (Rrep.pointOf c) := by
              rw [show r = eR.inv.app (op T') (Rrep.pointOf c) from rfl, hinvapp]
      have h2 : (yoneda.map G.target).app (op T') r = r ≫ G.target := by simp
      rw [h2] at h1
      rw [h1, htoBase_pointOf]
      rfl
    rw [← hr_source, ← hr_target]
    exact hInv r
  -- The datum `θ`: an isomorphism between the `ψ`-images, from equality of points.
  have hobj : ∀ {T' : Scheme.{u}}
      {a₁ b₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T'))}
      (e : ((a i).app (.mk (op T'))).toFunctor.obj a₁ ≅
        ((a i).app (.mk (op T'))).toFunctor.obj b₁),
      ((ψ).app (.mk (op T'))).toFunctor.obj a₁ =
        ((ψ).app (.mk (op T'))).toFunctor.obj b₁ := by
    intro T' a₁ b₁ e
    have ha₁ : a₁ = ULift.up (Discrete.mk (pt (yoneda.obj (A i)) a₁)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      rfl
    have hb₁ : b₁ = ULift.up (Discrete.mk (pt (yoneda.obj (A i)) b₁)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      rfl
    rw [ha₁, hb₁] at e
    rw [ha₁, hb₁]
    apply ULift.ext
    apply CategoryTheory.Discrete.ext
    show pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        (((ψ).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (pt (yoneda.obj (A i)) a₁)))) =
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        (((ψ).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (pt (yoneda.obj (A i)) b₁))))
    rw [hψpt, hψpt]
    exact hθeq ⟨e⟩
  refine ⟨fun e => eqToIso (hobj e), ?_, ?_⟩
  · intro T' T φ a₁ b₁ e
    haveI : CategoryTheory.IsDiscrete
        ((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.obj ⟨op T'⟩) :=
      CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj _ _
    haveI := CategoryTheory.IsDiscrete.subsingleton
      (C := (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.obj ⟨op T'⟩)
    exact Subsingleton.elim _ _
  · intro T' a₁ b₁ c₁ e₁ e₂
    haveI : CategoryTheory.IsDiscrete
        ((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.obj ⟨op T'⟩) :=
      CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj _ _
    haveI := CategoryTheory.IsDiscrete.subsingleton
      (C := (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.obj ⟨op T'⟩)
    apply CategoryTheory.Iso.ext
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
