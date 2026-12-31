module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.descent_along_local_lifts
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descend a morphism out of a chart through the coarse scheme: given local lifts
of objects of `O'` to `A'` along `a'`, a descent datum `θ` for `ψ` along `a'`, and
initiality of `w'`, the chart map to the invariant spectrum of a groupoid compares
with the coarse chart map `qq'` through a morphism out of `U'`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward_descent_factor"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackwardDescentFactor
    (A' : Scheme.{u}) [IsAffine A'] (O' : StackInGroupoids.{u})
    (a' : StackInGroupoids.Hom (schemeStack A') O')
    (U' : Scheme.{u}) (w' : StackInGroupoids.Hom O' (schemeStack U'))
    (qq' : A' ⟶ U')
    (hqq' : pt (yoneda.obj U')
        ((((a').vcomp (w')).app ⟨op A'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 A')))) = qq')
    (hwinit' : ∀ (A'' : AlgSpace.{u})
      (h : StackInGroupoids.Hom O' (ofAlgSpace A'')),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A'',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (Rar : Scheme.{u}) (G : AffineSchemeGroupoid A' Rar)
    (ψ : StackInGroupoids.Hom (schemeStack A')
      (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hψpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A'),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) =
        α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hlift : ∀ {T' : Scheme.{u}} (x : O'.toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A'),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a' ).app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A')) from ⟨⟨s'⟩⟩) ≅
          ((O').toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
    (θ : ∀ {T' : Scheme.{u}}
        {a₁ b₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T'))},
        (((a').app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj b₁) →
        (((ψ).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((ψ).app (.mk (op T'))).toFunctor.obj b₁))
    (hθnat : ∀ {T' T'' : Scheme.{u}} (φ : T' ⟶ T'')
        {a₁ b₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T''))}
        (e : ((a').app (.mk (op T''))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T''))).toFunctor.obj b₁),
        ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app a₁).hom ≫
          (((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso ((a').naturality φ.op.toLoc)).app a₁ ≪≫
          (((O').toSchPseudofunctor.map φ.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso ((a').naturality φ.op.toLoc)).app b₁).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app b₁).hom)
    (hθcoc : ∀ {T' : Scheme.{u}}
        {a₁ b₁ c₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T'))}
        (e₁ : ((a').app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj b₁)
        (e₂ : ((a').app (.mk (op T'))).toFunctor.obj b₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj c₁),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    ∃ d' : U' ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)),
      ∀ {T' : Scheme.{u}} (α : T' ⟶ A'),
        α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
          α ≫ qq' ≫ d' := by
  -- The coarse point of an atlas object over a map `t' : T' ⟶ A'` is `t' ≫ qq'`.
  have hpt_a : ∀ (T' : Scheme.{u}) (t' : T' ⟶ A'),
      pt (yoneda.obj U')
          ((((a').vcomp (w')).app ⟨op T'⟩).toFunctor.obj
            (ULift.up (Discrete.mk t'))) =
        t' ≫ qq' := by
    intro T' t'
    let eta := (a').vcomp (w')
    let phi : T' ⟶ U' := t' ≫ qq'
    have hNat : ((eta.app ⟨op T'⟩).toFunctor.obj
          (((schemeStack (A')).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
            (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
              ULift.up (Discrete.mk (𝟙 (A')))))) ≅
        (((schemeStack (U')).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A')⟩).toFunctor.obj
            (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
              ULift.up (Discrete.mk (𝟙 (A')))))) :=
      (Cat.Hom.toNatIso (eta.naturality t'.op.toLoc)).app _
    have hF : ((schemeStack (A')).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
            ULift.up (Discrete.mk (𝟙 (A')))) =
        (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk t')) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A')).map (Opposite.op t') (𝟙 (A')) = t'
      simp
    have hG : ((schemeStack (U')).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A')⟩).toFunctor.obj
            (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
              ULift.up (Discrete.mk (𝟙 (A'))))) =
        (show (schemeStack (U')).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk phi)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (U')).map (Opposite.op t')
          (pt (yoneda.obj (U'))
            ((eta.app ⟨op (A')⟩).toFunctor.obj
              (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
                ULift.up (Discrete.mk (𝟙 (A')))))) = phi
      show (yoneda.obj (U')).map (Opposite.op t')
          (pt (yoneda.obj (U'))
            ((eta.app ⟨op (A')⟩).toFunctor.obj
              (show (schemeStack (A')).toSchPseudofunctor.obj ⟨op (A')⟩ from
                ULift.up (Discrete.mk (𝟙 (A')))))) = t' ≫ qq'
      rw [← hqq']
      simp only [CategoryTheory.yoneda_map_app]
      rfl
    rw [hF, hG] at hNat
    exact hom_eq (yoneda.obj (U')) hNat.hom
  obtain ⟨f0, η, _hηiso, _hcompat⟩ := descentAlongLocalLifts a' ψ hlift θ hθnat hθcoc
  have hηpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A'),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((f0.app ⟨op T'⟩).toFunctor.obj
            (((a').app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α))))) =
        α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) := by
    intro T' α
    rw [← hψpt α]
    exact hom_eq _ ((η.app ⟨op T'⟩).toNatTrans.app (ULift.up (Discrete.mk α)))
  obtain ⟨dAlg, hdAlgmod⟩ :=
    (hwinit' (AlgSpace.ofScheme.obj
      (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))) f0).exists
  obtain ⟨m0⟩ := hdAlgmod
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  let d' : U' ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)) :=
    FF.preimage dAlg
  have hdmap : AlgSpace.ofScheme.map d' = dAlg := FF.map_preimage dAlg
  have hdhom : dAlg.hom = yoneda.map d' := by
    rw [← hdmap]
    simpa using AlgSpace.ofScheme_map_hom d'
  have hfact_pt : ∀ {T' : Scheme.{u}} (x : O'.toSchPseudofunctor.obj ⟨op T'⟩),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((f0.app ⟨op T'⟩).toFunctor.obj x)) =
        pt (yoneda.obj U') (((w').app ⟨op T'⟩).toFunctor.obj x) ≫ d' := by
    intro T' x
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj
      (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
      ((m0.app ⟨op T'⟩).toNatTrans.app x)
    have hpt : pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj
        (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
        ((((w').vcomp (HodgeAtoms.Stack.ofPresheafHom dAlg.hom)).app
          ⟨op T'⟩).toFunctor.obj x) =
      dAlg.hom.app (op T')
        (pt (yoneda.obj U') (((w').app ⟨op T'⟩).toFunctor.obj x)) := rfl
    rw [hpt] at heq
    have hdapp : dAlg.hom.app (op T')
        (pt (yoneda.obj U') (((w').app ⟨op T'⟩).toFunctor.obj x)) =
      pt (yoneda.obj U') (((w').app ⟨op T'⟩).toFunctor.obj x) ≫ d' := by
      rw [hdhom]
      rfl
    rw [hdapp] at heq
    exact heq.symm
  refine ⟨d', fun {T'} α => ?_⟩
  calc α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
        pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((f0.app ⟨op T'⟩).toFunctor.obj
            (((a').app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α))))) :=
      (hηpt α).symm
    _ = pt (yoneda.obj U')
          ((((a').vcomp (w')).app ⟨op T'⟩).toFunctor.obj
            (ULift.up (Discrete.mk α))) ≫ d' := hfact_pt _
    _ = α ≫ qq' ≫ d' := by rw [hpt_a T' α, Category.assoc]

end HodgeAtoms.Stack
