module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.AffineQuotientPoints
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.OverPullbackLeft
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.BaseChangeGlobalSections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.groupoid_scheme_of_affine_scheme_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Two chart objects of the affine scheme `V` over `Spec K`, with `K` algebraically closed,
whose images in `W` have the same coarse point in `U`, have isomorphic images in `W`: `U`
is the quotient of `V` by the finite flat equivalence relation given by the self fibre
product of `v`, and a geometric fibre of that quotient is a single orbit (Stacks Project,
Lemma 106.13.5, Tag 0DTQ). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_compare_coarse_etale_iso_chart"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso_chart
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u})
    (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (a a' : (schemeStack V).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a))) =
        pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a'))) →
      Nonempty (((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a) ≅
        ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a')) := by
  intro K _ _ a a' hpt
  classical
  -- The two `V`-points underlying `a` and `a'`.
  let α : Spec (CommRingCat.of K) ⟶ V := pt (yoneda.obj V) a
  let α' : Spec (CommRingCat.of K) ⟶ V := pt (yoneda.obj V) a'
  -- Repackage `hv` in the two forms used by the groupoid and coarse-map inputs.
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v :=
    ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  have hv' : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v :=
    ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, h⟩ := hv T t
      exact ⟨R, Z, e, p, h⟩⟩
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
      htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data W hW V (hV := hV) v hvMap
  letI := hV
  letI := hR
  -- The invariant spectrum `U₀` and its coarse map `w₀`, from the groupoid.
  let U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))
  let q0 : V ⟶ U0 :=
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))
  have hq0eq : q0 = G.source.affineCoequalizerπ G.target := by
    show V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) = _
    rw [Scheme.Hom.affineCoequalizerπ_def]
    simp only [Scheme.isoSpec_hom, Subring.subtype]
  obtain ⟨w0, hmod0, -⟩ :=
    wellNighAffine_coarse_among_affines W hW V hV v hv' Rrep R ε G.source G.target
      G.unit ht_id hs_id G.unit_source G.unit_target hR hsFin hsFlat hsLfp hsSurj
      htFin htFlat htLfp htSurj U0 q0 rfl (by
        simp only [eqToHom_refl, Category.comp_id]
        exact hq0eq)
  -- The comparison map `e : U ⟶ U0` from initiality of `w`.
  obtain ⟨δ, hδmod, -⟩ := hw_init (AlgSpace.ofScheme.obj U0) w0
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  let e : U ⟶ U0 := FF.preimage δ
  have hemap : AlgSpace.ofScheme.map e = δ := FF.map_preimage δ
  have hehom : δ.hom = yoneda.map e := by
    rw [← hemap]
    simpa using AlgSpace.ofScheme_map_hom e
  have key : ∀ z : W.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩,
      pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z)) ≫ e =
        pt (yoneda.obj U0) ((w0.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z) := by
    intro z
    obtain ⟨m⟩ := hδmod
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
      ((m.app ⟨op (Spec (CommRingCat.of K))⟩).toNatTrans.app z)
    have hpt' :
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
            (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)).app
              ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z) =
          δ.hom.app (op (Spec (CommRingCat.of K)))
            (pt (yoneda.obj U) ((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z)) := by rfl
    rw [hpt'] at heq
    have heapp : δ.hom.app (op (Spec (CommRingCat.of K)))
        (pt (yoneda.obj U) ((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z)) =
      pt (yoneda.obj U) ((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z) ≫ e := by
      rw [hehom]
      rfl
    rw [heapp] at heq
    exact heq
  -- Hence `α` and `α'` have the same image in `U0` under `q0`.
  have hmodpt := modification_pointwise_iff.mp hmod0
  have hα : α ≫ q0 =
      pt (yoneda.obj U0)
        ((w0.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a)) :=
    (hmodpt (Spec (CommRingCat.of K)) a).symm
  have hα' : α' ≫ q0 =
      pt (yoneda.obj U0)
        ((w0.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a')) :=
    (hmodpt (Spec (CommRingCat.of K)) a').symm
  have hpt0 : α ≫ q0 = α' ≫ q0 := by
    rw [hα, hα', ← key _, ← key _, hpt]
  obtain ⟨-, -, -, -, -, -, -, -, horbit⟩ :=
    groupoidSchemeOfAffineSchemeGroupoid V R G hsFin hsFlat hsLfp htFin htFlat htLfp
  obtain ⟨r, hr_t, hr_s⟩ := horbit K α α' hpt0
  -- The point `r` of the relation scheme gives the isomorphism in `W`.
  let c := Rrep.objOf (ε.hom.app (op (Spec (CommRingCat.of K))) r)
  have hptfst : pt (yoneda.obj V) c.fst = α' := by
    have h1 : pt (yoneda.obj V) c.fst = r ≫ G.source := by
      change (ε.hom ≫ Rrep.toSource).app (op (Spec (CommRingCat.of K))) r = r ≫ G.source
      rw [hs_id]
      rfl
    rw [h1, hr_s]
  have hptsnd : pt (yoneda.obj V) c.snd = α := by
    have h1 : pt (yoneda.obj V) c.snd = r ≫ G.target := by
      change (ε.hom ≫ Rrep.toBase).app (op (Spec (CommRingCat.of K))) r = r ≫ G.target
      rw [ht_id]
      rfl
    rw [h1, hr_t]
  have hf : c.fst = a' := pt_injective hptfst
  have hs2 : c.snd = a := pt_injective hptsnd
  exact ⟨((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso (eqToIso hs2)).symm ≪≫
    c.iso.symm ≪≫
    ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso (eqToIso hf))⟩

end HodgeAtoms.Stack
