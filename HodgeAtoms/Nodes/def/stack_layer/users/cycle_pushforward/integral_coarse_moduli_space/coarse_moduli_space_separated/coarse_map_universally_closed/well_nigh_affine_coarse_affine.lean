module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_ff_groupoid_invariants_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-!
# Affine categorical moduli space of a well-nigh affine stack

Stacks Project, Lemma 106.13.4 (Tag 0DUP): every well-nigh affine algebraic stack `W` (admitting a
representable finite, flat, locally finitely presented, surjective morphism `v : h_V ⟶ W` from an
affine scheme `V`) has an affine categorical moduli space `w : W ⟶ h_U` such that the composite
`q : V ⟶ U` is an integral morphism of schemes. Initiality among all algebraic spaces (clause (3))
is warranted by Tag 0DUR (lemma-moduli-space-finite-affine); Tag 0DUP alone gives it only among
affine schemes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every well-nigh affine algebraic stack `W` admits an affine scheme `U`, an initial morphism
`w : W ⟶ h_U` among morphisms to algebraic spaces, and an integral scheme morphism `q : V ⟶ U`
compatible with `v ≫ w` up to modification (Stacks Project, Lemma 106.13.4, Tag 0DUP, and Tag 0DUR
for initiality among all algebraic spaces). The morphism `p : Z ⟶ T` is the transport under the
isomorphism `e` of the representation projection `R.toBase` of `R`. -/
@[blueprint "well_nigh_affine_coarse_affine"]
theorem wellNighAffine_coarse_affine (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) :
    ∃ (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U),
      IsAffine U ∧
      IsIntegralHom q ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) ∧
      (∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
        ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) := by
  have hv' : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v :=
    ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, h⟩ := hv T t
      exact ⟨R, Z, e, p, h⟩⟩
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v :=
    ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
      htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data W hW V (hV := hV) v hvMap
  letI := hR
  let s := G.source
  let t := G.target
  let sec := G.unit
  have hsSec := G.unit_source
  have htSec := G.unit_target
  let U : Scheme.{u} := Spec (.of ↥(s.appTop.hom.eqLocus t.appTop.hom))
  let q : V ⟶ U :=
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom)))
  have hq : IsIntegralHom q :=
    finite_ff_groupoid_invariants_integral G hsFin hsFlat hsLfp
      htFin htFlat htLfp
  obtain ⟨w, hmod, haff⟩ :=
    wellNighAffine_coarse_among_affines W hW V hV v hv' Rrep R ε s t sec
      ht_id hs_id hsSec htSec hR hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj
      U q rfl (by
        change q ≫ 𝟙 _ = _
        rw [Category.comp_id]
        show V.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom
              (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom))) =
          s.affineCoequalizerπ t
        rw [Scheme.Hom.affineCoequalizerπ_def]
        simp only [Scheme.isoSpec_hom, Subring.subtype])
  exact ⟨U, w, q, inferInstance, hq, hmod,
    fun A h => wellNighAffine_coarse_among_spaces W hW V hV v hv U w q inferInstance hq
      hmod haff A h⟩


end HodgeAtoms.Stack
