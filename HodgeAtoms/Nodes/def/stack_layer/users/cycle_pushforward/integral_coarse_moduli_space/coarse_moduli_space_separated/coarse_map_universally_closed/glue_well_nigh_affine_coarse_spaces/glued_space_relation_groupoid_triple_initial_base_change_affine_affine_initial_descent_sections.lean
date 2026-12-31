module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections_affine_initial
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_affine_coequalizer_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.groupoid_scheme_of_affine_scheme_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Isomorphism between two affine-initial targets: if `w0` is initial among morphisms
to affine schemes and `sndF` factors through `w0` by a unique morphism from the affine
scheme `B`, that morphism is an isomorphism and the point identifications hold.
Helper for the invariant-sections step. -/
private theorem sectionsIsoData {F : StackInGroupoids.{u}} {B U0 : Scheme.{u}}
    (w0 : StackInGroupoids.Hom F (schemeStack U0))
    (sndF : StackInGroupoids.Hom F (schemeStack B))
    (hw0init : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom F (schemeStack A)),
      ∃! d : U0 ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) h))
    (hB : IsAffine B) (hU0 : IsAffine U0)
    (hd0 : ∃! d : B ⟶ U0, Nonempty (Pseudofunctor.StrongTrans.Modification
        (sndF.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) w0))
    (hdId : ∃! d : B ⟶ B, Nonempty (Pseudofunctor.StrongTrans.Modification
        (sndF.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) sndF)) :
    ∃ (d0 : B ⟶ U0) (e0 : U0 ⟶ B), IsIso d0 ∧
      (∀ (T : Scheme.{u}) (x : F.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ e0 =
          pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x)) ∧
      (∀ (T : Scheme.{u}) (x : F.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x) ≫ d0 =
          pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x)) := by
  obtain ⟨e0, he0mod, -⟩ := hw0init B hB sndF
  obtain ⟨d0, hd0mod, hd0uniq⟩ := hd0
  have hpt_e0 : ∀ (T : Scheme.{u}) (x : F.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ e0 =
        pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x) :=
    fun T x => modification_pointwise_iff.mp he0mod T x
  have hpt_d0 : ∀ (T : Scheme.{u}) (x : F.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x) ≫ d0 =
        pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) :=
    fun T x => modification_pointwise_iff.mp hd0mod T x
  have hmod_idU : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U0)))) w0) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 U0 =
      pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x)
    simp
  have hmod_e0d0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e0 ≫ d0)))) w0) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ (e0 ≫ d0) =
      pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x)
    rw [← Category.assoc, hpt_e0 T x]
    exact hpt_d0 T x
  obtain ⟨_dU, _hdU, huniqU⟩ := hw0init U0 hU0 w0
  have he0d0 : e0 ≫ d0 = 𝟙 U0 :=
    (huniqU _ hmod_e0d0).trans (huniqU _ hmod_idU).symm
  have hmod_idB : Nonempty (Pseudofunctor.StrongTrans.Modification
      (sndF.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 B)))) sndF) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 B =
      pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x)
    simp
  have hmod_d0e0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (sndF.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (d0 ≫ e0)))) sndF) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x) ≫ (d0 ≫ e0) =
      pt (yoneda.obj B) ((sndF.app ⟨op T⟩).toFunctor.obj x)
    rw [← Category.assoc, hpt_d0 T x]
    exact hpt_e0 T x
  obtain ⟨_dB, _hdB, hdIdUniq⟩ := hdId
  have hd0e0 : d0 ≫ e0 = 𝟙 B := by
    rw [hdIdUniq _ hmod_d0e0, hdIdUniq _ hmod_idB]
  exact ⟨d0, e0, ⟨e0, hd0e0, he0d0⟩, hpt_e0, hpt_d0⟩

/-- Invariant global sections for the pulled-back presentation in the affine base change step:
in the situation of the relation-chart step, given the initial pairwise chart map for
`(i, j)`, an affine scheme `B` and an etale morphism `b : B -> M i j`, and given the pulled-back
presentation `vS : h_P ->` the 2-fibre product of the double chart and `B` over `M i j` with
`p1 : P -> B` and relation groupoid data `G` for `vS`, the pullback of global sections along
`p1` is injective and every global section of `P` whose pullbacks along the source and target
morphisms of `G` agree is the pullback of a global section of `B`: the global sections of `B`
are the equalizer of the two pullbacks to the relation scheme of `P`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ)
    {i j : I}
    {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ M i j} (_hb : Etale b)
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (_hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : Scheme.{u}) (hP : IsAffine P) (p1 : P ⟶ B)
    (vS : StackInGroupoids.Hom (schemeStack P)
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
    (hFalg : IsAlgebraicStack
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
    (hvS : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T)
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))),
      ∃ (R : SpaceRep vS t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hp1mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (Rrep : SpaceRep vS vS) (R : Scheme.{u}) (hR : IsAffine R)
    (ε : yoneda.obj R ≅ Rrep.space) (G : AffineSchemeGroupoid P R)
    (ht_id : ε.hom ≫ Rrep.toBase = yoneda.map G.target)
    (hs_id : ε.hom ≫ Rrep.toSource = yoneda.map G.source)
    (hsFin : IsFinite G.source) (hsFlat : Flat G.source)
    (hsLfp : LocallyOfFinitePresentation G.source) (hsSurj : Surjective G.source)
    (htFin : IsFinite G.target) (htFlat : Flat G.target)
    (htLfp : LocallyOfFinitePresentation G.target) (htSurj : Surjective G.target) :
    Function.Injective p1.appTop.hom ∧
    ∀ x : ↥(Γ(P, ⊤)), G.source.appTop.hom x = G.target.appTop.hom x →
      ∃ a : ↥(Γ(B, ⊤)), p1.appTop.hom a = x := by
  have : IsAffine B := _hB
  have : IsAffine P := hP
  obtain ⟨d, hd, hqd⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections_affineInitial
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      _hB _hb ψij _hψij_init P hP p1 vS hFalg hvS hp1mod
      Rrep R hR ε G ht_id hs_id hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj
  obtain ⟨hinj, hex, _hagree⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections_affineCoequalizer_sections
      G.source G.target p1 d hd hqd
  exact ⟨hinj, hex⟩

end HodgeAtoms.Stack
